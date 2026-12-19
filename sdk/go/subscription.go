package relmoor

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"sync"
	"time"
	"unicode/utf8"

	pb "github.com/Ryan-Kilgore/relmoor/sdk/go/internal/wirepb"
	"github.com/quic-go/quic-go"
	"google.golang.org/protobuf/proto"
)

type DurableEvent = pb.DurableEvent
type UserText = pb.UserText
type AssistantMessage = pb.AssistantMessage
type ExecutionStatus = pb.ExecutionStatus
type Usage = pb.Usage
type ToolOffered = pb.ToolOffered
type ToolOutput = pb.ToolOutput
type ToolObservation = pb.ToolObservation
type LegacyModelText = pb.LegacyModelText
type LegacyToolEvent = pb.LegacyToolEvent

type ToolDisposition = pb.Disposition
type Channel = pb.Channel

const (
	Stdout = pb.Channel_STDOUT
	Stderr = pb.Channel_STDERR
)

type Delivery struct {
	Event *DurableEvent
	seq   uint64
	route *eventRoute
}
type Preview struct {
	Text, CallID, Action      string
	Execution, Sequence, AsOf uint64
	Epoch                     uint32
	Gap                       bool
}
type Subscription struct {
	client                           *Client
	session                          ID
	life                             context.Context
	cancel                           context.CancelFunc
	mu                               sync.Mutex
	next                             sync.Mutex
	nextErr                          error // Protected by next.
	route                            *eventRoute
	committed, delivered, previewSeq uint64
	recent                           map[uint64][32]byte
	pendingPreview                   *Preview
	previewWake                      chan struct{}
}
type eventRoute struct {
	a             *association
	s             *quic.Stream
	attachment    ID
	incoming      chan *DurableEvent
	replies       chan []byte
	syncRequest   sync.Mutex
	done          chan struct{}
	retired       chan struct{}
	discard       chan struct{}
	detachOnce    sync.Once
	stopOnce      sync.Once
	err           error
	wake          chan struct{}
	acked         uint64
	commitsClosed bool // Protected by Subscription.mu.
}

func (c *Client) OpenAttached(ctx context.Context, id RequestID, opts *OpenOptions) (*SessionInfo, *Subscription, error) {
	if id == (ID{}) {
		return nil, nil, errors.New("zero request ID")
	}
	if opts == nil {
		opts = &OpenOptions{}
	}
	in := proto.CloneOf(opts)
	in.Attach = true
	return c.openSubscription(ctx, requestOpenSession, id, in, ID{}, 0)
}
func (c *Client) Attach(ctx context.Context, session ID, after uint64) (*Subscription, error) {
	if session == (ID{}) || after > maxCoordinate {
		return nil, errors.New("invalid session or cursor")
	}
	_, sub, err := c.openSubscription(ctx, requestAttachSession, NewID(), &pb.AttachSession{SessionId: session[:], AfterSequence: after}, session, after)
	return sub, err
}
func (c *Client) openSubscription(ctx context.Context, op byte, id ID, in proto.Message, session ID, after uint64) (*SessionInfo, *Subscription, error) {
	a, err := c.association(ctx, false)
	if err != nil {
		return nil, nil, err
	}
	info, r, release, err := c.newRoute(ctx, a, op, id, in, session, after)
	if err != nil {
		return nil, nil, lost(id, err, op == requestOpenSession)
	}
	if r == nil {
		return info, nil, nil
	}
	life, cancel := context.WithCancel(c.ctx)
	sub := &Subscription{client: c, session: ID(info.SessionId), life: life, cancel: cancel, committed: after, delivered: after, recent: make(map[uint64][32]byte), previewWake: make(chan struct{}, 1)}
	sub.install(r, release)
	return info, sub, nil
}

func (c *Client) newRoute(ctx context.Context, a *association, op byte, id ID, in proto.Message, session ID, after uint64) (*SessionInfo, *eventRoute, func(), error) {
	ctx, cancel := context.WithTimeout(ctx, c.cfg.Timeout)
	defer cancel()
	s, release, err := a.open(true)
	if err != nil {
		return nil, nil, nil, err
	}
	s.SetPriority(2, true)
	stop := streamDeadline(ctx, s)
	b, err := a.start(s, laneSession, op, id, in, false)
	stop()
	info := new(SessionInfo)
	if err == nil {
		err = match(b, replySession, id, info)
	}
	if err == nil && (!validSession(info) || !bytes.Equal(info.WorkspaceId, a.welcome.WorkspaceId) ||
		(session != (ID{}) && ID(info.SessionId) != session) || info.AfterSequence != after || info.LatestSequence > maxCoordinate ||
		info.MinRetainedSequence > maxCoordinate || (len(info.AttachmentId) != 16 && (op != requestOpenSession || len(info.AttachmentId) != 0))) {
		err = ErrProtocol
	}
	if err != nil || len(info.AttachmentId) == 0 {
		s.CancelWrite(1)
		release()
		return info, nil, nil, err
	}
	return info, &eventRoute{a: a, s: s, attachment: ID(info.AttachmentId), incoming: make(chan *DurableEvent, 1), replies: make(chan []byte, 1),
		discard: make(chan struct{}), done: make(chan struct{}), retired: make(chan struct{}), wake: make(chan struct{}, 1), acked: after}, release, nil
}
func (r *eventRoute) stop() {
	r.stopOnce.Do(func() { close(r.done); r.s.CancelRead(1); r.s.CancelWrite(1) })
}
func (sub *Subscription) install(r *eventRoute, release func()) {
	sub.mu.Lock()
	sub.route = r
	sub.delivered = sub.committed
	sub.previewSeq = 0
	sub.pendingPreview = nil
	clear(sub.recent)
	sub.mu.Unlock()
	r.a.mu.Lock()
	r.a.routes[r.s.StreamID()] = sub
	r.a.mu.Unlock()
	go sub.readEvents(r, release)
	go sub.ackLoop(r)
}
func (sub *Subscription) readEvents(r *eventRoute, release func()) {
	defer func() {
		r.a.mu.Lock()
		delete(r.a.routes, r.s.StreamID())
		r.a.mu.Unlock()
		r.stop()
		release()
		close(r.retired)
	}()
	stop := context.AfterFunc(sub.life, r.stop)
	defer stop()
	for {
		b, err := frame(r.s, int(r.a.welcome.Limits.MaxFrameBytes))
		if err != nil {
			r.err = err
			return
		}
		if b[0] != streamUpdate {
			if len(b) < 17 || (b[0] != replyDetached && b[0] != replyFailure && b[0] != replyAcknowledged) {
				r.err = ErrProtocol
				return
			}
			if b[0] == replyFailure {
				var failure *Failure
				if err := decodeFailure(b[17:]); errors.As(err, &failure) && failure.Kind == CursorExpired {
					r.err = err
					return
				}
			}
			if b[0] == replyDetached {
				r.stopOnce.Do(func() {
					_ = r.s.Close()
					select {
					case r.replies <- b:
					default:
						r.err = ErrProtocol
					}
					close(r.done)
				})
				return
			}
			select {
			case r.replies <- b:
			case <-r.done:
				return
			default:
				r.err = ErrProtocol
				return
			}

			continue
		}
		event := new(DurableEvent)
		if err = decode(b[1:], event); err != nil || !validEvent(event) {
			r.err = ErrProtocol
			return
		}
		select {
		case r.incoming <- event:
		case <-r.discard:
		case <-r.done:
			return
		case <-r.a.conn.Context().Done():
			return
		}
	}
}
func (sub *Subscription) Next(ctx context.Context) (Delivery, error) {
	sub.next.Lock()
	defer sub.next.Unlock()
	for {
		if sub.life.Err() != nil {
			return Delivery{}, sub.client.closedError()
		}
		if sub.nextErr != nil {
			return Delivery{}, sub.nextErr
		}
		sub.mu.Lock()
		r := sub.route
		incoming := r.incoming
		if r.commitsClosed {
			incoming = nil // Retry Attach instead of exposing a fenced delivery.
		}
		sub.mu.Unlock()
		select {
		case <-ctx.Done():
			return Delivery{}, ctx.Err()
		case <-sub.life.Done():
			return Delivery{}, sub.client.closedError()
		case event := <-incoming:
			raw, err := proto.MarshalOptions{Deterministic: true}.Marshal(event)
			if err != nil {
				return Delivery{}, err
			}
			fingerprint := sha256.Sum256(raw)
			sub.mu.Lock()
			if event.Sequence != sub.delivered+1 {
				prior, seen := sub.recent[event.Sequence]
				if event.Sequence <= sub.delivered && seen && prior == fingerprint {
					sub.mu.Unlock()
					continue
				}
				sub.mu.Unlock()
				sub.nextErr = ErrProtocol
				r.stop()
				return Delivery{}, sub.nextErr
			}
			sub.delivered = event.Sequence
			sub.recent[event.Sequence] = fingerprint
			if event.Sequence > 64 {
				delete(sub.recent, event.Sequence-64)
			}
			sub.pendingPreview = nil
			sub.mu.Unlock()
			return Delivery{event, event.Sequence, r}, nil
		case <-r.retired:
			var f *Failure
			if errors.Is(r.err, ErrProtocol) || (errors.As(r.err, &f) && f.Kind == CursorExpired) {
				sub.nextErr = r.err
				return Delivery{}, sub.nextErr
			}
			if err := sub.resume(ctx); err != nil {
				return Delivery{}, err
			}
		}
	}
}
func (sub *Subscription) resume(ctx context.Context) error {
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	stop := context.AfterFunc(sub.life, cancel)
	defer stop()
	if sub.life.Err() != nil {
		return sub.client.closedError()
	}
	sub.mu.Lock()
	// Freeze the old route's cursor before starting Attach, even if it fails.
	sub.route.commitsClosed = true
	after := sub.committed
	sub.mu.Unlock()
	a, err := sub.client.association(ctx, true)
	if err != nil {
		return err
	}
	_, route, release, err := sub.client.newRoute(ctx, a, requestAttachSession, NewID(), &pb.AttachSession{SessionId: sub.session[:], AfterSequence: after}, sub.session, after)
	if err != nil {
		return err
	}
	sub.install(route, release)
	return nil
}
func (sub *Subscription) Commit(d Delivery) error {
	sub.mu.Lock()
	defer sub.mu.Unlock()
	if sub.life.Err() != nil {
		return sub.client.closedError()
	}
	if d.route != sub.route || sub.route.commitsClosed || d.seq == 0 || d.seq > sub.delivered {
		return errors.New("delivery is outside the current attachment")
	}
	if d.seq > sub.committed {
		sub.committed = d.seq
		select {
		case d.route.wake <- struct{}{}:
		default:
		}
	}
	return nil
}
func (sub *Subscription) Cursor() uint64 { sub.mu.Lock(); defer sub.mu.Unlock(); return sub.committed }
func (sub *Subscription) ackLoop(r *eventRoute) {
	committed := func() uint64 {
		sub.mu.Lock()
		defer sub.mu.Unlock()
		return sub.committed
	}
	for {
		select {
		case <-r.done:
			return
		case <-r.discard:
			return
		case <-r.wake:
		}
		target := committed()
		if target == r.acked {
			continue
		}
		if target-r.acked < 16 {
			timer := time.NewTimer(16 * time.Millisecond)
		drain:
			for target-r.acked < 16 {
				select {
				case <-r.done:
					timer.Stop()
					return
				case <-r.discard:
					timer.Stop()
					return
				case <-timer.C:
					break drain
				case <-r.wake:
					target = committed()
				}
			}
			timer.Stop()
			target = committed()
		}
		ctx, cancel := context.WithTimeout(sub.life, sub.client.cfg.Timeout)
		err := r.request(ctx, requestCursorAck, replyAcknowledged, &pb.CursorAck{SessionId: sub.session[:], AttachmentId: r.attachment[:], Sequence: target}, &pb.Acknowledged{})
		cancel()
		if err != nil {
			r.stop()
			return
		}
		r.acked = target
	}
}
func (r *eventRoute) request(ctx context.Context, op, reply byte, in, out proto.Message) (err error) {
	r.syncRequest.Lock()
	defer r.syncRequest.Unlock()
	if err := ctx.Err(); err != nil {
		return err
	}
	select {
	case <-r.done:
		return ErrUnavailable
	default:
	}
	id := NewID()
	b, err := child(op, id, in)
	if err != nil {
		return err
	}
	// Once a write starts, any failure that loses reply correlation retires
	// this route before another request can claim its mailbox.
	defer func() {
		var failure *Failure
		if err != nil && !errors.As(err, &failure) {
			r.stop()
		}
	}()
	stop := writeDeadline(ctx, r.s)
	err = send(r.s, b, int(r.a.welcome.Limits.MaxFrameBytes))
	stop()
	if err != nil {
		return err
	}
	select {
	case <-ctx.Done():
		return ctx.Err()
	case b = <-r.replies:
		return match(b, reply, id, out)
	case <-r.done:
		select {
		case b = <-r.replies:
			return match(b, reply, id, out)
		default:
			return ErrUnavailable
		}
	}
}
func (sub *Subscription) Close() { sub.cancel() }
func (sub *Subscription) Detach(ctx context.Context) error {
	sub.mu.Lock()
	r := sub.route
	sub.mu.Unlock()
	defer sub.Close()
	r.detachOnce.Do(func() { close(r.discard) })
	ctx, cancel := context.WithTimeout(ctx, sub.client.cfg.Timeout)
	defer cancel()
	reply := new(pb.Detached)
	err := r.request(ctx, requestDetachSession, replyDetached, &pb.DetachSession{SessionId: sub.session[:], AttachmentId: r.attachment[:]}, reply)
	if err != nil {
		return err
	}
	if !bytes.Equal(reply.SessionId, sub.session[:]) || !bytes.Equal(reply.AttachmentId, r.attachment[:]) {
		return ErrProtocol
	}
	return nil
}

// previewRouteLive requires sub.mu and applies to the current route.
func (sub *Subscription) previewRouteLive() bool {
	r := sub.route
	if sub.life.Err() != nil || r.a.conn.Context().Err() != nil {
		return false
	}
	select {
	case <-r.done:
		return false
	case <-r.discard:
		return false
	default:
		return true
	}
}

func (sub *Subscription) NextPreview(ctx context.Context) (Preview, error) {
	for {
		sub.mu.Lock()
		p := sub.pendingPreview
		if p != nil && !sub.previewRouteLive() {
			p = nil
		}
		sub.pendingPreview = nil
		sub.mu.Unlock()
		if p != nil {
			return *p, nil
		}
		select {
		case <-ctx.Done():
			return Preview{}, ctx.Err()
		case <-sub.life.Done():
			return Preview{}, sub.client.closedError()
		case <-sub.previewWake:
		}
	}
}

func preview(b []byte) (quic.StreamID, Preview, bool) {
	if len(b) < 45 || len(b) > 1024 || b[0] != datagramPreview || b[1] > 1 || b[2] != 0 || b[3] != 0 {
		return 0, Preview{}, false
	}
	stream := binary.BigEndian.Uint64(b[4:])
	p := Preview{Execution: binary.BigEndian.Uint64(b[12:]), Epoch: binary.BigEndian.Uint32(b[20:]), Sequence: binary.BigEndian.Uint64(b[24:]), AsOf: binary.BigEndian.Uint64(b[32:])}
	call, action := int(binary.BigEndian.Uint16(b[40:])), int(binary.BigEndian.Uint16(b[42:]))
	chars := b[44:]
	if stream == 0 || stream > 1<<62-1 || stream%4 != 0 || p.Execution == 0 || p.Execution > maxCoordinate || p.Epoch == 0 || p.Sequence == 0 || p.AsOf > maxCoordinate ||
		len(chars) <= call+action || action > 64 || !utf8.Valid(chars) || bytes.IndexByte(chars, 0) >= 0 || ((b[1] == 0) != (call == 0 && action == 0)) || (b[1] == 1 && (call == 0 || action == 0)) {
		return 0, Preview{}, false
	}
	p.CallID, p.Action, p.Text = string(chars[:call]), string(chars[call:call+action]), string(chars[call+action:])
	if !utf8.ValidString(p.CallID) || !utf8.ValidString(p.Action) || !utf8.ValidString(p.Text) {
		return 0, Preview{}, false
	}
	return quic.StreamID(stream), p, true
}
func (a *association) readDatagrams() {
	for {
		b, err := a.conn.ReceiveDatagram(a.conn.Context())
		if err != nil {
			return
		}
		if len(b) == 16 && b[0] == datagramPong && binary.BigEndian.Uint64(b[:8]) == uint64(datagramPong)<<56 {
			a.pong(binary.BigEndian.Uint64(b[8:]), true)
			continue
		}
		stream, p, ok := preview(b)
		if !ok || len(b) > int(a.welcome.Limits.MaxPreviewBytes) {
			continue
		}
		a.mu.Lock()
		sub := a.routes[stream]
		a.mu.Unlock()
		if sub == nil {
			continue
		}
		sub.mu.Lock()
		if sub.route.a == a && sub.route.s.StreamID() == stream &&
			p.AsOf == sub.delivered && p.Sequence > sub.previewSeq && sub.previewRouteLive() {
			p.Gap = p.Sequence != sub.previewSeq+1 || sub.pendingPreview != nil
			sub.previewSeq = p.Sequence
			sub.pendingPreview = &p
			select {
			case sub.previewWake <- struct{}{}:
			default:
			}
		}
		sub.mu.Unlock()
	}
}

func validEvent(d *DurableEvent) bool {
	validID := func(id uint64) bool { return id > 0 && id <= maxCoordinate }
	if !validID(d.Sequence) || !validID(d.ExecutionId) {
		return false
	}
	switch detail := d.Detail.(type) {
	case *pb.DurableEvent_AssistantMessage:
		m := detail.AssistantMessage
		return m.Epoch != 0 && len(m.DisplayText) > 0 && len(m.DisplayText) <= maxFrame-1024 && !bytes.ContainsRune([]byte(m.DisplayText), 0)
	case *pb.DurableEvent_ToolOffered:
		o := detail.ToolOffered
		return validID(o.OperationId) && validID(o.AttemptId) && validID(o.Generation) && validPrimitive(o.Primitive) && len(o.ArgumentsJson) <= 262144
	case *pb.DurableEvent_ToolOutput:
		o := detail.ToolOutput
		return validID(o.OperationId) && o.Sequence != 0 && (o.Channel == Stdout || o.Channel == Stderr) && len(o.Data) > 0 && len(o.Data) <= maxOutput
	case *pb.DurableEvent_ToolObservation:
		o := detail.ToolObservation
		return validID(o.OperationId) && o.Disposition != nil && o.Disposition.Outcome > 0 && o.Disposition.Outcome <= ToolAmbiguous && len(o.Disposition.Detail) <= 4096
	case *pb.DurableEvent_LegacyToolEvent:
		return len(detail.LegacyToolEvent.V1Event) > 0 && len(detail.LegacyToolEvent.V1Event) <= 262144
	default:
		return true
	}
}
