package relmoor

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"errors"
	"fmt"
	"math/rand/v2"
	"net"
	"sort"
	"sync"
	"time"

	pb "github.com/Ryan-Kilgore/relmoor/sdk/go/internal/wirepb"
	"github.com/quic-go/quic-go"
	"google.golang.org/protobuf/proto"
)

type ConnectionConfig struct {
	Address, ServerName string
	CAPEM               []byte
	Binding, Instance   ID
	BindingVersion      uint64
	PairingKey          ed25519.PrivateKey
	DisableDatagrams    bool
	Timeout             time.Duration
}

type Failure struct {
	Kind                 FailureKind
	Detail               string
	RetryAfter           time.Duration
	Retryable            bool
	MinAvailableSequence *uint64
	Archived             *bool
}

type FailureKind = pb.Failure_Kind

const (
	InvalidRequest  = pb.Failure_INVALID
	Unauthenticated = pb.Failure_UNAUTHENTICATED
	Forbidden       = pb.Failure_FORBIDDEN
	Conflict        = pb.Failure_CONFLICT
	Unavailable     = pb.Failure_UNAVAILABLE
	ProviderFailure = pb.Failure_PROVIDER
	RateLimit       = pb.Failure_RATE_LIMIT
	InternalFailure = pb.Failure_INTERNAL
	CursorExpired   = pb.Failure_CURSOR_EXPIRED
	BudgetExceeded  = pb.Failure_BUDGET_EXCEEDED
	AmbiguousEffect = pb.Failure_AMBIGUOUS_EFFECT
)

func (f *Failure) Error() string { return f.Kind.String() + ": " + f.Detail }
func decodeFailure(body []byte) error {
	var f pb.Failure
	if err := decode(body, &f); err != nil {
		return err
	}
	expired := f.Kind == CursorExpired
	if f.Kind < 1 || f.Kind > pb.Failure_AMBIGUOUS_EFFECT || expired != (f.MinAvailableSequence != nil && f.Archived != nil) ||
		(!expired && (f.MinAvailableSequence != nil || f.Archived != nil)) || f.GetMinAvailableSequence() > maxCoordinate {
		return ErrProtocol
	}
	return &Failure{f.Kind, f.Detail, time.Duration(f.RetryAfterSeconds) * time.Second, f.Retryable, f.MinAvailableSequence, f.Archived}
}

type UnknownReceipt struct {
	ID    RequestID
	Cause error
}

func (e *UnknownReceipt) Error() string { return fmt.Sprintf("unknown receipt %s: %v", e.ID, e.Cause) }
func (e *UnknownReceipt) Unwrap() error { return e.Cause }

type RequestLost struct {
	ID    RequestID
	Cause error
}

func (e *RequestLost) Error() string { return fmt.Sprintf("request %s lost: %v", e.ID, e.Cause) }
func (e *RequestLost) Unwrap() error { return e.Cause }

type association struct {
	conn      *quic.Conn
	control   *quic.Stream
	welcome   *pb.Welcome
	write     sync.Mutex
	mu        sync.Mutex
	replies   map[ID]chan []byte // A nil channel reserves an abandoned request ID.
	probes    map[uint64]probeWait
	nextProbe uint64
	long, rpc chan struct{}
	routes    map[quic.StreamID]*Subscription
	runner    *runnerState
}

type Client struct {
	cfg     ConnectionConfig
	tls     *tls.Config
	ctx     context.Context
	cancel  context.CancelFunc
	mu      sync.Mutex
	current *association
	changed chan struct{}
	roles   uint32
	runner  *runnerState
	done    chan struct{}
	stopErr error
}

func Dial(ctx context.Context, cfg ConnectionConfig) (*Client, error) { return dial(ctx, cfg, 1, nil) }
func DialCombined(ctx context.Context, cfg ConnectionConfig, rc RunnerConfig) (*Client, error) {
	return dial(ctx, cfg, 3, &rc)
}

func dial(ctx context.Context, cfg ConnectionConfig, roles uint32, rc *RunnerConfig) (*Client, error) {
	if cfg.Binding == (ID{}) || cfg.BindingVersion == 0 || cfg.BindingVersion > maxCoordinate || len(cfg.PairingKey) != ed25519.PrivateKeySize {
		return nil, errors.New("invalid pairing identity")
	}
	if cfg.Instance == (ID{}) {
		cfg.Instance = NewID()
	}
	if cfg.Timeout <= 0 {
		cfg.Timeout = 5 * time.Second
	}
	host, _, err := net.SplitHostPort(cfg.Address)
	if err != nil {
		return nil, err
	}
	if cfg.ServerName == "" {
		cfg.ServerName = host
	}
	roots := x509.NewCertPool()
	if !roots.AppendCertsFromPEM(cfg.CAPEM) {
		return nil, errors.New("server CA PEM is required")
	}
	cfg.PairingKey = bytes.Clone(cfg.PairingKey)
	lifetime, cancel := context.WithCancel(context.Background())
	client := &Client{cfg: cfg, tls: &tls.Config{ServerName: cfg.ServerName, RootCAs: roots, MinVersion: tls.VersionTLS13, NextProtos: []string{"harness"}}, ctx: lifetime, cancel: cancel, roles: roles, done: make(chan struct{}), changed: make(chan struct{})}
	if rc != nil {
		client.runner, err = newRunner(cfg, *rc)
		if err != nil {
			cancel()
			return nil, err
		}
	}
	client.current, err = client.connect(ctx)
	if err != nil {
		cancel()
		return nil, err
	}
	if rc != nil && rc.OnError != nil {
		go func() {
			for {
				select {
				case <-client.ctx.Done():
					return
				case err := <-client.runner.errors:
					rc.OnError(err)
				}
			}
		}()
	}
	client.current.startWorkers()
	go client.maintain()
	return client, nil
}

func (c *Client) connect(ctx context.Context) (a *association, err error) {
	ctx, cancel := context.WithTimeout(ctx, c.cfg.Timeout)
	defer cancel()
	conn, err := quic.DialAddr(ctx, c.cfg.Address, c.tls, &quic.Config{
		Versions: []quic.Version{quic.Version1}, MaxIncomingStreams: 16, MaxIncomingUniStreams: -1, RequireStreamCreditRelease: true,
		KeepAlivePeriod: 5 * time.Second, MaxIdleTimeout: 30 * time.Second, EnableDatagrams: !c.cfg.DisableDatagrams,
	})
	if err != nil {
		return nil, err
	}
	defer func() {
		if err != nil {
			_ = conn.CloseWithError(closeProtocol, "negotiation failed")
		}
	}()
	s, err := conn.OpenStreamSync(ctx)
	if err != nil {
		return nil, err
	}
	s.SetPriority(0, false)
	if s.StreamID() != 0 {
		return nil, ErrProtocol
	}
	stop := streamDeadline(ctx, s)
	defer stop()
	state := conn.ConnectionState()
	exporter, err := state.TLS.ExportKeyingMaterial("EXPORTER-Core3-v2-Pairing", c.cfg.Binding[:], 32)
	if err != nil {
		return nil, err
	}
	hello := &pb.Hello{BindingId: c.cfg.Binding[:], BindingVersion: c.cfg.BindingVersion, Roles: c.roles, InstanceId: c.cfg.Instance[:]}
	if state.SupportsDatagrams.Local && state.SupportsDatagrams.Remote {
		hello.Capabilities = 1
	}
	if c.runner != nil {
		hello.Primitives = c.runner.primitives()
	}
	hello.PairingProof = ed25519.Sign(c.cfg.PairingKey, pairingStatement(exporter, hello))
	id := NewID()
	data, err := child(requestHello, id, hello)
	if err != nil {
		return nil, err
	}
	if _, err = s.Write([]byte{laneControl, 0x48, 0x4c, 1}); err != nil {
		return nil, err
	}
	if err = send(s, data, maxControl); err != nil {
		return nil, err
	}
	reply, err := frame(s, maxControl)
	if err != nil {
		return nil, err
	}
	w := new(pb.Welcome)
	if err = match(reply, replyWelcome, id, w); err != nil {
		return nil, fmt.Errorf("Welcome reply opcode %d length %d: %w", reply[0], len(reply), err)
	}
	if !validWelcome(w, hello) {
		return nil, fmt.Errorf("invalid Welcome roles=%d capabilities=%d limits=%v: %w", w.Roles, w.Capabilities, w.Limits, ErrProtocol)
	}
	if c.runner != nil && !c.runner.identity.matches(w) {
		return nil, fmt.Errorf("runner identity differs in Welcome: %w", ErrProtocol)
	}
	long := min(39, int(w.Limits.MaxAttachments))
	a = &association{conn: conn, control: s, welcome: w, replies: make(map[ID]chan []byte), probes: make(map[uint64]probeWait),
		long: make(chan struct{}, long), rpc: make(chan struct{}, 8), routes: make(map[quic.StreamID]*Subscription), runner: c.runner}
	return a, nil
}

func (a *association) startWorkers() {
	go a.readControl()
	go a.acceptTools()
	if a.welcome.Capabilities&1 != 0 {
		go a.readDatagrams()
	}
}

func pairingStatement(exporter []byte, h *pb.Hello) []byte {
	b := append([]byte("harness-lanes-pair/1\x00"), exporter...)
	b = append(b, h.BindingId...)
	b = binary.BigEndian.AppendUint64(b, h.BindingVersion)
	b = binary.BigEndian.AppendUint32(b, h.Roles)
	b = append(b, h.InstanceId...)
	b = binary.BigEndian.AppendUint64(b, h.Capabilities)
	b = binary.BigEndian.AppendUint16(b, uint16(len(h.Primitives)))
	for _, p := range h.Primitives {
		b = appendPrimitive(b, p.Action, p.Version)
	}
	return b
}
func appendPrimitive(b []byte, action string, version uint32) []byte {
	b = binary.BigEndian.AppendUint32(b, uint32(len(action)))
	b = append(b, action...)
	return binary.BigEndian.AppendUint32(b, version)
}
func validWelcome(w *pb.Welcome, h *pb.Hello) bool {
	l := w.Limits
	if !bytes.Equal(w.BindingId, h.BindingId) || !bytes.Equal(w.InstanceId, h.InstanceId) || w.BindingVersion != h.BindingVersion ||
		w.Roles != h.Roles || w.Capabilities & ^h.Capabilities != 0 || len(w.OwnerId) != 16 || len(w.WorkspaceId) != 16 ||
		l == nil || l.MaxFrameBytes == 0 || l.MaxFrameBytes > maxFrame || l.MaxPreviewBytes > 4096 || l.MaxChunkBytes > maxOutput ||
		l.MaxActiveAssociations == 0 {
		return false
	}
	if w.Roles&2 == 0 && (len(w.RunnerId) != 0 || len(w.ObserverId) != 0 || w.RunnerIncarnation != 0 || w.ObserverKeyVersion != 0) {
		return false
	}
	if len(w.Primitives) > len(h.Primitives) {
		return false
	}
	order := func(a, b *pb.Primitive) bool {
		return a.Action < b.Action || (a.Action == b.Action && a.Version < b.Version)
	}
	for i, p := range w.Primitives {
		j := sort.Search(len(h.Primitives), func(j int) bool { return !order(h.Primitives[j], p) })
		if j == len(h.Primitives) || order(p, h.Primitives[j]) || i > 0 && !order(w.Primitives[i-1], p) ||
			(p.RoutingClass != pb.RoutingClass_EXTERNAL_RUNNER && p.RoutingClass != pb.RoutingClass_ROUTING_CLASS_UNSPECIFIED) {
			return false
		}
	}
	return true
}

const reconnectGrace = 30 * time.Second

func (c *Client) maintain() {
	defer close(c.done)
	a := c.current
	var recoveredProtocol time.Time
	for {
		select {
		case <-c.ctx.Done():
			return
		case <-a.conn.Context().Done():
		}
		cause := context.Cause(a.conn.Context())
		protocol := remoteClose(cause, closeProtocol)
		if (protocol && time.Since(recoveredProtocol) < reconnectGrace) || (!protocol && terminalConnection(cause)) {
			c.stop(cause)
			return
		}
		next, err := c.reconnect(a, cause, protocol)
		if err != nil {
			if c.ctx.Err() == nil {
				c.stop(err)
			}
			return
		}
		c.mu.Lock()
		if c.ctx.Err() != nil {
			c.mu.Unlock()
			_ = next.conn.CloseWithError(0, "closed")
			return
		}
		next.startWorkers()
		c.current = next
		close(c.changed)
		c.changed = make(chan struct{})
		c.mu.Unlock()
		if protocol {
			recoveredProtocol = time.Now()
		}
		a = next
	}
}

func (c *Client) reconnect(previous *association, cause error, protocol bool) (*association, error) {
	var deadline time.Time
	if protocol {
		deadline = time.Now().Add(reconnectGrace)
	}
	for backoff := 100 * time.Millisecond; ; backoff = min(3*time.Second, 2*backoff) {
		delay := min(3*time.Second, backoff+time.Duration(rand.Int64N(int64(backoff/3))))
		if !deadline.IsZero() {
			remaining := time.Until(deadline)
			if remaining <= 0 {
				return nil, fmt.Errorf("reconnect grace expired: %w", cause)
			}
			delay = min(delay, remaining)
		}
		select {
		case <-c.ctx.Done():
			return nil, c.ctx.Err()
		case <-time.After(delay):
		}
		if !deadline.IsZero() && !time.Now().Before(deadline) {
			return nil, fmt.Errorf("reconnect grace expired: %w", cause)
		}
		ctx, cancel := c.ctx, func() {}
		if !deadline.IsZero() {
			ctx, cancel = context.WithDeadline(ctx, deadline)
		}
		next, err := c.connect(ctx)
		cancel()
		if err == nil {
			if !bytes.Equal(previous.welcome.OwnerId, next.welcome.OwnerId) || !bytes.Equal(previous.welcome.WorkspaceId, next.welcome.WorkspaceId) {
				_ = next.conn.CloseWithError(closeProtocol, "authority changed on reconnect")
				return nil, ErrProtocol
			}
			return next, nil
		}
		if remoteClose(err, closeAuthFailed) {
			if deadline.IsZero() {
				deadline = time.Now().Add(reconnectGrace)
			}
			cause = err
		} else if terminalConnection(err) {
			return nil, err
		}
	}
}

func (c *Client) stop(err error) {
	c.mu.Lock()
	c.stopErr = err
	c.mu.Unlock()
	c.cancel()
}

// Err reports the terminal connection error, or nil while the client is active
// or after an explicit close.
func (c *Client) Err() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.stopErr
}

func (c *Client) closedError() error {
	if err := c.Err(); err != nil {
		return errors.Join(ErrClosed, err)
	}
	return ErrClosed
}

func (c *Client) Close() error {
	c.cancel()
	c.mu.Lock()
	a := c.current
	c.mu.Unlock()
	return a.conn.CloseWithError(0, "closed")
}

// Shutdown closes the association and waits for tool exchanges to drain.
func (c *Client) Shutdown(ctx context.Context) error {
	_ = c.Close()
	if c.runner != nil {
		select {
		case <-c.runner.drain():
		case <-ctx.Done():
			return ctx.Err()
		}
	}
	select {
	case <-c.done:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}
func (c *Client) Done() <-chan struct{} { return c.done }
func (c *Client) association(ctx context.Context, wait bool) (*association, error) {
	for {
		if c.ctx.Err() != nil {
			return nil, c.closedError()
		}
		if ctx.Err() != nil {
			return nil, ctx.Err()
		}
		c.mu.Lock()
		a, changed := c.current, c.changed
		c.mu.Unlock()
		if a.conn.Context().Err() == nil {
			return a, nil
		}
		if !wait {
			return nil, ErrUnavailable
		}
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-c.ctx.Done():
			return nil, c.closedError()
		case <-changed:
		}
	}
}
func streamDeadline(ctx context.Context, s *quic.Stream) func() {
	if deadline, ok := ctx.Deadline(); ok {
		_ = s.SetDeadline(deadline)
	}
	fired := make(chan struct{})
	stop := context.AfterFunc(ctx, func() { _ = s.SetDeadline(time.Now()); close(fired) })
	return func() {
		if !stop() {
			<-fired
		}
		_ = s.SetDeadline(time.Time{})
	}
}

func (a *association) readControl() {
	for {
		b, err := frame(a.control, maxControl)
		if err != nil {
			break
		}
		if len(b) == 9 && b[0] == reliablePong {
			a.pong(binary.BigEndian.Uint64(b[1:]), false)
			continue
		}
		if len(b) < 17 {
			break
		}
		id := ID(b[1:17])
		if id == (ID{}) {
			break
		}
		if b[0] == replyToolSettled && a.runner != nil {
			if !a.runner.settled(id, b[17:]) {
				break
			}
			continue
		}
		a.mu.Lock()
		ch, known := a.replies[id]
		delete(a.replies, id)
		a.mu.Unlock()
		if !known {
			if b[0] == replyFailure && a.runner != nil {
				a.runner.report(decodeFailure(b[17:]))
				continue
			}
			break
		}
		if ch != nil {
			ch <- b
		}
	}
	if a.conn.Context().Err() == nil {
		_ = a.conn.CloseWithError(closeProtocol, "control closed")
	}
}

const maxControlRequests = 64

func (a *association) controlRequest(ctx context.Context, op, reply byte, id ID, in, out proto.Message) error {
	b, err := child(op, id, in)
	if err != nil {
		return err
	}
	if len(b) > maxControl {
		return ErrProtocol
	}
	response := make(chan []byte, 1)
	a.mu.Lock()
	if _, exists := a.replies[id]; exists || len(a.replies) >= maxControlRequests {
		a.mu.Unlock()
		return ErrUnavailable
	}
	a.replies[id] = response
	a.mu.Unlock()
	if err = a.controlSend(ctx, b); err != nil {
		_ = a.conn.CloseWithError(closeProtocol, "control write failed")
		return err
	}
	select {
	case b = <-response:
		err = match(b, reply, id, out)
		if errors.Is(err, ErrProtocol) {
			_ = a.conn.CloseWithError(closeProtocol, "invalid control reply")
		}
		return err
	case <-ctx.Done():
		a.abandonControl(id, response)
		return ctx.Err()
	case <-a.conn.Context().Done():
		return ErrUnavailable
	}
}

func (a *association) abandonControl(id ID, response chan []byte) {
	a.mu.Lock()
	if a.replies[id] == response {
		a.replies[id] = nil
	}
	full := len(a.replies) == maxControlRequests
	if full {
		for _, ch := range a.replies {
			if ch != nil {
				full = false
				break
			}
		}
	}
	a.mu.Unlock()
	if full {
		// Only this association can receive the late replies. Replace it when
		// abandoned IDs occupy the entire bounded table.
		_ = a.conn.CloseWithError(0, "control correlation capacity exhausted")
	}
}
func (a *association) controlSend(ctx context.Context, b []byte) error {
	a.write.Lock()
	defer a.write.Unlock()
	stop := writeDeadline(ctx, a.control)
	defer stop()
	return send(a.control, b, maxControl)
}

func writeDeadline(ctx context.Context, s *quic.Stream) func() {
	if deadline, ok := ctx.Deadline(); ok {
		_ = s.SetWriteDeadline(deadline)
	}
	fired := make(chan struct{})
	stop := context.AfterFunc(ctx, func() { _ = s.SetWriteDeadline(time.Now()); close(fired) })
	return func() {
		if !stop() {
			<-fired
		}
		_ = s.SetWriteDeadline(time.Time{})
	}
}

func remoteClose(err error, code quic.ApplicationErrorCode) bool {
	var app *quic.ApplicationError
	return errors.As(err, &app) && app.Remote && app.ErrorCode == code
}

func applicationProtocolError(err error) bool {
	var app *quic.ApplicationError
	return errors.As(err, &app) && app.ErrorCode == closeProtocol
}

func terminalConnection(err error) bool {
	var failure *Failure
	var transport *quic.TransportError
	return errors.Is(err, ErrProtocol) ||
		(errors.As(err, &failure) && (failure.Kind == pb.Failure_UNAUTHENTICATED || failure.Kind == pb.Failure_FORBIDDEN)) ||
		(errors.As(err, &transport) && transport.ErrorCode >= 0x100 && transport.ErrorCode <= 0x1ff) ||
		applicationProtocolError(err) || remoteClose(err, closeAuthFailed) || remoteClose(err, closeSuperseded)
}

// WaitReady waits for an authenticated association after a recoverable loss.
func (c *Client) WaitReady(ctx context.Context) error {
	_, err := c.association(ctx, true)
	return err
}

// ConnectionInfo contains the limits of the current authenticated association.
type ConnectionInfo struct {
	Owner, Workspace, Instance ID
	Datagrams                  bool
	MaxFrameBytes              uint32
	MaxToolChunkBytes          uint32
	MaxLongLivedStreams        int
}

// Info returns the current association's identity and limits.
func (c *Client) Info() (ConnectionInfo, error) {
	a, err := c.association(context.Background(), false)
	if err != nil {
		return ConnectionInfo{}, err
	}
	w := a.welcome
	return ConnectionInfo{
		Owner: ID(w.OwnerId), Workspace: ID(w.WorkspaceId), Instance: ID(w.InstanceId),
		Datagrams: w.Capabilities&1 != 0, MaxFrameBytes: w.Limits.MaxFrameBytes,
		MaxToolChunkBytes: w.Limits.MaxChunkBytes, MaxLongLivedStreams: cap(a.long),
	}, nil
}
