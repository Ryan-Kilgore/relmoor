package relmoor

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"sort"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	pb "github.com/Ryan-Kilgore/relmoor/sdk/go/internal/wirepb"
	"github.com/quic-go/quic-go"
	"google.golang.org/protobuf/proto"
)

type Primitive struct {
	Action  string
	Version uint32
}
type Attempt struct {
	Session                                   ID
	Execution, Operation, Attempt, Generation uint64
	Nonce                                     ID
}

// ToolError reports a runner failure after the tool lane identified its attempt.
type ToolError struct {
	Attempt Attempt
	Cause   error
}

func (e *ToolError) Error() string {
	return fmt.Sprintf("tool %s/%d/%d/%d/%d: %v", e.Attempt.Session, e.Attempt.Execution,
		e.Attempt.Operation, e.Attempt.Attempt, e.Attempt.Generation, e.Cause)
}
func (e *ToolError) Unwrap() error { return e.Cause }

func (a Attempt) key() []byte {
	b := append([]byte{}, a.Session[:]...)
	for _, n := range []uint64{a.Execution, a.Operation, a.Attempt, a.Generation} {
		b = binary.BigEndian.AppendUint64(b, n)
	}
	return b
}
func (a Attempt) valid() bool {
	for _, n := range []uint64{a.Execution, a.Operation, a.Attempt, a.Generation} {
		if n == 0 || n > maxCoordinate {
			return false
		}
	}
	return true
}
func fromRef(r *pb.AttemptRef) (Attempt, bool) {
	if r == nil || len(r.SessionId) != 16 || len(r.Nonce) != 16 {
		return Attempt{}, false
	}
	a := Attempt{ID(r.SessionId), r.ExecutionId, r.OperationId, r.AttemptId, r.Generation, ID(r.Nonce)}
	return a, a.valid()
}

type RunnerIdentity struct {
	Owner, Workspace, Runner, Observer ID
	Incarnation, ObserverKeyVersion    uint64
}

func (i RunnerIdentity) matches(w *pb.Welcome) bool {
	return bytes.Equal(i.Owner[:], w.OwnerId) && bytes.Equal(i.Workspace[:], w.WorkspaceId) &&
		bytes.Equal(i.Runner[:], w.RunnerId) && bytes.Equal(i.Observer[:], w.ObserverId) &&
		i.Incarnation == w.RunnerIncarnation && i.ObserverKeyVersion == w.ObserverKeyVersion
}

type Invocation struct {
	Attempt         Attempt
	Primitive       Primitive
	Arguments       []byte
	ArgumentsSHA256 [32]byte
	SnapshotSHA256  *[32]byte
}
type Outcome = pb.Outcome

const (
	Succeeded     = pb.Outcome_SUCCEEDED
	ToolFailed    = pb.Outcome_FAILED
	Declined      = pb.Outcome_DECLINED
	ToolCanceled  = pb.Outcome_CANCELED
	TimedOut      = pb.Outcome_TIMED_OUT
	ToolAmbiguous = pb.Outcome_AMBIGUOUS
)

type Result struct {
	Outcome   Outcome
	ExitCode  *int32
	Signal    *uint32
	Detail    string
	Truncated bool
}
type Handler struct {
	Validate func(Invocation) error
	Execute  func(context.Context, Invocation, io.Writer, io.Writer) Result
}
type RunnerConfig struct {
	Identity    RunnerIdentity
	ObserverKey ed25519.PrivateKey
	Journal     *Journal
	Handlers    map[Primitive]Handler
	Approve     func(context.Context, Invocation) bool
	OnError     func(error)
	MaxParallel int
}
type runnerState struct {
	identity       RunnerIdentity
	binding        ID
	bindingVersion uint64
	key            ed25519.PrivateKey
	journal        *Journal
	handlers       map[Primitive]Handler
	approve        func(context.Context, Invocation) bool
	errors         chan error
	running        chan struct{}
	jobsMu         sync.Mutex
	jobs           sync.WaitGroup
	stopping       bool
	drained        chan struct{}
}

func newRunner(cfg ConnectionConfig, in RunnerConfig) (*runnerState, error) {
	i := in.Identity
	if i.Owner == (ID{}) || i.Workspace == (ID{}) || i.Runner == (ID{}) || i.Observer == (ID{}) ||
		i.Incarnation == 0 || i.Incarnation > maxCoordinate || i.ObserverKeyVersion == 0 || i.ObserverKeyVersion > maxCoordinate ||
		len(in.ObserverKey) != ed25519.PrivateKeySize || in.Journal == nil || in.Approve == nil || len(in.Handlers) > 64 ||
		bytes.Equal(cfg.PairingKey.Public().(ed25519.PublicKey), in.ObserverKey.Public().(ed25519.PublicKey)) {
		return nil, errors.New("invalid runner authority or policy")
	}
	if in.MaxParallel == 0 {
		in.MaxParallel = 4
	}
	if in.MaxParallel < 1 || in.MaxParallel > 16 {
		return nil, errors.New("invalid runner concurrency")
	}
	handlers := make(map[Primitive]Handler, len(in.Handlers))
	for p, h := range in.Handlers {
		if p.Version == 0 || len(p.Action) == 0 || len(p.Action) > 64 || strings.IndexFunc(p.Action, func(r rune) bool { return r < 1 || r > 127 }) >= 0 ||
			h.Validate == nil || h.Execute == nil {
			return nil, errors.New("invalid runner handler")
		}
		handlers[p] = h
	}
	stable, err := json.Marshal(struct {
		Endpoint, Name string
		CA             [32]byte
		Binding        ID
		Version        uint64
		Identity       RunnerIdentity
		ObserverKey    []byte
	}{
		cfg.Address, cfg.ServerName, sha256.Sum256(cfg.CAPEM), cfg.Binding, cfg.BindingVersion, i, in.ObserverKey.Public().(ed25519.PublicKey)})
	if err != nil {
		return nil, err
	}
	if err = in.Journal.scope(sha256.Sum256(stable)); err != nil {
		return nil, err
	}
	r := &runnerState{
		identity: i, binding: cfg.Binding, bindingVersion: cfg.BindingVersion, key: bytes.Clone(in.ObserverKey),
		journal: in.Journal, handlers: handlers, approve: in.Approve, running: make(chan struct{}, in.MaxParallel), drained: make(chan struct{}),
	}
	if in.OnError != nil {
		r.errors = make(chan error, 32)
	}
	return r, nil
}
func (r *runnerState) report(err error) {
	if err != nil && r.errors != nil {
		select {
		case r.errors <- err:
		default:
		}
	}
}
func (r *runnerState) primitives() []*pb.Primitive {
	out := make([]*pb.Primitive, 0, len(r.handlers))
	for p := range r.handlers {
		out = append(out, &pb.Primitive{Action: p.Action, Version: p.Version, RoutingClass: pb.RoutingClass_EXTERNAL_RUNNER})
	}
	sort.Slice(out, func(i, j int) bool {
		return out[i].Action < out[j].Action || out[i].Action == out[j].Action && out[i].Version < out[j].Version
	})
	return out
}
func RunRunner(ctx context.Context, cfg ConnectionConfig, runner RunnerConfig) error {
	client, err := dial(ctx, cfg, 2, &runner)
	if err != nil {
		if canceled := ctx.Err(); canceled != nil {
			return errors.Join(canceled, err)
		}
		return err
	}
	select {
	case <-ctx.Done():
		err = ctx.Err()
	case <-client.Done():
		err = client.closedError()
	}
	cleanup, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	return errors.Join(err, client.Shutdown(cleanup))
}

func (r *runnerState) beginJob() bool {
	r.jobsMu.Lock()
	defer r.jobsMu.Unlock()
	if r.stopping {
		return false
	}
	r.jobs.Add(1)
	return true
}
func (r *runnerState) drain() <-chan struct{} {
	r.jobsMu.Lock()
	defer r.jobsMu.Unlock()
	if !r.stopping {
		r.stopping = true
		go func() { r.jobs.Wait(); close(r.drained) }()
	}
	return r.drained
}
func (a *association) acceptTools() {
	for {
		s, err := a.conn.AcceptStream(a.conn.Context())
		if err != nil {
			return
		}
		if a.runner == nil {
			_ = a.conn.CloseWithError(closeProtocol, "unexpected tool stream")
			return
		}
		if !a.runner.beginJob() {
			s.CancelRead(1)
			s.CancelWrite(1)
			s.ReleaseStreamCredit()
			continue
		}
		go func() {
			defer a.runner.jobs.Done()
			defer s.ReleaseStreamCredit()
			select {
			case a.runner.running <- struct{}{}:
				defer func() { <-a.runner.running }()
				a.runner.report(a.tool(s))
			case <-a.conn.Context().Done():
			}
		}()
	}
}

func (a *association) tool(s *quic.Stream) (err error) {
	r := a.runner
	good := false
	defer func() {
		if !good {
			s.CancelRead(1)
			s.CancelWrite(1)
		}
	}()
	s.SetPriority(1, true)
	_ = s.SetReadDeadline(time.Now().Add(5 * time.Second))
	var p [66]byte
	if _, err = io.ReadFull(s, p[:]); err != nil {
		return err
	}
	if p[0] != laneTool || p[1] > 1 || s.StreamID()%4 != 1 {
		return ErrProtocol
	}
	attempt := Attempt{ID(p[2:18]), binary.BigEndian.Uint64(p[18:]), binary.BigEndian.Uint64(p[26:]), binary.BigEndian.Uint64(p[34:]), binary.BigEndian.Uint64(p[42:]), ID(p[50:66])}
	if !attempt.valid() {
		return ErrProtocol
	}
	defer func() {
		if err != nil {
			err = &ToolError{Attempt: attempt, Cause: err}
		}
	}()
	limit := int(a.welcome.Limits.MaxFrameBytes)
	b, err := frame(s, limit)
	if err != nil {
		return err
	}
	_ = s.SetReadDeadline(time.Time{})
	ctx, cancel := context.WithCancel(a.conn.Context())
	defer cancel()
	// The exchange job is already counted, so its reader can join the same
	// wait group even if shutdown has started waiting.
	r.jobs.Go(func() { a.toolCancel(s, attempt, cancel) })
	chunkLimit := min(int(a.welcome.Limits.MaxChunkBytes), limit-6)
	var evidence journalRecord
	if p[1] == 1 {
		if len(b) != 1 || b[0] != serverReconcile {
			return ErrProtocol
		}
		evidence, err = r.journal.load(attempt)
		if err != nil {
			return fmt.Errorf("reconcile: %w", err)
		}
		if err = r.verifyEvidence(evidence, a.welcome, chunkLimit); err != nil {
			return err
		}
		if err = sendReceipt(s, limit); err != nil {
			return err
		}
		for _, chunk := range evidence.Chunks {
			_ = s.SetWriteDeadline(time.Now().Add(5 * time.Second))
			if err = sendChunk(s, chunk, limit); err != nil {
				return err
			}
		}
	} else {
		if b[0] != serverDispatch {
			return ErrProtocol
		}
		dispatch := new(pb.ToolDispatch)
		if err = decode(b[1:], dispatch); err != nil {
			return err
		}
		if !dispatchScope(r, dispatch) {
			_ = a.conn.CloseWithError(closeProtocol, "misaddressed tool dispatch")
			return ErrProtocol
		}
		if !validPrimitive(dispatch.Primitive) || chunkLimit < 1 {
			return ErrProtocol
		}
		primitive := Primitive{dispatch.Primitive.Action, dispatch.Primitive.Version}
		handler, ok := r.handlers[primitive]
		if !ok || !advertised(a.welcome, primitive) {
			return ErrProtocol
		}
		raw := dispatch.ArgumentsJson
		sum := sha256.Sum256(raw)
		if !bytes.Equal(sum[:], dispatch.ArgumentsSha256) || validateArguments(raw) != nil {
			return errArguments
		}
		invocation := Invocation{Attempt: attempt, Primitive: primitive, Arguments: raw, ArgumentsSHA256: sum}
		if dispatch.SnapshotSha256 != nil {
			if len(dispatch.SnapshotSha256) != 32 {
				return ErrProtocol
			}
			digest := [32]byte(dispatch.SnapshotSha256)
			invocation.SnapshotSHA256 = &digest
		}
		if err = handler.Validate(cloneInvocation(invocation)); err != nil {
			return err
		}
		if err = ctx.Err(); err != nil {
			return err
		}
		approved := r.approve(ctx, cloneInvocation(invocation))
		if ctx.Err() != nil {
			return ctx.Err()
		}
		if !approved {
			completion, err := r.completion(invocation, nil, Result{Outcome: Declined, Detail: "Local approval denied."}, chunkLimit, limit)
			if err != nil {
				return err
			}
			evidence = journalRecord{Intent: invocation, Completion: completion}
			if err = r.journal.insertRecord(evidence); err != nil {
				return err
			}
			if err = sendReceipt(s, limit); err != nil {
				return err
			}
		} else {
			evidence.Completion, err = r.execute(ctx, a.conn.Context(), cancel, s, handler, invocation, chunkLimit, limit)
			if err != nil {
				return err
			}
		}
	}
	_ = s.SetWriteDeadline(time.Now().Add(5 * time.Second))
	if err = send(s, append([]byte{runnerCompletion}, evidence.Completion...), limit); err != nil {
		return err
	}
	if err = s.Close(); err != nil {
		return err
	}
	good = true
	return nil
}

func sendReceipt(s *quic.Stream, limit int) error {
	_ = s.SetWriteDeadline(time.Now().Add(5 * time.Second))
	err := send(s, []byte{runnerReceipt}, limit)
	_ = s.SetWriteDeadline(time.Time{})
	return err
}

func (r *runnerState) execute(ctx, transport context.Context, cancel context.CancelFunc, s *quic.Stream, handler Handler, invocation Invocation, chunkLimit, limit int) ([]byte, error) {
	if err := r.journal.insert(invocation); err != nil {
		return nil, err
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if err := sendReceipt(s, limit); err != nil {
		return nil, err
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	output := &outputBuffer{limit: chunkLimit, wake: make(chan struct{}, 1)}
	streamCtx, stopStreaming := context.WithCancel(transport)
	defer stopStreaming()
	streamed := make(chan error, 1)
	go func() {
		err := output.stream(streamCtx, s, limit)
		if err != nil {
			cancel()
		}
		streamed <- err
	}()
	joined := false
	defer func() {
		if !joined {
			stopStreaming()
			s.CancelWrite(1)
			<-streamed
		}
	}()
	result := handler.Execute(ctx, cloneInvocation(invocation), chunkWriter{output, 1}, chunkWriter{output, 2})
	output.mu.Lock()
	output.closed = true
	chunks := output.chunks
	result.Truncated = result.Truncated || output.truncated
	output.mu.Unlock()
	output.notify()
	completion, err := r.completion(invocation, chunks, result, chunkLimit, limit)
	if err != nil {
		return nil, err
	}
	if err = r.journal.update(invocation.Attempt, func(record *journalRecord) error {
		if len(record.Completion) != 0 {
			return errors.New("completion already saved")
		}
		record.Chunks, record.Completion = chunks, completion
		return nil
	}); err != nil {
		return nil, err
	}
	err = <-streamed
	joined = true
	if err != nil {
		return nil, err
	}
	return completion, nil
}

func (r *runnerState) completion(invocation Invocation, chunks []outputChunk, result Result, chunkLimit, limit int) ([]byte, error) {
	if result.Outcome < 1 || result.Outcome > TimedOut || len(result.Detail) > 4096 || !utf8.ValidString(result.Detail) || strings.ContainsRune(result.Detail, 0) {
		return nil, errors.New("tool outcome unresolved")
	}
	if result.Outcome == Declined && (len(chunks) != 0 || result.ExitCode != nil || result.Signal != nil || result.Truncated) {
		return nil, errors.New("decline contains evidence of execution")
	}
	d := &pb.Disposition{Outcome: result.Outcome, ExitCode: result.ExitCode, Signal: result.Signal, Detail: result.Detail, Truncated: result.Truncated, FinalSequence: uint32(len(chunks))}
	digest, err := hashChunks(chunks, chunkLimit)
	if err != nil {
		return nil, err
	}
	id := NewID()
	terminal := &pb.ToolCompletion{RequestId: id[:], Disposition: d, ChunkSha256: digest[:]}
	terminal.Signature = ed25519.Sign(r.key, r.join(invocation, digest, d))
	data, err := proto.MarshalOptions{Deterministic: true}.Marshal(terminal)
	if err == nil && len(data)+1 > limit {
		return nil, ErrProtocol
	}
	return data, err
}

func cloneInvocation(i Invocation) Invocation {
	i.Arguments = bytes.Clone(i.Arguments)
	if i.SnapshotSHA256 != nil {
		v := *i.SnapshotSHA256
		i.SnapshotSHA256 = &v
	}
	return i
}
func dispatchScope(r *runnerState, d *pb.ToolDispatch) bool {
	i := r.identity
	return bytes.Equal(d.OwnerId, i.Owner[:]) && bytes.Equal(d.WorkspaceId, i.Workspace[:]) && bytes.Equal(d.RunnerId, i.Runner[:]) &&
		bytes.Equal(d.ObserverId, i.Observer[:]) && bytes.Equal(d.RunnerBindingId, r.binding[:]) && d.RunnerBindingVersion == r.bindingVersion &&
		d.RunnerIncarnation == i.Incarnation && d.ObserverKeyVersion == i.ObserverKeyVersion
}
func advertised(w *pb.Welcome, p Primitive) bool {
	for _, v := range w.Primitives {
		if v.Action == p.Action && v.Version == p.Version {
			return true
		}
	}
	return false
}
func (a *association) toolCancel(s *quic.Stream, attempt Attempt, cancel context.CancelFunc) {
	for {
		b, err := frame(s, int(a.welcome.Limits.MaxFrameBytes))
		if err == io.EOF {
			cancel()
			return
		}
		if err != nil {
			cancel()
			return
		}
		var msg pb.ToolCancel
		var received Attempt
		ok := false
		if b[0] == serverCancel && decode(b[1:], &msg) == nil {
			received, ok = fromRef(msg.Ref)
		}
		if !ok || attempt != received {
			s.CancelRead(1)
			s.CancelWrite(1)
			cancel()
			return
		}
		cancel()
	}
}
func (r *runnerState) settled(id ID, b []byte) bool {
	var msg pb.ToolSettled
	if decode(b, &msg) != nil {
		return false
	}
	attempt, ok := fromRef(msg.Ref)
	if !ok {
		return false
	}
	err := r.journal.update(attempt, func(record *journalRecord) error {
		var comp pb.ToolCompletion
		if len(record.Completion) == 0 || decode(record.Completion, &comp) != nil || !bytes.Equal(comp.RequestId, id[:]) {
			return errors.New("settlement does not match saved evidence")
		}
		record.Settled = true
		return nil
	})
	r.report(err)
	return true
}
func (r *runnerState) verifyEvidence(e journalRecord, w *pb.Welcome, limit int) error {
	var terminal pb.ToolCompletion
	if !advertised(w, e.Intent.Primitive) || len(e.Completion) == 0 || len(e.Completion)+1 > int(w.Limits.MaxFrameBytes) ||
		decode(e.Completion, &terminal) != nil || len(terminal.RequestId) != 16 || ID(terminal.RequestId) == (ID{}) || terminal.Disposition == nil ||
		terminal.Disposition.FinalSequence != uint32(len(e.Chunks)) {
		return errors.New("unresolved journal evidence")
	}
	digest, err := hashChunks(e.Chunks, limit)
	if err != nil || sha256.Sum256(e.Intent.Arguments) != e.Intent.ArgumentsSHA256 || !bytes.Equal(terminal.ChunkSha256, digest[:]) ||
		!ed25519.Verify(r.key.Public().(ed25519.PublicKey), r.join(e.Intent, digest, terminal.Disposition), terminal.Signature) {
		return errors.New("journal evidence verification failed")
	}
	return nil
}

type outputChunk struct {
	Channel  byte
	Sequence uint32
	Data     []byte
}
type outputBuffer struct {
	mu                sync.Mutex
	limit, total      int
	chunks            []outputChunk
	truncated, closed bool
	wake              chan struct{}
}
type chunkWriter struct {
	output  *outputBuffer
	channel byte
}

func (w chunkWriter) Write(data []byte) (int, error) {
	o := w.output
	o.mu.Lock()
	defer o.mu.Unlock()
	if o.closed {
		return 0, io.ErrClosedPipe
	}
	n := len(data)
	for len(data) > 0 {
		if o.total == maxOutput || len(o.chunks) == 2048 {
			o.truncated = true
			break
		}
		take := min(len(data), o.limit, maxOutput-o.total)
		o.chunks = append(o.chunks, outputChunk{w.channel, uint32(len(o.chunks) + 1), bytes.Clone(data[:take])})
		o.total += take
		data = data[take:]
	}
	o.notify()
	return n, nil
}

func (o *outputBuffer) notify() {
	select {
	case o.wake <- struct{}{}:
	default:
	}
}

func (o *outputBuffer) stream(ctx context.Context, s *quic.Stream, limit int) error {
	index := 0
	for {
		o.mu.Lock()
		if index < len(o.chunks) {
			chunk := o.chunks[index]
			index++
			o.mu.Unlock()
			_ = s.SetWriteDeadline(time.Now().Add(5 * time.Second))
			if err := sendChunk(s, chunk, limit); err != nil {
				return err
			}
			continue
		}
		closed := o.closed
		o.mu.Unlock()
		if closed {
			return nil
		}
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-o.wake:
		}
	}
}
func hashChunks(chunks []outputChunk, limit int) ([32]byte, error) {
	var total int
	h := sha256.New()
	for i, c := range chunks {
		total += len(c.Data)
		if i >= 2048 || c.Sequence != uint32(i+1) || c.Channel < 1 || c.Channel > 2 || len(c.Data) == 0 || len(c.Data) > limit || total > maxOutput {
			return [32]byte{}, ErrProtocol
		}
		b := binary.BigEndian.AppendUint32(nil, c.Sequence)
		b = binary.BigEndian.AppendUint32(b, uint32(c.Channel))
		b = binary.BigEndian.AppendUint32(b, uint32(len(c.Data)))
		_, _ = h.Write(b)
		_, _ = h.Write(c.Data)
	}
	return [32]byte(h.Sum(nil)), nil
}
func sendChunk(s io.Writer, c outputChunk, limit int) error {
	b := binary.BigEndian.AppendUint32([]byte{runnerChunk}, c.Sequence)
	return send(s, append(append(b, c.Channel), c.Data...), limit)
}
func (r *runnerState) join(i Invocation, chunk [32]byte, d *pb.Disposition) []byte {
	b := append([]byte("core3-tool-join/v2\x00"), i.Attempt.key()...)
	b = append(b, i.Attempt.Nonce[:]...)
	b = append(b, r.identity.Owner[:]...)
	b = append(b, r.identity.Workspace[:]...)
	b = append(b, r.binding[:]...)
	b = binary.BigEndian.AppendUint64(b, r.bindingVersion)
	b = append(b, r.identity.Runner[:]...)
	b = binary.BigEndian.AppendUint64(b, r.identity.Incarnation)
	b = append(b, r.identity.Observer[:]...)
	b = binary.BigEndian.AppendUint64(b, r.identity.ObserverKeyVersion)
	b = appendPrimitive(b, i.Primitive.Action, i.Primitive.Version)
	b = append(b, i.ArgumentsSHA256[:]...)
	if i.SnapshotSHA256 != nil {
		b = append(append(b, 1), i.SnapshotSHA256[:]...)
	} else {
		b = append(b, 0)
	}
	b = append(b, chunk[:]...)
	b = binary.BigEndian.AppendUint32(b, uint32(d.Outcome))
	b = binary.BigEndian.AppendUint32(b, d.FinalSequence)
	if d.ExitCode != nil {
		b = binary.BigEndian.AppendUint32(append(b, 1), uint32(*d.ExitCode))
	} else {
		b = append(b, 0)
	}
	if d.Signal != nil {
		b = binary.BigEndian.AppendUint32(append(b, 1), *d.Signal)
	} else {
		b = append(b, 0)
	}
	if d.Truncated {
		b = append(b, 1)
	} else {
		b = append(b, 0)
	}
	b = binary.BigEndian.AppendUint32(b, uint32(len(d.Detail)))
	return append(b, d.Detail...)
}

func validPrimitive(p *pb.Primitive) bool {
	return p != nil && p.Version > 0 && len(p.Action) > 0 && len(p.Action) <= 64 &&
		strings.IndexFunc(p.Action, func(r rune) bool { return r < 1 || r > 127 }) < 0 &&
		(p.RoutingClass == pb.RoutingClass_EXTERNAL_RUNNER || p.RoutingClass == pb.RoutingClass_ROUTING_CLASS_UNSPECIFIED)
}
