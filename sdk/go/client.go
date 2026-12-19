package relmoor

import (
	"context"
	"encoding/binary"
	"errors"
	"io"
	"time"

	pb "github.com/Ryan-Kilgore/relmoor/sdk/go/internal/wirepb"
	"github.com/quic-go/quic-go"
	"google.golang.org/protobuf/proto"
)

type SessionInfo = pb.Session
type OpenOptions = pb.OpenSession
type PromptOptions = pb.Prompt
type Admitted = pb.Admitted
type ListOptions = pb.ListSessions
type SessionList = pb.SessionList
type SessionSummary = pb.SessionSummary
type WatchOptions = pb.WatchSessions
type SummaryDelta = pb.SessionSummaryDelta
type Status = pb.ServerStatus
type Account = pb.Account
type ModelList = pb.ModelList
type Model = pb.ModelList_Model
type LoginResult = pb.LoginResult
type LoginCode = pb.LoginResult_Code
type LoginError = pb.LoginResult_Error
type Phase = pb.ExecutionStatus_Phase

const (
	Accepted        = pb.ExecutionStatus_ACCEPTED
	Inferencing     = pb.ExecutionStatus_INFERENCING
	AwaitingRunner  = pb.ExecutionStatus_AWAITING_RUNNER
	Dispatched      = pb.ExecutionStatus_DISPATCHED
	Reconciling     = pb.ExecutionStatus_RECONCILING
	Completed       = pb.ExecutionStatus_COMPLETED
	Failed          = pb.ExecutionStatus_FAILED
	Canceled        = pb.ExecutionStatus_CANCELED
	CancelRequested = pb.ExecutionStatus_CANCEL_REQUESTED
	Ambiguous       = pb.ExecutionStatus_AMBIGUOUS
)

func (c *Client) OpenSession(ctx context.Context, id RequestID, opts *OpenOptions) (*SessionInfo, error) {
	if opts == nil {
		opts = &OpenOptions{}
	}
	if opts.Attach {
		return nil, errors.New("use OpenAttached for an attachment")
	}
	out := new(SessionInfo)
	err := c.rpc(ctx, requestOpenSession, replySession, id, opts, out, true)
	if err == nil && (!validSession(out) || len(out.AttachmentId) != 0) {
		err = lost(id, ErrProtocol, true)
	}
	return out, err
}
func (c *Client) Prompt(ctx context.Context, id RequestID, opts *PromptOptions) (*Admitted, error) {
	if opts == nil {
		return nil, errors.New("missing prompt options")
	}
	out := new(Admitted)
	err := c.rpc(ctx, requestPrompt, replyAdmitted, id, opts, out, true)
	if err == nil && (len(out.SessionId) != 16 || string(out.SessionId) != string(opts.SessionId) || out.ExecutionId == 0 || out.ExecutionId > maxCoordinate) {
		err = lost(id, ErrProtocol, true)
	}
	return out, err
}
func (c *Client) Interrupt(ctx context.Context, id RequestID, session ID, execution uint64) error {
	return c.control(ctx, requestInterrupt, replyAcknowledged, id, &pb.Interrupt{SessionId: session[:], ExecutionId: execution}, &pb.Acknowledged{}, true)
}
func (c *Client) ServerStatus(ctx context.Context) (*Status, error) {
	out := new(Status)
	err := c.control(ctx, requestServerStatus, replyServerStatus, NewID(), &pb.ServerStatusRequest{}, out, false)
	return out, err
}
func (c *Client) Account(ctx context.Context) (*Account, error) {
	out := new(Account)
	err := c.rpc(ctx, requestAccountRequest, replyAccount, NewID(), &pb.AccountRequest{}, out, false)
	return out, err
}
func (c *Client) Models(ctx context.Context) (*ModelList, error) {
	out := new(ModelList)
	err := c.rpc(ctx, requestModelRequest, replyModelList, NewID(), &pb.ModelRequest{}, out, false)
	return out, err
}
func (c *Client) LoginStart(ctx context.Context, port uint16) (string, error) {
	out := new(pb.LoginChallenge)
	err := c.rpc(ctx, requestLoginStart, replyLoginChallenge, NewID(), &pb.LoginStart{LoopbackPort: uint32(port)}, out, true)
	return out.AuthorizationUrl, err
}
func (c *Client) LoginResult(ctx context.Context, in *LoginResult) (*Account, error) {
	if in == nil {
		return nil, errors.New("missing login result")
	}
	out := new(Account)
	err := c.rpc(ctx, requestLoginResult, replyAccount, NewID(), in, out, true)
	return out, err
}
func (c *Client) ListSessions(ctx context.Context, in *ListOptions) (*SessionList, error) {
	if in == nil {
		in = &ListOptions{}
	}
	out := new(SessionList)
	err := c.rpc(ctx, requestListSessions, replySessionList, NewID(), in, out, false)
	if err == nil {
		for _, s := range out.Sessions {
			if !validSummary(s) {
				err = ErrProtocol
				break
			}
		}
	}
	return out, err
}

func validSession(s *SessionInfo) bool {
	return s != nil && len(s.SessionId) == 16 && len(s.WorkspaceId) == 16 && (s.ParentSessionId == nil || len(s.ParentSessionId) == 16) &&
		s.AfterSequence <= s.LatestSequence && s.LatestSequence <= maxCoordinate && s.MinRetainedSequence <= maxCoordinate
}
func validSummary(s *SessionSummary) bool {
	return s != nil && len(s.SessionId) == 16 && len(s.WorkspaceId) == 16 && (s.ParentSessionId == nil || len(s.ParentSessionId) == 16) && s.LatestSequence <= maxCoordinate && s.MinRetainedSequence <= maxCoordinate
}
func lost(id ID, err error, mutation bool) error {
	if err == nil {
		return nil
	}
	var f *Failure
	if errors.As(err, &f) {
		return err
	}
	if mutation {
		return &UnknownReceipt{id, err}
	}
	return &RequestLost{id, err}
}
func (c *Client) control(ctx context.Context, op, reply byte, id ID, in, out proto.Message, mutation bool) error {
	if id == (ID{}) {
		return errors.New("zero request ID")
	}
	ctx, cancel := context.WithTimeout(ctx, c.cfg.Timeout)
	defer cancel()
	a, err := c.association(ctx, false)
	if err != nil {
		return err
	}
	return lost(id, a.controlRequest(ctx, op, reply, id, in, out), mutation)
}

func (c *Client) rpc(ctx context.Context, op, reply byte, id ID, in, out proto.Message, mutation bool) error {
	if id == (ID{}) {
		return errors.New("zero request ID")
	}
	ctx, cancel := context.WithTimeout(ctx, c.cfg.Timeout)
	defer cancel()
	a, err := c.association(ctx, false)
	if err != nil {
		return err
	}
	s, release, err := a.open(false)
	if err != nil {
		return err
	}
	defer release()
	defer func() {
		if err != nil {
			s.CancelWrite(1)
		}
	}()
	stop := streamDeadline(ctx, s)
	defer stop()
	b, err := a.start(s, laneRpc, op, id, in, true)
	if err != nil {
		return lost(id, err, mutation)
	}
	err = match(b, reply, id, out)
	var failure *Failure
	if err == nil || errors.As(err, &failure) {
		var tail [1]byte
		if n, e := s.Read(tail[:]); n != 0 || e != io.EOF {
			if e == nil || n != 0 {
				e = ErrProtocol
			}
			err = e
		}
	}
	return lost(id, err, mutation)
}

func (a *association) open(long bool) (*quic.Stream, func(), error) {
	budget := a.rpc
	if long {
		budget = a.long
	}
	select {
	case budget <- struct{}{}:
	default:
		return nil, nil, ErrUnavailable
	}
	s, err := a.conn.OpenStream()
	if err != nil {
		<-budget
		return nil, nil, ErrUnavailable
	}
	release := func() { s.CancelRead(1); <-budget }
	s.SetPriority(3, true)
	return s, release, nil
}
func (a *association) start(s *quic.Stream, lane, op byte, id ID, in proto.Message, fin bool) ([]byte, error) {
	if in == nil || !in.ProtoReflect().IsValid() {
		return nil, errors.New("missing request")
	}
	b, err := child(op, id, in)
	if err != nil {
		return nil, err
	}
	if len(b) > int(a.welcome.Limits.MaxFrameBytes) {
		return nil, ErrProtocol
	}
	if _, err = s.Write([]byte{lane}); err != nil {
		return nil, err
	}
	if err = send(s, b, int(a.welcome.Limits.MaxFrameBytes)); err != nil {
		return nil, err
	}
	if fin {
		if err = s.Close(); err != nil {
			return nil, err
		}
	}
	return frame(s, int(a.welcome.Limits.MaxFrameBytes))
}

type probeWait struct {
	datagram bool
	ready    chan struct{}
}
type PingResult struct {
	Datagram  bool
	RoundTrip time.Duration
}

func (c *Client) Ping(ctx context.Context, reliable bool) (PingResult, error) {
	ctx, cancel := context.WithTimeout(ctx, c.cfg.Timeout)
	defer cancel()
	a, err := c.association(ctx, false)
	if err != nil {
		return PingResult{}, err
	}
	wait := probeWait{!reliable && a.welcome.Capabilities&1 != 0, make(chan struct{}, 1)}
	a.mu.Lock()
	if len(a.probes) >= 8 || a.nextProbe == ^uint64(0) {
		a.mu.Unlock()
		return PingResult{}, ErrUnavailable
	}
	a.nextProbe++
	nonce := a.nextProbe
	a.probes[nonce] = wait
	a.mu.Unlock()
	defer func() { a.mu.Lock(); delete(a.probes, nonce); a.mu.Unlock() }()
	start := time.Now()
	if wait.datagram {
		err = a.conn.SendDatagram(binary.BigEndian.AppendUint64([]byte{datagramPing, 0, 0, 0, 0, 0, 0, 0}, nonce))
	} else {
		err = a.controlSend(ctx, binary.BigEndian.AppendUint64([]byte{requestPing}, nonce))
	}
	result := PingResult{Datagram: wait.datagram}
	if err != nil {
		return result, err
	}
	select {
	case <-wait.ready:
		result.RoundTrip = time.Since(start)
		return result, nil
	case <-a.conn.Context().Done():
		return result, ErrUnavailable
	case <-ctx.Done():
		return result, ctx.Err()
	}
}
func (a *association) pong(nonce uint64, dg bool) {
	a.mu.Lock()
	defer a.mu.Unlock()
	if w, ok := a.probes[nonce]; ok && w.datagram == dg {
		select {
		case w.ready <- struct{}{}:
		default:
		}
	}
}
