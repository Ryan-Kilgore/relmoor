package relmoor

import (
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"encoding/pem"
	"errors"
	"io"
	"math/big"
	"net"
	"os"
	"testing"
	"time"

	pb "github.com/Ryan-Kilgore/relmoor/sdk/go/internal/wirepb"
	"github.com/quic-go/quic-go"
	"google.golang.org/protobuf/proto"
)

type testPeer struct {
	listener         *quic.Listener
	owner, workspace ID
	pairing          ed25519.PublicKey
}

func mockQUIC(t *testing.T) (*testPeer, ConnectionConfig) {
	t.Helper()
	if os.Getenv("RELMOOR_GO_TEST_QUIC") != "1" {
		t.Skip("set RELMOOR_GO_TEST_QUIC=1 for loopback QUIC")
	}
	certKey, certPrivate, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	trust := &x509.Certificate{SerialNumber: big.NewInt(1), NotBefore: time.Now().Add(-time.Minute), NotAfter: time.Now().Add(time.Hour),
		IsCA: true, BasicConstraintsValid: true, KeyUsage: x509.KeyUsageCertSign | x509.KeyUsageDigitalSignature,
		IPAddresses: []net.IP{net.ParseIP("127.0.0.1")}}
	der, err := x509.CreateCertificate(rand.Reader, trust, trust, certKey, certPrivate)
	if err != nil {
		t.Fatal(err)
	}
	listener, err := quic.ListenAddr("127.0.0.1:0", &tls.Config{Certificates: []tls.Certificate{{Certificate: [][]byte{der}, PrivateKey: certPrivate}},
		NextProtos: []string{"harness"}, MinVersion: tls.VersionTLS13}, &quic.Config{EnableDatagrams: true, MaxIncomingStreams: 48})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = listener.Close() })
	pub, key, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	return &testPeer{listener, NewID(), NewID(), pub}, ConnectionConfig{
		Address: listener.Addr().String(), CAPEM: pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der}),
		Binding: NewID(), BindingVersion: 1, PairingKey: key, Timeout: 3 * time.Second,
	}
}

func (p *testPeer) handshake(ctx context.Context, reject quic.ApplicationErrorCode) (*quic.Conn, error) {
	c, _, err := p.handshakeControl(ctx, reject)
	return c, err
}

func (p *testPeer) handshakeControl(ctx context.Context, reject quic.ApplicationErrorCode) (*quic.Conn, *quic.Stream, error) {
	c, err := p.listener.Accept(ctx)
	if err != nil {
		return nil, nil, err
	}
	stream, err := c.AcceptStream(ctx)
	if err != nil {
		return nil, nil, err
	}
	var prefix [4]byte
	if _, err = io.ReadFull(stream, prefix[:]); err != nil {
		return nil, nil, err
	}
	b, err := frame(stream, maxControl)
	if err != nil {
		return nil, nil, err
	}
	if prefix != [4]byte{0, 0x48, 0x4c, 1} || len(b) < 17 || b[0] != 2 {
		return nil, nil, ErrProtocol
	}
	var hello pb.Hello
	if err = decode(b[17:], &hello); err != nil {
		return nil, nil, err
	}
	state := c.ConnectionState()
	exporter, err := state.TLS.ExportKeyingMaterial("EXPORTER-Core3-v2-Pairing", hello.BindingId, 32)
	if err != nil {
		return nil, nil, err
	}
	if !ed25519.Verify(p.pairing, pairingStatement(exporter, &hello), hello.PairingProof) {
		return nil, nil, ErrProtocol
	}
	if reject != 0 {
		return c, stream, c.CloseWithError(reject, "fixture close")
	}
	welcome := &pb.Welcome{BindingId: hello.BindingId, BindingVersion: hello.BindingVersion, Roles: hello.Roles, InstanceId: hello.InstanceId,
		OwnerId: p.owner[:], WorkspaceId: p.workspace[:], Capabilities: hello.Capabilities,
		Limits: &pb.ServerLimits{MaxFrameBytes: maxFrame, MaxAttachments: 8, MaxPreviewBytes: 4096, MaxActiveAssociations: 8}}
	reply, err := child(2, ID(b[1:17]), welcome)
	if err == nil {
		err = send(stream, reply, maxControl)
	}
	return c, stream, err
}

func TestQUICReconnectGrace(t *testing.T) {
	p, cfg := mockQUIC(t)
	ctx, cancel := context.WithTimeout(context.Background(), 6*time.Second)
	defer cancel()
	type connection struct {
		c   *quic.Conn
		err error
	}
	connected := make(chan connection, 1)
	go func() {
		first, err := p.handshake(ctx, 0)
		connected <- connection{first, err}
		if err != nil {
			return
		}
		if _, err = p.handshake(ctx, 2); err != nil {
			connected <- connection{nil, err}
			return
		}
		next, err := p.handshake(ctx, 0)
		connected <- connection{next, err}
	}()
	client, err := Dial(ctx, cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	first := <-connected
	if first.err != nil {
		t.Fatal(first.err)
	}
	client.mu.Lock()
	original := client.current
	client.mu.Unlock()
	_ = first.c.CloseWithError(1, "worker retirement")
	if err = client.WaitReady(ctx); err != nil {
		t.Fatal("recovery:", err)
	}
	next := <-connected
	if next.err != nil {
		t.Fatal(next.err)
	}
	// Wait for this exact association to be published before forcing its closure.
	for {
		client.mu.Lock()
		current := client.current
		client.mu.Unlock()
		if current != original && current.conn.Context().Err() == nil {
			break
		}
		select {
		case <-ctx.Done():
			t.Fatal(ctx.Err())
		case <-time.After(time.Millisecond):
		}
	}
	_ = next.c.CloseWithError(1, "repeated protocol error")
	select {
	case <-client.Done():
	case <-ctx.Done():
		t.Fatal("repeat entered another grace period")
	}
	var closed *quic.ApplicationError
	if err = client.WaitReady(ctx); !errors.Is(err, ErrClosed) || !errors.As(err, &closed) || closed.ErrorCode != 1 {
		t.Fatalf("terminal cause: %v", err)
	}
}

func TestQUICAbandonedControlReplies(t *testing.T) {
	p, cfg := mockQUIC(t)
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	type accepted struct {
		stream *quic.Stream
		err    error
	}
	peers := make(chan accepted, 2)
	go func() {
		for range 2 {
			_, s, err := p.handshakeControl(ctx, 0)
			peers <- accepted{s, err}
			if err != nil {
				return
			}
		}
	}()
	client, err := Dial(ctx, cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	control := func() *quic.Stream {
		t.Helper()
		select {
		case peer := <-peers:
			if peer.err != nil {
				t.Fatal(peer.err)
			}
			s := peer.stream
			_ = s.SetDeadline(time.Now().Add(3 * time.Second))
			return s
		case <-ctx.Done():
			t.Fatal(ctx.Err())
			return nil
		}
	}
	readStatus := func(s *quic.Stream) ID {
		t.Helper()
		b, err := frame(s, maxControl)
		if err != nil || len(b) < 17 || b[0] != 17 {
			t.Fatalf("ServerStatus request: %x, %v", b, err)
		}
		return ID(b[1:17])
	}
	replyStatus := func(s *quic.Stream, id ID) {
		t.Helper()
		reply, err := child(16, id, &pb.ServerStatus{})
		if err == nil {
			err = send(s, reply, maxControl)
		}
		if err != nil {
			t.Fatal(err)
		}
	}
	status := func(ctx context.Context) <-chan error {
		result := make(chan error, 1)
		go func() {
			_, err := client.ServerStatus(ctx)
			result <- err
		}()
		return result
	}
	abandon := func(s *quic.Stream) ID {
		t.Helper()
		request, cancel := context.WithCancel(ctx)
		defer cancel()
		result := status(request)
		id := readStatus(s)
		cancel()
		if err := <-result; !errors.Is(err, context.Canceled) {
			t.Fatalf("abandoned ServerStatus: %v", err)
		}
		return id
	}
	first := control()
	replyStatus(first, abandon(first))
	result := status(ctx)
	replyStatus(first, readStatus(first))
	if err := <-result; err != nil {
		t.Fatalf("ServerStatus after a late reply: %v", err)
	}

	for range 64 {
		abandon(first)
	}
	second := control()
	if err := client.WaitReady(ctx); err != nil {
		t.Fatal(err)
	}
	result = status(ctx)
	replyStatus(second, readStatus(second))
	if err := <-result; err != nil {
		t.Fatalf("ServerStatus after reconnect: %v", err)
	}
}

func mockSession(t *testing.T) (context.Context, *Subscription, *quic.Conn, *quic.Stream) {
	t.Helper()
	p, cfg := mockQUIC(t)
	ctx, cancel := context.WithTimeout(t.Context(), 8*time.Second)
	t.Cleanup(cancel)
	ready := make(chan *quic.Conn, 1)
	opened := make(chan *quic.Stream, 1)
	peerErr := make(chan error, 1)
	sessionID, attachment := NewID(), NewID()
	go func() {
		conn, err := p.handshake(ctx, 0)
		if err != nil {
			peerErr <- err
			return
		}
		ready <- conn
		stream, err := conn.AcceptStream(ctx)
		if err != nil {
			peerErr <- err
			return
		}
		var prefix [1]byte
		if _, err = io.ReadFull(stream, prefix[:]); err != nil {
			peerErr <- err
			return
		}
		b, err := frame(stream, maxFrame)
		if err != nil {
			peerErr <- err
			return
		}
		if len(b) < 17 || prefix[0] != 1 || b[0] != 3 {
			peerErr <- ErrProtocol
			return
		}
		reply, err := child(3, ID(b[1:17]), &pb.Session{
			SessionId: sessionID[:], AttachmentId: attachment[:], WorkspaceId: p.workspace[:],
		})
		if err == nil {
			err = send(stream, reply, maxFrame)
		}
		if err != nil {
			peerErr <- err
			return
		}
		opened <- stream
	}()
	client, err := Dial(ctx, cfg)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = client.Close() })
	_, sub, err := client.OpenAttached(ctx, NewID(), nil)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sub.Close)
	conn := <-ready
	var stream *quic.Stream
	select {
	case stream = <-opened:
	case err = <-peerErr:
		t.Fatal(err)
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	return ctx, sub, conn, stream
}

func TestQUICSessionRequestCancellation(t *testing.T) {
	ctx, sub, _, stream := mockSession(t)
	ack, cancel := context.WithCancel(ctx)
	defer cancel()
	result := make(chan error, 1)
	r := sub.route
	go func() {
		result <- r.request(ack, 7, 13, &pb.CursorAck{
			SessionId: sub.session[:], AttachmentId: r.attachment[:], Sequence: 1,
		}, &pb.Acknowledged{})
	}()
	_ = stream.SetReadDeadline(time.Now().Add(time.Second))
	b, err := frame(stream, maxFrame)
	if err != nil || len(b) < 17 || b[0] != 7 {
		t.Fatalf("CursorAck request: %x, %v", b, err)
	}
	cancel()
	if err := <-result; !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled CursorAck: %v", err)
	}
	detach, stop := context.WithTimeout(ctx, 100*time.Millisecond)
	defer stop()
	if err := sub.Detach(detach); !errors.Is(err, ErrUnavailable) {
		t.Fatalf("Detach on canceled route: %v", err)
	}
}

func TestQUICSubscriptionTerminalCause(t *testing.T) {
	ctx, sub, conn, _ := mockSession(t)
	if err := conn.CloseWithError(3, "fixture supersession"); err != nil {
		t.Fatal(err)
	}
	select {
	case <-sub.client.Done():
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	_, next := sub.Next(ctx)
	_, preview := sub.NextPreview(ctx)
	for _, err := range []error{next, preview, sub.Commit(Delivery{})} {
		var cause *quic.ApplicationError
		if !errors.Is(err, ErrClosed) || !errors.As(err, &cause) || cause.ErrorCode != 3 {
			t.Fatalf("subscription terminal cause: %v", err)
		}
	}
}

func sendSessionEvent(t *testing.T, stream *quic.Stream, seq uint64) {
	t.Helper()
	raw, err := proto.Marshal(&pb.DurableEvent{Sequence: seq, ExecutionId: 1,
		Detail: &pb.DurableEvent_UserText{UserText: &pb.UserText{Text: "durable"}},
	})
	if err != nil {
		t.Fatal(err)
	}
	if err = send(stream, append([]byte{streamUpdate}, raw...), maxFrame); err != nil {
		t.Fatal(err)
	}
}

func sendSessionPreview(t *testing.T, conn *quic.Conn, id quic.StreamID, seq, frontier uint64) {
	t.Helper()
	data := binary.BigEndian.AppendUint64([]byte{datagramPreview, 0, 0, 0}, uint64(id))
	data = binary.BigEndian.AppendUint64(data, 1)
	data = binary.BigEndian.AppendUint32(data, 1)
	data = binary.BigEndian.AppendUint64(data, seq)
	data = binary.BigEndian.AppendUint64(data, frontier)
	if err := conn.SendDatagram(append(data, 0, 0, 0, 0, 'x')); err != nil {
		t.Fatal(err)
	}
}

func TestQUICPreviewFrontierAndLoss(t *testing.T) {
	ctx, sub, conn, stream := mockSession(t)
	emit := func(seq uint64) {
		t.Helper()
		sendSessionEvent(t, stream, seq)
		event, err := sub.Next(ctx)
		if err != nil || event.Event.Sequence != seq {
			t.Fatalf("durable %d: %v", seq, err)
		}
	}
	check := func(seq uint64, gap bool) {
		t.Helper()
		got, err := sub.NextPreview(ctx)
		if err != nil || got.Sequence != seq || got.Gap != gap {
			t.Fatalf("preview %+v: %v", got, err)
		}
	}
	emit(1)
	sendSessionPreview(t, conn, stream.StreamID(), 1, 1)
	check(1, false)
	sendSessionPreview(t, conn, stream.StreamID(), 3, 1)
	check(3, true)
	emit(2)
	sendSessionPreview(t, conn, stream.StreamID(), 4, 1)   // stale frontier
	sendSessionPreview(t, conn, stream.StreamID()+4, 5, 2) // stale or unrelated route
	sendSessionPreview(t, conn, stream.StreamID(), 2, 2)   // reordered older sequence
	sendSessionPreview(t, conn, stream.StreamID(), 6, 2)
	check(6, true)
	emit(3)
	sendSessionEvent(t, stream, 5)
	nextCtx, stop := context.WithTimeout(ctx, time.Second)
	defer stop()
	for range 2 {
		if _, err := sub.Next(nextCtx); !errors.Is(err, ErrProtocol) {
			t.Fatalf("Next after forward gap: %v", err)
		}
	}
}

func readSessionRequest(t *testing.T, stream *quic.Stream, op byte, in proto.Message) ID {
	t.Helper()
	b, err := frame(stream, maxFrame)
	if err != nil || len(b) < 17 || b[0] != op {
		t.Fatalf("Session request %d: %x, %v", op, b, err)
	}
	if err := decode(b[17:], in); err != nil {
		t.Fatal(err)
	}
	return ID(b[1:17])
}

func sendSessionReply(t *testing.T, stream *quic.Stream, op byte, id ID, out proto.Message) {
	t.Helper()
	b, err := child(op, id, out)
	if err == nil {
		err = send(stream, b, maxFrame)
	}
	if err != nil {
		t.Fatal(err)
	}
}

func acceptSessionAttach(t *testing.T, ctx context.Context, conn *quic.Conn, session ID, after uint64) (*quic.Stream, ID) {
	t.Helper()
	stream, err := conn.AcceptStream(ctx)
	if err != nil {
		t.Fatal(err)
	}
	_ = stream.SetDeadline(time.Now().Add(2 * time.Second))
	var prefix [1]byte
	if _, err := io.ReadFull(stream, prefix[:]); err != nil || prefix[0] != laneSession {
		t.Fatalf("Attach lane: %x, %v", prefix, err)
	}
	var attach pb.AttachSession
	id := readSessionRequest(t, stream, requestAttachSession, &attach)
	if len(attach.SessionId) != len(session) || ID(attach.SessionId) != session || attach.AfterSequence != after {
		t.Fatalf("Attach: %v, want session %s after %d", &attach, session, after)
	}
	return stream, id
}

func resetSessionRoute(t *testing.T, ctx context.Context, r *eventRoute, stream *quic.Stream) {
	t.Helper()
	stream.CancelWrite(1)
	select {
	case <-r.retired:
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
}

type sessionDeliveryResult struct {
	d   Delivery
	err error
}

func nextSessionDelivery(ctx context.Context, sub *Subscription) <-chan sessionDeliveryResult {
	result := make(chan sessionDeliveryResult, 1)
	go func() {
		d, err := sub.Next(ctx)
		result <- sessionDeliveryResult{d, err}
	}()
	return result
}

func TestQUICPreviewRouteRetirement(t *testing.T) {
	for _, mode := range []string{"reset", "discard"} {
		t.Run(mode, func(t *testing.T) {
			ctx, sub, conn, stream := mockSession(t)
			old := sub.route
			sendSessionPreview(t, conn, stream.StreamID(), 1, 0)
			select {
			case <-sub.previewWake: // The old Preview is pending before retirement.
			case <-ctx.Done():
				t.Fatal(ctx.Err())
			}

			var finishDetach func()
			if mode == "reset" {
				resetSessionRoute(t, ctx, old, stream)
			} else {
				detached := make(chan error, 1)
				go func() { detached <- sub.Detach(ctx) }()
				_ = stream.SetDeadline(time.Now().Add(2 * time.Second))
				var request pb.DetachSession
				id := readSessionRequest(t, stream, requestDetachSession, &request)
				finishDetach = func() {
					sendSessionReply(t, stream, replyDetached, id, &pb.Detached{
						SessionId: request.SessionId, AttachmentId: request.AttachmentId,
					})
					if err := <-detached; err != nil {
						t.Fatal(err)
					}
				}
			}

			wait, cancel := context.WithTimeout(ctx, 30*time.Millisecond)
			defer cancel()
			if p, err := sub.NextPreview(wait); !errors.Is(err, context.DeadlineExceeded) {
				t.Fatalf("Preview on retired route: %+v, %v", p, err)
			}
			if old.a.conn.Context().Err() != nil || conn.Context().Err() != nil {
				t.Fatal("route retirement closed the association")
			}
			if finishDetach != nil {
				finishDetach()
				return
			}

			next := nextSessionDelivery(ctx, sub)
			replacement, id := acceptSessionAttach(t, ctx, conn, sub.session, 0)
			attachment := NewID()
			sendSessionReply(t, replacement, replySession, id, &pb.Session{
				SessionId: sub.session[:], AttachmentId: attachment[:], WorkspaceId: old.a.welcome.WorkspaceId,
				LatestSequence: 1,
			})
			sendSessionEvent(t, replacement, 1)
			if got := <-next; got.err != nil || got.d.Event.Sequence != 1 {
				t.Fatalf("replacement replay: %+v", got)
			}
			sendSessionPreview(t, conn, replacement.StreamID(), 1, 1)
			if p, err := sub.NextPreview(ctx); err != nil || p.Sequence != 1 || p.AsOf != 1 || p.Gap {
				t.Fatalf("Preview on replacement route: %+v, %v", p, err)
			}
		})
	}
}

func TestQUICResumeFencesOldCommits(t *testing.T) {
	ctx, sub, conn, stream := mockSession(t)
	old := sub.route
	read := func(seq uint64) Delivery {
		t.Helper()
		sendSessionEvent(t, stream, seq)
		d, err := sub.Next(ctx)
		if err != nil || d.Event.Sequence != seq {
			t.Fatalf("old route event %d: %+v, %v", seq, d, err)
		}
		return d
	}
	first, held := read(1), read(2)
	resetSessionRoute(t, ctx, old, stream)
	if err := sub.Commit(first); err != nil {
		t.Fatalf("Commit before the resume barrier: %v", err)
	}

	rejectOldCommit := func(when string) {
		t.Helper()
		if err := sub.Commit(held); err == nil || err.Error() != "delivery is outside the current attachment" {
			t.Errorf("old Commit %s: %v", when, err)
		}
		if got := sub.Cursor(); got != 1 {
			t.Errorf("cursor %s: got %d, want 1", when, got)
		}
	}

	next := nextSessionDelivery(ctx, sub)
	failed, id := acceptSessionAttach(t, ctx, conn, sub.session, 1)
	rejectOldCommit("while the first Attach reply is held")
	sendSessionReply(t, failed, replyFailure, id, &pb.Failure{Kind: Unavailable, Retryable: true})
	var failure *Failure
	if got := <-next; !errors.As(got.err, &failure) || failure.Kind != Unavailable {
		t.Fatalf("failed Attach: %v", got.err)
	}
	rejectOldCommit("after the failed Attach")

	next = nextSessionDelivery(ctx, sub)
	replacement, id := acceptSessionAttach(t, ctx, conn, sub.session, 1)
	rejectOldCommit("while the replacement Attach reply is held")
	attachment := NewID()
	sendSessionReply(t, replacement, replySession, id, &pb.Session{
		SessionId: sub.session[:], AttachmentId: attachment[:], WorkspaceId: old.a.welcome.WorkspaceId,
		AfterSequence: 1, LatestSequence: 2,
	})
	sendSessionEvent(t, replacement, 2)
	got := <-next
	if got.err != nil || got.d.Event.Sequence != 2 {
		t.Fatalf("replay from the captured cursor: %+v", got)
	}
	if err := sub.Commit(got.d); err != nil {
		t.Fatalf("Commit replay: %v", err)
	}
	var ack pb.CursorAck
	id = readSessionRequest(t, replacement, requestCursorAck, &ack)
	if len(ack.SessionId) != len(sub.session) || ID(ack.SessionId) != sub.session ||
		len(ack.AttachmentId) != len(attachment) || ID(ack.AttachmentId) != attachment || ack.Sequence != 2 {
		t.Fatalf("replacement CursorAck: %v", &ack)
	}
	sendSessionReply(t, replacement, replyAcknowledged, id, &pb.Acknowledged{})
}

func TestQUICAuthenticationRemainsTerminal(t *testing.T) {
	for _, tc := range []struct {
		name   string
		code   quic.ApplicationErrorCode
		active bool
	}{{"initial rejection", 2, false}, {"live revocation", 2, true}, {"supersession", 3, true}} {
		t.Run(tc.name, func(t *testing.T) {
			p, cfg := mockQUIC(t)
			ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
			defer cancel()
			accepted := make(chan *quic.Conn, 1)
			failed := make(chan error, 1)
			go func() {
				reject := tc.code
				if tc.active {
					reject = 0
				}
				c, err := p.handshake(ctx, reject)
				if err != nil {
					failed <- err
					return
				}
				accepted <- c
			}()
			client, err := Dial(ctx, cfg)
			if !tc.active {
				if client != nil || !remoteClose(err, tc.code) {
					t.Fatalf("initial rejection: %v", err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			defer client.Close()
			select {
			case peer := <-accepted:
				_ = peer.CloseWithError(tc.code, "auth fixture")
			case err := <-failed:
				t.Fatal(err)
			case <-ctx.Done():
				t.Fatal(ctx.Err())
			}
			select {
			case <-client.Done():
			case <-ctx.Done():
				t.Fatal("terminal close entered recovery")
			}
			if !remoteClose(client.Err(), tc.code) {
				t.Fatal(client.Err())
			}
		})
	}
}
