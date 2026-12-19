package relmoor

import (
	"context"
	"errors"
	"sync"

	pb "github.com/Ryan-Kilgore/relmoor/sdk/go/internal/wirepb"
	"github.com/quic-go/quic-go"
	"google.golang.org/protobuf/proto"
)

type WatchUpdate struct {
	Delta     *SummaryDelta
	Restarted bool
}
type Watch struct {
	client  *Client
	options *WatchOptions
	life    context.Context
	cancel  context.CancelFunc
	next    sync.Mutex
	route   *watchRoute
}
type watchRoute struct {
	updates chan WatchUpdate
	done    chan struct{}
	err     error
}

func (c *Client) WatchSessions(ctx context.Context, opts *WatchOptions) (*Watch, error) {
	if opts == nil {
		opts = &WatchOptions{}
	}
	a, err := c.association(ctx, false)
	if err != nil {
		return nil, err
	}
	life, cancel := context.WithCancel(c.ctx)
	w := &Watch{client: c, options: proto.CloneOf(opts), life: life, cancel: cancel}
	w.route, err = w.start(ctx, a)
	if err != nil {
		cancel()
		return nil, err
	}
	return w, nil
}
func (w *Watch) start(ctx context.Context, a *association) (*watchRoute, error) {
	ctx, cancel := context.WithTimeout(ctx, w.client.cfg.Timeout)
	defer cancel()
	s, release, err := a.open(true)
	if err != nil {
		return nil, err
	}
	stop := streamDeadline(ctx, s)
	id := NewID()
	b, err := a.start(s, laneRpc, requestWatchSessions, id, w.options, true)
	stop()
	if err == nil {
		var started pb.WatchStarted
		err = match(b, replyWatchStarted, id, &started)
		if err == nil && len(started.WatchId) != 16 {
			err = ErrProtocol
		}
	}
	if err != nil {
		s.CancelWrite(1)
		release()
		return nil, err
	}
	r := &watchRoute{updates: make(chan WatchUpdate, 1), done: make(chan struct{})}
	go w.read(r, a, s, release)
	return r, nil
}
func (w *Watch) read(r *watchRoute, a *association, s *quic.Stream, release func()) {
	defer close(r.done)
	defer release()
	stop := context.AfterFunc(w.life, func() { s.CancelRead(1) })
	defer stop()
	for {
		b, err := frame(s, int(a.welcome.Limits.MaxFrameBytes))
		if err != nil {
			r.err = err
			return
		}
		delta := new(SummaryDelta)
		if b[0] != streamUpdate || decode(b[1:], delta) != nil || !validSummary(delta.Summary) {
			r.err = ErrProtocol
			return
		}
		select {
		case r.updates <- WatchUpdate{Delta: delta}:
		case <-w.life.Done():
			return
		case <-a.conn.Context().Done():
			return
		}
	}
}
func (w *Watch) Next(ctx context.Context) (WatchUpdate, error) {
	w.next.Lock()
	defer w.next.Unlock()
	if w.life.Err() != nil {
		return WatchUpdate{}, w.client.closedError()
	}
	select {
	case <-ctx.Done():
		return WatchUpdate{}, ctx.Err()
	case <-w.life.Done():
		return WatchUpdate{}, w.client.closedError()
	case u := <-w.route.updates:
		return u, nil
	case <-w.route.done:
		if errors.Is(w.route.err, ErrProtocol) {
			return WatchUpdate{}, w.route.err
		}
		ctx, cancel := context.WithCancel(ctx)
		defer cancel()
		stop := context.AfterFunc(w.life, cancel)
		defer stop()
		a, err := w.client.association(ctx, true)
		if err != nil {
			return WatchUpdate{}, err
		}
		r, err := w.start(ctx, a)
		if err != nil {
			return WatchUpdate{}, err
		}
		w.route = r
		return WatchUpdate{Restarted: true}, nil
	}
}
func (w *Watch) Close() { w.cancel() }
