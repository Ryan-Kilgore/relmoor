package relmoor

import (
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"testing"
	"time"
)

func TestQUICRunnerCanceledBeforeWelcome(t *testing.T) {
	peer, cfg := mockQUIC(t)
	ctx, stop := context.WithTimeout(context.Background(), 5*time.Second)
	defer stop()
	runnerCtx, cancel := context.WithCancel(ctx)
	defer cancel()

	journal, err := InitJournal(filepath.Join(t.TempDir(), "journal"))
	if err != nil {
		t.Fatal(err)
	}
	defer journal.Close()
	_, observer, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	options := RunnerConfig{
		Identity: RunnerIdentity{Owner: peer.owner, Workspace: peer.workspace, Runner: NewID(), Observer: NewID(),
			Incarnation: 1, ObserverKeyVersion: 1},
		ObserverKey: observer,
		Journal:     journal,
		Approve:     func(context.Context, Invocation) bool { return false },
	}

	finished := make(chan error, 1)
	go func() { finished <- RunRunner(runnerCtx, cfg, options) }()
	conn, err := peer.listener.Accept(ctx)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.CloseWithError(0, "fixture complete")
	control, err := conn.AcceptStream(ctx)
	if err != nil {
		t.Fatal(err)
	}
	deadline, _ := ctx.Deadline()
	if err := control.SetReadDeadline(deadline); err != nil {
		t.Fatal(err)
	}
	var preface [4]byte
	if _, err := io.ReadFull(control, preface[:]); err != nil {
		t.Fatal(err)
	}
	if _, err := frame(control, maxControl); err != nil {
		t.Fatal(err)
	}
	cancel()
	select {
	case err := <-finished:
		if !errors.Is(err, context.Canceled) {
			t.Fatalf("runner canceled before Welcome: got %v", err)
		}
	case <-ctx.Done():
		t.Fatal("runner did not return after cancellation")
	}
}

func TestQUICAmbiguousToolCancelsOutput(t *testing.T) {
	ctx, sub, _, _ := mockSession(t)
	conn := sub.route.a.conn
	stream, err := conn.OpenStreamSync(ctx)
	if err != nil {
		t.Fatal(err)
	}
	defer stream.CancelRead(1)
	defer stream.CancelWrite(1)

	journal, err := InitJournal(filepath.Join(t.TempDir(), "journal"))
	if err != nil {
		t.Fatal(err)
	}
	defer journal.Close()
	attempt := Attempt{Session: sub.session, Execution: 1, Operation: 1, Attempt: 1, Generation: 1, Nonce: NewID()}
	r := &runnerState{journal: journal}
	toolCtx, cancel := context.WithCancel(ctx)
	defer cancel()
	completion, err := r.execute(toolCtx, conn.Context(), cancel, stream, Handler{
		Execute: func(_ context.Context, _ Invocation, out, _ io.Writer) Result {
			_, _ = io.WriteString(out, "partial output")
			return Result{Outcome: ToolAmbiguous}
		},
	}, Invocation{Attempt: attempt}, 1024, maxFrame)
	if len(completion) != 0 || err == nil {
		t.Fatalf("ambiguous tool produced a completion: %v", err)
	}
	if stream.Context().Err() == nil {
		t.Fatal("tool returned with the output stream still writable")
	}
	if stage, err := journal.Stage(attempt); stage != IntentSaved || err != nil {
		t.Fatalf("ambiguous tool journal stage: %v, %v", stage, err)
	}
}

func TestRunnerFaultPeer(t *testing.T) {
	dir := os.Getenv("RELMOOR_GO_FAULT_DIR")
	mode := os.Getenv("RELMOOR_GO_FAULT_MODE")
	role := os.Getenv("RELMOOR_GO_FAULT_ROLE")
	if dir == "" {
		t.Skip("runner fault subprocess")
	}
	cfg := integrationConfig(t)
	ctx, cancel := context.WithTimeout(context.Background(), 35*time.Second)
	defer cancel()
	mark := func(name string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), nil, 0600); err != nil {
			t.Fatal(err)
		}
	}
	if role == "client" {
		c, err := Dial(ctx, cfg)
		if err != nil {
			t.Fatal(err)
		}
		defer c.Close()
		session, sub, err := c.OpenAttached(ctx, NewID(), nil)
		if err != nil || sub == nil {
			t.Fatal(err)
		}
		defer sub.Close()
		admitted, err := c.Prompt(ctx, NewID(), &PromptOptions{SessionId: session.SessionId, Text: "m4_parallel 1"})
		if err != nil {
			t.Fatal(err)
		}
		if mode == "cancel" {
			waitFault(ctx, t, filepath.Join(dir, "entered"))
			if err = c.Interrupt(ctx, NewID(), ID(session.SessionId), admitted.ExecutionId); err != nil {
				t.Fatal(err)
			}
		}
		for {
			d, err := sub.Next(ctx)
			if err != nil {
				t.Fatal(err)
			}
			if err = sub.Commit(d); err != nil {
				t.Fatal(err)
			}
			if status := d.Event.GetStatus(); status != nil {
				if status.Phase == Failed || status.Phase == Ambiguous {
					t.Fatalf("unexpected terminal phase %s", status.Phase)
				}
				if mode == "cancel" && status.Phase == Canceled || mode != "cancel" && status.Phase == Completed {
					return
				}
			}
		}
	}

	keyData, err := os.ReadFile(os.Getenv("RELMOOR_GO_TEST_OBSERVER"))
	if err != nil {
		t.Fatal(err)
	}
	key, err := ParsePrivateKey(keyData)
	if err != nil {
		t.Fatal(err)
	}
	journalPath := filepath.Join(dir, "journal")
	var journal *Journal
	if role == "reopen" || role == "inspect" {
		journal, err = OpenJournal(journalPath)
	} else {
		journal, err = InitJournal(journalPath)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer journal.Close()
	if role == "inspect" {
		pending, next, err := journal.Pending("", 16)
		if err != nil || next != "" {
			t.Fatal("journal inventory:", err)
		}
		if mode == "deny" || mode == "cancel" {
			if len(pending) != 0 {
				t.Fatalf("settled attempt remains pending: %+v", pending)
			}
			return
		}
		expected := IntentSaved
		if mode == "after-commit" {
			expected = CompletionSaved
		}
		if len(pending) != 1 || pending[0].Stage != expected {
			t.Fatalf("pending state: %+v", pending)
		}
		return
	}
	parse := func(s string) ID {
		id, err := ParseID(s)
		if err != nil {
			t.Fatal(err)
		}
		return id
	}
	identity := RunnerIdentity{
		Owner: parse("01010101010101010101010101010101"), Workspace: parse("02020202020202020202020202020202"),
		Runner: parse("52000000000000000000000000000000"), Observer: parse("4f000000000000000000000000000000"),
		Incarnation: 1, ObserverKeyVersion: 1,
	}
	effectPath := filepath.Join(dir, "effects")
	handler := func(ctx context.Context, _ Invocation, out, stderr io.Writer) Result {
		if err := os.WriteFile(filepath.Join(dir, "entered"), nil, 0600); err != nil {
			return Result{Outcome: ToolAmbiguous}
		}
		if mode == "cancel" {
			<-ctx.Done()
			if err := os.WriteFile(filepath.Join(dir, "drained"), nil, 0600); err != nil {
				return Result{Outcome: ToolAmbiguous}
			}
			return Result{Outcome: ToolCanceled}
		}
		if mode == "before-effect" {
			<-ctx.Done()
			return Result{Outcome: ToolAmbiguous}
		}
		f, err := os.OpenFile(effectPath, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0600)
		if err != nil {
			return Result{Outcome: ToolAmbiguous}
		}
		_, err = f.WriteString("effect\n")
		if err == nil {
			err = f.Sync()
		}
		if closeErr := f.Close(); err != nil || closeErr != nil {
			return Result{Outcome: ToolAmbiguous}
		}
		if mode == "before-result" {
			<-ctx.Done()
			return Result{Outcome: ToolAmbiguous}
		}
		for {
			if _, err = os.Stat(filepath.Join(dir, "complete")); err == nil {
				break
			}
			select {
			case <-ctx.Done():
				return Result{Outcome: ToolAmbiguous}
			case <-time.After(10 * time.Millisecond):
			}
		}
		_, _ = io.WriteString(out, "effect")
		return Result{Outcome: Succeeded}
	}
	r, err := dial(ctx, cfg, 2, &RunnerConfig{Identity: identity, ObserverKey: key, Journal: journal,
		Approve:  func(context.Context, Invocation) bool { return mode != "deny" },
		Handlers: map[Primitive]Handler{{Action: "read_file", Version: 1}: {Validate: func(Invocation) error { return nil }, Execute: handler}},
		OnError: func(err error) {
			var tool *ToolError
			if errors.As(err, &tool) && role == "reopen" {
				_ = os.WriteFile(filepath.Join(dir, "reconcile"), []byte(fmt.Sprint(err)), 0600)
			}
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	defer func() {
		closeCtx, closeCancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer closeCancel()
		if err := r.Shutdown(closeCtx); err != nil {
			t.Error(err)
		}
	}()
	if role == "reopen" {
		mark("reopened")
	} else {
		mark("ready")
	}
	waitFault(ctx, t, filepath.Join(dir, "stop-"+role))
}

func waitFault(ctx context.Context, t *testing.T, path string) {
	t.Helper()
	for {
		if _, err := os.Stat(path); err == nil {
			return
		}
		select {
		case <-ctx.Done():
			t.Fatalf("waiting for %s: %v", filepath.Base(path), ctx.Err())
		case <-time.After(10 * time.Millisecond):
		}
	}
}

func TestPostgreSQLRestart(t *testing.T) {
	dir := os.Getenv("RELMOOR_GO_RESTART_DIR")
	if dir == "" {
		t.Skip("restart fixture subprocess")
	}
	cfg := integrationConfig(t)
	ctx, cancel := context.WithTimeout(context.Background(), 100*time.Second)
	defer cancel()
	c, err := Dial(ctx, cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	info, sub, err := c.OpenAttached(ctx, NewID(), nil)
	if err != nil || sub == nil {
		t.Fatal(err)
	}
	defer sub.Close()
	prompt := func() *Admitted {
		t.Helper()
		reply, err := c.Prompt(ctx, NewID(), &PromptOptions{SessionId: info.SessionId, Text: "m4_fast_ping"})
		if err != nil {
			t.Fatal(err)
		}
		return reply
	}
	mark := func(name string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), nil, 0600); err != nil {
			t.Fatal(err)
		}
	}
	prompt()
	for {
		event, err := sub.Next(ctx)
		if err != nil {
			t.Fatal(err)
		}
		if err := sub.Commit(event); err != nil {
			t.Fatal(err)
		}
		if status := event.Event.GetStatus(); status != nil && status.Phase == Completed {
			break
		}
	}
	cursor := sub.Cursor()
	mark("restart-ready")
	waitFault(ctx, t, filepath.Join(dir, "restarted"))
	for {
		if err := c.WaitReady(ctx); err != nil {
			t.Fatal(err)
		}
		probe, timeout := context.WithTimeout(ctx, time.Second)
		_, err := c.Ping(probe, true)
		timeout()
		if err == nil {
			break
		}
	}
	next := prompt()
	seen, err := sub.Next(ctx)
	if err != nil || seen.Event.Sequence != cursor+1 || seen.Event.ExecutionId != next.ExecutionId {
		t.Fatalf("cursor after worker restart: %+v %v", seen, err)
	}
	mark("resumed")
	waitFault(ctx, t, filepath.Join(dir, "revoked"))
	probeCtx, stopProbe := context.WithTimeout(ctx, time.Second)
	if _, err := c.Prompt(probeCtx, NewID(), &PromptOptions{SessionId: info.SessionId, Text: "revoked fixture prompt"}); err == nil {
		stopProbe()
		t.Fatal("revoked binding admitted a prompt")
	}
	stopProbe()
	for {
		probe, stop := context.WithTimeout(ctx, 500*time.Millisecond)
		_, _ = c.Ping(probe, true)
		stop()
		select {
		case <-c.Done():
			if !remoteClose(c.Err(), closeAuthFailed) {
				t.Fatalf("unexpected closing cause: %v", c.Err())
			}
			return
		case <-ctx.Done():
			t.Fatal("revocation did not close the client")
		case <-time.After(50 * time.Millisecond):
		}
	}
}
