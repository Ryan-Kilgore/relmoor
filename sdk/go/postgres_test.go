package relmoor_test

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/sha256"
	"crypto/x509"
	"encoding/pem"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/Ryan-Kilgore/relmoor/sdk/go"
	"github.com/Ryan-Kilgore/relmoor/sdk/go/workspace"
)

func read(t *testing.T, path string) []byte {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return b
}
func id(t *testing.T, s string) relmoor.ID {
	t.Helper()
	value, err := relmoor.ParseID(s)
	if err != nil {
		t.Fatal(err)
	}
	return value
}
func TestPostgreSQL(t *testing.T) {
	addr := os.Getenv("RELMOOR_GO_TEST_ADDR")
	if addr == "" {
		t.Skip("run application/tests/go_sdk_live.py for the PostgreSQL fixture")
	}
	ctx, cancel := context.WithTimeout(context.Background(), 25*time.Second)
	defer cancel()
	dir := os.Getenv("RELMOOR_GO_TEST_PRIVATE")
	seed := sha256.Sum256(append(read(t, filepath.Join(dir, "pairing.key")), 'P', 0, 0, 0, 0))
	cfg := relmoor.ConnectionConfig{
		Address: addr, CAPEM: read(t, filepath.Join(dir, "ca.crt")),
		Binding: id(t, "42000000000000000000000000000000"), BindingVersion: 1,
		PairingKey: ed25519.NewKeyFromSeed(seed[:]),
	}
	keyData := read(t, os.Getenv("RELMOOR_GO_TEST_OBSERVER"))
	if b, _ := pem.Decode(keyData); b != nil {
		keyData = b.Bytes
	}
	key, err := x509.ParsePKCS8PrivateKey(keyData)
	if err != nil {
		t.Fatal(err)
	}
	journal, err := relmoor.InitJournal(filepath.Join(t.TempDir(), "runner.db"))
	if err != nil {
		t.Fatal(err)
	}
	defer journal.Close()
	root := t.TempDir()
	payload := []byte{0, 'a', 0xff, '\n', 'b'}
	if err = os.WriteFile(filepath.Join(root, "file_1.txt"), payload, 0600); err != nil {
		t.Fatal(err)
	}
	work, err := workspace.Open(workspace.Config{Root: root})
	if err != nil {
		t.Fatal(err)
	}
	defer work.Close()
	fence := os.Getenv("RELMOOR_GO_TEST_FENCE")
	releaseEffect := make(chan struct{})
	handlers := work.Handlers()
	var heldAttempt relmoor.Attempt
	if fence != "" {
		primitive := relmoor.Primitive{Action: "read_file", Version: 1}
		original := handlers[primitive]
		handlers[primitive] = relmoor.Handler{Validate: original.Validate, Execute: func(ctx context.Context, i relmoor.Invocation, out, stderr io.Writer) relmoor.Result {
			result := original.Execute(ctx, i, out, stderr)
			select {
			case <-releaseEffect:
				return result
			case <-ctx.Done():
				return relmoor.Result{Outcome: relmoor.ToolAmbiguous}
			}
		}}
	}
	invocations := make(chan relmoor.Attempt, 2)
	runnerOptions := relmoor.RunnerConfig{
		Identity: relmoor.RunnerIdentity{Owner: id(t, "01010101010101010101010101010101"), Workspace: id(t, "02020202020202020202020202020202"),
			Runner: id(t, "52000000000000000000000000000000"), Observer: id(t, "4f000000000000000000000000000000"), Incarnation: 1, ObserverKeyVersion: 1},
		ObserverKey: key.(ed25519.PrivateKey), Journal: journal, Handlers: handlers,
		Approve: func(_ context.Context, i relmoor.Invocation) bool {
			invocations <- i.Attempt
			return i.Primitive.Action == "read_file"
		},
		OnError: func(err error) { t.Logf("runner: %v", err) },
	}
	runner, err := relmoor.DialCombined(ctx, cfg, runnerOptions)
	if err != nil {
		t.Fatal("runner dial:", err)
	}
	defer func() {
		cleanup, cancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer cancel()
		if err := runner.Shutdown(cleanup); err != nil {
			t.Error(err)
		}
	}()
	client, err := relmoor.Dial(ctx, cfg)
	if err != nil {
		t.Fatal("client dial:", err)
	}
	defer client.Close()
	for _, mode := range []bool{true, false} {
		p, err := client.Ping(ctx, mode)
		if err != nil || p.Datagram == mode {
			t.Fatalf("probe reliable=%v: %+v %v", mode, p, err)
		}
	}
	fallbackCfg := cfg
	fallbackCfg.DisableDatagrams = true
	fallback, err := relmoor.Dial(ctx, fallbackCfg)
	if err != nil {
		t.Fatal("fallback dial:", err)
	}
	defer fallback.Close()
	if probe, err := fallback.Ping(ctx, false); err != nil || probe.Datagram {
		t.Fatalf("fallback probe: %+v %v", probe, err)
	}
	status, err := client.ServerStatus(ctx)
	if err != nil || !status.DbReady {
		t.Fatalf("status: %v %v", status, err)
	}
	account, err := client.Account(ctx)
	if err != nil || !account.SignedIn {
		t.Fatalf("account: %v %v", account, err)
	}
	watch, err := client.WatchSessions(ctx, &relmoor.WatchOptions{})
	if err != nil {
		t.Fatal("watch:", err)
	}
	defer watch.Close()
	request := relmoor.NewID()
	info, sub, err := client.OpenAttached(ctx, request, &relmoor.OpenOptions{Labels: map[string]string{"sdk": "go"}})
	if err != nil || sub == nil {
		t.Fatalf("open attached: %v %v", info, err)
	}
	defer sub.Close()
	update, err := watch.Next(ctx)
	if err != nil || update.Delta == nil || !bytes.Equal(update.Delta.Summary.SessionId, info.SessionId) {
		t.Fatalf("watch update: %v %v", update, err)
	}
	prompt := &relmoor.PromptOptions{SessionId: info.SessionId, Text: "m4_parallel 1"}
	id := relmoor.NewID()
	admitted, err := promptWithLockCut(t, ctx, client, id, prompt)
	if err != nil {
		t.Fatal("prompt:", err)
	}
	retry, err := client.Prompt(ctx, id, prompt)
	if err != nil || retry.ExecutionId != admitted.ExecutionId {
		t.Fatalf("prompt retry: %v %v", retry, err)
	}
	previewCtx, stopPreview := context.WithCancel(ctx)
	defer stopPreview()
	previews := make(chan relmoor.Preview, 1)
	go func() {
		if p, err := sub.NextPreview(previewCtx); err == nil {
			previews <- p
		}
	}()
	var output, final bool
	for {
		d, err := sub.Next(ctx)
		if err != nil {
			t.Fatal("event:", err)
		}
		if err = sub.Commit(d); err != nil {
			t.Fatal("commit:", err)
		}
		if x := d.Event.GetToolOutput(); x != nil {
			output = bytes.Equal(x.Data, payload)

			if fence != "" && heldAttempt == (relmoor.Attempt{}) {
				select {
				case heldAttempt = <-invocations:
				case <-ctx.Done():
					t.Fatal(ctx.Err())
				}
				hold := filepath.Join(fence, "hold")
				if err := os.WriteFile(hold, nil, 0600); err != nil {
					t.Fatal(err)
				}
				defer os.Remove(hold)
				close(releaseEffect)
				waitMarker(t, ctx, filepath.Join(fence, "queued"))
				stage, err := journal.Stage(heldAttempt)
				if err != nil || stage != relmoor.CompletionSaved {
					t.Fatalf("held completion: stage=%d %v", stage, err)
				}
				replace, err := relmoor.DialCombined(ctx, cfg, runnerOptions)
				if err != nil {
					t.Fatal("replace held runner:", err)
				}
				select {
				case <-runner.Done():
				case <-ctx.Done():
					t.Fatal("old runner retained authority")
				}
				runner = replace
				if _, err = client.Ping(ctx, true); err != nil {
					t.Fatal("Control blocked by held completion:", err)
				}
				if err = os.Remove(hold); err != nil {
					t.Fatal(err)
				}
			}
		}
		if x := d.Event.GetAssistantMessage(); x != nil {
			final = x.DisplayText == "ok:1"
		}
		if x := d.Event.GetStatus(); x != nil {
			if x.Phase == relmoor.Failed || x.Phase == relmoor.Ambiguous {
				t.Fatalf("unexpected terminal status: %v", x)
			}
			if x.Phase == relmoor.Completed {
				break
			}
		}
	}
	select {
	case p := <-previews:
		if p.Text != "working" || p.Execution != admitted.ExecutionId {
			t.Fatalf("preview: %+v", p)
		}
	default:
		t.Fatal("no Preview delivered at the durable frontier")
	}
	if !output || !final {
		t.Fatalf("binary output=%v final=%v", output, final)
	}
	attempt := heldAttempt
	if attempt == (relmoor.Attempt{}) {
		select {
		case attempt = <-invocations:
		case <-ctx.Done():
			t.Fatal(ctx.Err())
		}
	}
	for {
		stage, err := journal.Stage(attempt)
		if err != nil {
			t.Fatal(err)
		}
		if stage == relmoor.SettlementConfirmed {
			break
		}
		select {
		case <-ctx.Done():
			t.Fatal("no exact Control settlement receipt")
		case <-time.After(10 * time.Millisecond):
		}
	}
	if len(invocations) != 0 {
		t.Fatal("prompt retry executed another tool")
	}
	listing, err := client.ListSessions(ctx, &relmoor.ListOptions{LabelFilter: map[string]string{"sdk": "go"}})
	if err != nil || len(listing.Sessions) != 1 || !bytes.Equal(listing.Sessions[0].SessionId, info.SessionId) {
		t.Fatalf("list: %v %v", listing, err)
	}
	cursor := sub.Cursor()
	if err = relmoor.DisconnectForTest(client); err != nil {
		t.Fatal(err)
	}
	for {
		update, err := watch.Next(ctx)
		if err != nil {
			t.Fatal("watch reconnect:", err)
		}
		if update.Restarted {
			break
		}
	}
	next, err := client.Prompt(ctx, relmoor.NewID(), &relmoor.PromptOptions{SessionId: info.SessionId, Text: "m4_fast_ping"})
	if err != nil {
		t.Fatal("prompt after reconnect:", err)
	}
	d, err := sub.Next(ctx)
	if err != nil || d.Event.Sequence != cursor+1 || d.Event.ExecutionId != next.ExecutionId {
		t.Fatalf("resume at committed cursor %d: %+v %v", cursor, d, err)
	}
	if err = sub.Commit(d); err != nil {
		t.Fatal(err)
	}
	watch.Close()
	if err = sub.Detach(ctx); err != nil {
		t.Fatal("detach:", err)
	}
	replay, err := client.Attach(ctx, relmoor.ID(info.SessionId), 0)
	if err != nil {
		t.Fatal("reattach:", err)
	}
	defer replay.Close()
	d, err = replay.Next(ctx)
	if err != nil || d.Event.Sequence != 1 {
		t.Fatalf("replay: %+v %v", d, err)
	}
	replacement, err := relmoor.DialCombined(ctx, cfg, runnerOptions)
	if err != nil {
		t.Fatal("runner replacement:", err)
	}
	defer replacement.Close()
	select {
	case <-runner.Done():
	case <-ctx.Done():
		t.Fatal("superseded runner stayed alive")
	}
	if _, err = client.Ping(ctx, true); err != nil {
		t.Fatal("runner replacement retired the CLIENT:", err)
	}
	replay.Close()
	if lock := os.Getenv("RELMOOR_GO_TEST_LOCK"); lock != "" {
		if err := os.WriteFile(filepath.Join(lock, "archive-ready"), nil, 0600); err != nil {
			t.Fatal(err)
		}
		waitMarker(t, ctx, filepath.Join(lock, "archived"))
		expired, err := client.Attach(ctx, relmoor.ID(info.SessionId), 0)
		var failure *relmoor.Failure
		if expired != nil || !errors.As(err, &failure) || failure.Kind != relmoor.CursorExpired ||
			failure.MinAvailableSequence == nil || *failure.MinAvailableSequence != 2 || failure.Archived == nil || !*failure.Archived {
			t.Fatalf("expired cursor: %v %v", expired, err)
		}
	}

	pressureClient, err := relmoor.Dial(ctx, cfg)
	if err != nil {
		t.Fatal("pressure client:", err)
	}
	defer pressureClient.Close()
	negotiated, err := pressureClient.Info()
	if err != nil {
		t.Fatal(err)
	}
	for i := 0; i < negotiated.MaxLongLivedStreams; i++ {
		w, err := pressureClient.WatchSessions(ctx, &relmoor.WatchOptions{})
		if err != nil {
			t.Fatalf("watch slot %d: %v", i, err)
		}
		defer w.Close()
	}
	if w, err := pressureClient.WatchSessions(ctx, &relmoor.WatchOptions{}); !errors.Is(err, relmoor.ErrUnavailable) {
		if w != nil {
			w.Close()
		}
		t.Fatalf("watch cap did not reject excess stream: %v", err)
	}
	if _, err = pressureClient.Ping(ctx, true); err != nil {
		t.Fatal("Control ping at the watch cap:", err)
	}
	if _, err = pressureClient.ListSessions(ctx, &relmoor.ListOptions{}); err != nil {
		t.Fatal("transient RPC at the watch cap:", err)
	}

	runnerCtx, stopStandalone := context.WithCancel(ctx)
	defer stopStandalone()
	standalone := make(chan error, 1)
	go func() { standalone <- relmoor.RunRunner(runnerCtx, cfg, runnerOptions) }()
	select {
	case <-replacement.Done():
	case err := <-standalone:
		t.Fatal("standalone runner:", err)
	case <-ctx.Done():
		t.Fatal("standalone runner did not authenticate")
	}
	if _, err = client.Ping(ctx, true); err != nil {
		t.Fatal("standalone runner retired the CLIENT:", err)
	}
	stopStandalone()
	if err = <-standalone; !errors.Is(err, context.Canceled) {
		t.Fatal("standalone runner shutdown:", err)
	}

}

func promptWithLockCut(t *testing.T, ctx context.Context, client *relmoor.Client, id relmoor.ID, prompt *relmoor.PromptOptions) (*relmoor.Admitted, error) {
	t.Helper()
	lock := os.Getenv("RELMOOR_GO_TEST_LOCK")
	if lock == "" {
		return client.Prompt(ctx, id, prompt)
	}
	session := fmt.Sprintf("%x-%x-%x-%x-%x", prompt.SessionId[:4], prompt.SessionId[4:6], prompt.SessionId[6:8], prompt.SessionId[8:10], prompt.SessionId[10:])
	touch := func(name, content string) {
		if err := os.WriteFile(filepath.Join(lock, name), []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}

	touch("session.tmp", session)
	if err := os.Rename(filepath.Join(lock, "session.tmp"), filepath.Join(lock, "session")); err != nil {
		t.Fatal(err)
	}
	waitMarker(t, ctx, filepath.Join(lock, "locked"))
	type response struct {
		admitted *relmoor.Admitted
		err      error
	}
	result := make(chan response, 1)
	pending, cancel := context.WithTimeout(ctx, time.Second)
	defer cancel()
	go func() { reply, err := client.Prompt(pending, id, prompt); result <- response{reply, err} }()
	waitMarker(t, ctx, filepath.Join(lock, "observed"))
	if os.Getenv("RELMOOR_GO_TEST_SPLIT") == "1" {
		probeCtx, cancel := context.WithTimeout(ctx, time.Second)
		defer cancel()
		if _, err := client.Ping(probeCtx, true); err != nil {
			t.Fatal("Control ping during held DB lock:", err)
		}
	}
	select {
	case early := <-result:
		t.Fatalf("Prompt completed while its database row was locked: %v %v", early.admitted, early.err)
	case <-time.After(25 * time.Millisecond):
	}
	reply := <-result
	var unknown *relmoor.UnknownReceipt
	if !errors.As(reply.err, &unknown) || unknown.ID != id {
		t.Fatalf("lost mutation reply: %v %v", reply.admitted, reply.err)
	}
	touch("checked", "")
	waitMarker(t, ctx, filepath.Join(lock, "committed"))
	return client.Prompt(ctx, id, prompt)
}

func waitMarker(t *testing.T, ctx context.Context, path string) {
	t.Helper()
	for {
		if _, err := os.Stat(path); err == nil {
			return
		}
		select {
		case <-ctx.Done():
			t.Fatal(ctx.Err())
		case <-time.After(10 * time.Millisecond):
		}
	}
}

type fileSnapshot string

func (f fileSnapshot) OpenSnapshot(_ context.Context, _ [32]byte) (io.ReadCloser, error) {
	return os.Open(string(f))
}

func TestSnapshotRunnerPostgreSQL(t *testing.T) {
	archive := os.Getenv("RELMOOR_GO_SNAPSHOT")
	if archive == "" {
		t.Skip("snapshot fixture subprocess")
	}
	ctx, cancel := context.WithTimeout(context.Background(), 25*time.Second)
	defer cancel()
	dir := os.Getenv("RELMOOR_GO_TEST_PRIVATE")
	seed := sha256.Sum256(append(read(t, filepath.Join(dir, "pairing.key")), 'P', 0, 0, 0, 0))
	key, err := relmoor.ParsePrivateKey(read(t, os.Getenv("RELMOOR_GO_TEST_OBSERVER")))
	if err != nil {
		t.Fatal(err)
	}
	cfg := relmoor.ConnectionConfig{
		Address: os.Getenv("RELMOOR_GO_TEST_ADDR"), CAPEM: read(t, filepath.Join(dir, "ca.crt")),
		Binding: id(t, "42000000000000000000000000000000"), BindingVersion: 1,
		PairingKey: ed25519.NewKeyFromSeed(seed[:]),
	}
	journal, err := relmoor.InitJournal(filepath.Join(t.TempDir(), "journal"))
	if err != nil {
		t.Fatal(err)
	}
	defer journal.Close()
	root := t.TempDir()
	if err := os.WriteFile(filepath.Join(root, "file_1.txt"), []byte("mutable live file"), 0600); err != nil {
		t.Fatal(err)
	}
	work, err := workspace.Open(workspace.Config{Root: root, Snapshots: fileSnapshot(archive)})
	if err != nil {
		t.Fatal(err)
	}
	defer work.Close()
	peer, err := relmoor.DialCombined(ctx, cfg, relmoor.RunnerConfig{
		Identity: relmoor.RunnerIdentity{
			Owner: id(t, "01010101010101010101010101010101"), Workspace: id(t, "02020202020202020202020202020202"),
			Runner: id(t, "52000000000000000000000000000000"), Observer: id(t, "4f000000000000000000000000000000"),
			Incarnation: 1, ObserverKeyVersion: 1,
		},
		ObserverKey: key, Journal: journal, Handlers: work.Handlers(),
		Approve: func(_ context.Context, i relmoor.Invocation) bool { return i.SnapshotSHA256 != nil },
		OnError: func(err error) { t.Log(err) },
	})
	if err != nil {
		t.Fatal(err)
	}
	defer func() {
		closeCtx, stop := context.WithTimeout(context.Background(), 3*time.Second)
		defer stop()
		if err := peer.Shutdown(closeCtx); err != nil {
			t.Error(err)
		}
	}()
	info, sub, err := peer.OpenAttached(ctx, relmoor.NewID(), nil)
	if err != nil || sub == nil {
		t.Fatal("open fixture:", err)
	}
	defer sub.Close()
	if _, err := peer.Prompt(ctx, relmoor.NewID(), &relmoor.PromptOptions{SessionId: info.SessionId, Text: "m4_parallel 1"}); err != nil {
		t.Fatal(err)
	}
	var contents bytes.Buffer
	for {
		d, err := sub.Next(ctx)
		if err != nil {
			t.Fatal(err)
		}
		if err = sub.Commit(d); err != nil {
			t.Fatal(err)
		}
		if out := d.Event.GetToolOutput(); out != nil {
			contents.Write(out.Data)
		}
		if status := d.Event.GetStatus(); status != nil && status.Phase == relmoor.Completed {
			break
		}
	}
	if contents.String() != "immutable snapshot file" {
		t.Fatalf("tool read %q", contents.String())
	}
}
