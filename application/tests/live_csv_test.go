package main

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	relmoor "github.com/Ryan-Kilgore/relmoor/sdk/go"
	"golang.org/x/sys/unix"
	"google.golang.org/protobuf/encoding/protojson"
	"google.golang.org/protobuf/proto"
)

func testTerminal(t *testing.T) (*operator, int) {
	t.Helper()
	flags := unix.O_RDWR | unix.O_NOCTTY | unix.O_CLOEXEC | unix.O_NONBLOCK
	master, err := unix.Open("/dev/ptmx", flags, 0)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = unix.Close(master) })
	if err := unix.IoctlSetPointerInt(master, unix.TIOCSPTLCK, 0); err != nil {
		t.Fatal(err)
	}
	n, err := unix.IoctlGetInt(master, unix.TIOCGPTN)
	if err != nil {
		t.Fatal(err)
	}
	slave, err := unix.Open(fmt.Sprintf("/dev/pts/%d", n), flags, 0)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = unix.Close(slave) })
	attrs, err := unix.IoctlGetTermios(slave, unix.TCGETS)
	if err != nil {
		t.Fatal(err)
	}
	attrs.Lflag = (attrs.Lflag | unix.ICANON) &^ (unix.ECHO | unix.ECHONL)
	attrs.Cc[unix.VEOF] = 4
	if err := unix.IoctlSetTermios(slave, unix.TCSETS, attrs); err != nil {
		t.Fatal(err)
	}
	return &operator{slave, make(chan struct{}, 1)}, master
}

func terminalInput(t *testing.T, master int, text string) {
	t.Helper()
	if n, err := unix.Write(master, []byte(text)); err != nil || n != len(text) {
		t.Fatalf("operator test input: %d, %v", n, err)
	}
}

func terminalOutput(t *testing.T, master int, end string) string {
	t.Helper()
	deadline := time.Now().Add(3 * time.Second)
	var output strings.Builder
	for time.Now().Before(deadline) {
		fds := []unix.PollFd{{Fd: int32(master), Events: unix.POLLIN}}
		if n, err := unix.Poll(fds, int(time.Until(deadline).Milliseconds())+1); err != nil || n == 0 {
			if err == unix.EINTR {
				continue
			}
			break
		}
		var buf [4096]byte
		n, err := unix.Read(master, buf[:])
		if err == unix.EAGAIN || err == unix.EINTR {
			continue
		}
		if err != nil || n == 0 {
			t.Fatalf("operator test output: %d, %v", n, err)
		}
		output.Write(buf[:n])
		if strings.Contains(output.String(), end) {
			return output.String()
		}
	}
	t.Fatalf("prompt did not reach terminal: %q", output.String())
	return ""
}

func startReview(t *testing.T, tty *operator, ctx context.Context, attempt uint64) <-chan bool {
	t.Helper()
	out := make(chan bool, 1)
	go func() {
		out <- tty.approve(ctx, relmoor.Invocation{
			Attempt:   relmoor.Attempt{Session: relmoor.ID{1}, Execution: 7, Operation: 3, Attempt: attempt, Generation: 2, Nonce: relmoor.ID{2}},
			Primitive: relmoor.Primitive{Action: "run_shell", Version: 1},
			Arguments: []byte(`{"command":"printf '\u001b[2J'","timeout_seconds":19}`),
		})
	}()
	return out
}

func displayedAnswer(t *testing.T, master int) (answer, transcript string) {
	t.Helper()
	transcript = terminalOutput(t, master, "anything else denies: ")
	_, tail, ok := strings.Cut(transcript, "Type yes ")
	if !ok {
		t.Fatalf("no contextual approval in %q", transcript)
	}
	token, _, _ := strings.Cut(tail, " ")
	return "yes " + token, transcript
}

func reviewResult(t *testing.T, result <-chan bool) bool {
	t.Helper()
	select {
	case approved := <-result:
		return approved
	case <-time.After(3 * time.Second):
		t.Fatal("approval did not return")
		return false
	}
}

func TestToolApproval(t *testing.T) {
	for _, tc := range []struct {
		name, answer string
		approved     bool
	}{
		{"explicit denial", "no\n", false},
		{"bare yes", "yes\n", false},
		{"EOF", "\x04", false},
		{"EOF after consent text without newline", "<answer>\x04", false},
		{"exact contextual consent", "<answer>\n", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tty, master := testTerminal(t)
			ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
			defer cancel()
			result := startReview(t, tty, ctx, 4)
			answer, transcript := displayedAnswer(t, master)
			for _, field := range []string{"\"run_shell\" version 1", "/workspace (delegated sandbox)", "attempt: 4", "generation: 2", "operation: 3", "19 seconds", `\\u001b[2J`} {
				if !strings.Contains(transcript, field) || strings.ContainsRune(transcript, '\x1b') {
					t.Fatalf("missing escaped review field %q in %q", field, transcript)
				}
			}
			terminalInput(t, master, strings.ReplaceAll(tc.answer, "<answer>", answer))
			if got := reviewResult(t, result); got != tc.approved {
				t.Fatalf("approval=%t, want %t", got, tc.approved)
			}
		})
	}
}

func TestCanceledReviewCannotAuthorizeNextAttempt(t *testing.T) {
	tty, master := testTerminal(t)
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	first := startReview(t, tty, ctx, 1)
	old, _ := displayedAnswer(t, master)
	tty.preview(relmoor.Preview{Text: "must not appear during review"})
	cancel()
	if reviewResult(t, first) {
		t.Fatal("canceled prompt granted consent")
	}

	// Deliberately queue a line while no review is active. Observe readiness
	// before starting the next review so the input flush is actually exercised.
	terminalInput(t, master, old+"\n")
	fds := []unix.PollFd{{Fd: int32(tty.fd), Events: unix.POLLIN}}
	if _, err := unix.Poll(fds, 3000); err != nil || fds[0].Revents&unix.POLLIN == 0 {
		t.Fatalf("stale input was not queued: %v", err)
	}
	active, finish := context.WithTimeout(context.Background(), 3*time.Second)
	defer finish()
	second := startReview(t, tty, active, 2)
	newAnswer, transcript := displayedAnswer(t, master)
	if strings.Contains(transcript, "must not appear") {
		t.Fatal("preview overwrote approval UI")
	}
	terminalInput(t, master, newAnswer+"\n")
	if !reviewResult(t, second) {
		t.Fatal("queued input or canceled reader displaced the new attempt's consent")
	}

	third := startReview(t, tty, active, 3)
	_, _ = displayedAnswer(t, master)
	terminalInput(t, master, old+"\n")
	if reviewResult(t, third) {
		t.Fatal("an earlier attempt's exact consent authorized another attempt")
	}
}

func TestSelectExactReturnedModel(t *testing.T) {
	for _, tc := range []struct{ input, want string }{{"gpt-test", ""}, {"gpt-test-1 ", ""}, {"gpt-test-1", "gpt-test-1"}} {
		t.Run(tc.input, func(t *testing.T) {
			tty, master := testTerminal(t)
			ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
			defer cancel()
			type selection struct {
				model string
				err   error
			}
			out := make(chan selection, 1)
			go func() {
				model, err := chooseModel(ctx, tty, &relmoor.ModelList{Models: []*relmoor.Model{{Slug: "gpt-test-1"}, {Slug: "gpt-test-2"}}})
				out <- selection{model, err}
			}()
			terminalOutput(t, master, "Enter the full model slug: ")
			terminalInput(t, master, tc.input+"\n")
			select {
			case got := <-out:
				if got.model != tc.want || (got.err == nil) != (tc.want != "") {
					t.Fatalf("selection %q: %v", got.model, got.err)
				}
			case <-ctx.Done():
				t.Fatal("model selection did not return")
			}
		})
	}
	got, err := chooseModel(context.Background(), nil, &relmoor.ModelList{Models: []*relmoor.Model{{Slug: "first"}, {Slug: defaultModel}}})
	if err != nil || got != defaultModel {
		t.Fatalf("preferred model = %q: %v", got, err)
	}
}

func TestPromptRequestCannotBeReplaced(t *testing.T) {
	dir := t.TempDir()
	id, session := relmoor.ID{1}, relmoor.ID{2}
	params := &relmoor.PromptOptions{SessionId: session[:], Text: "literal prompt\n"}
	if err := saveRequest(dir, "prompt", id, params); err != nil {
		t.Fatal(err)
	}
	if err := saveRequest(dir, "prompt", relmoor.ID{3}, &relmoor.PromptOptions{SessionId: session[:], Text: "a different prompt"}); err == nil {
		t.Fatal("a new request overwrote the original intent")
	}
	data, err := os.ReadFile(filepath.Join(dir, "prompt.request.json"))
	if err != nil {
		t.Fatal(err)
	}
	var request struct {
		ID     string          `json:"request_id"`
		Params json.RawMessage `json:"parameters"`
	}
	if err := json.Unmarshal(data, &request); err != nil {
		t.Fatal(err)
	}
	var saved relmoor.PromptOptions
	if err := protojson.Unmarshal(request.Params, &saved); err != nil || request.ID != uuid(id) || !proto.Equal(&saved, params) {
		t.Fatalf("original prompt identity or parameters were lost: %v", err)
	}
}

type recordedStream struct {
	pending []*relmoor.DurableEvent
	saved   *json.Decoder
}

func (s *recordedStream) Next(context.Context) (relmoor.Delivery, error) {
	if len(s.pending) == 0 {
		return relmoor.Delivery{}, io.EOF
	}
	event := s.pending[0]
	s.pending = s.pending[1:]
	return relmoor.Delivery{Event: event}, nil
}

func (s *recordedStream) Commit(d relmoor.Delivery) error {
	var row struct {
		Sequence uint64 `json:"sequence"`
		Event    []byte `json:"event_protobuf"`
	}
	if err := s.saved.Decode(&row); err != nil {
		return fmt.Errorf("cursor advanced before event save: %w", err)
	}
	var event relmoor.DurableEvent
	if err := proto.Unmarshal(row.Event, &event); err != nil || row.Sequence != d.Event.Sequence || !proto.Equal(&event, d.Event) {
		return fmt.Errorf("wrong event saved before cursor %d", d.Event.Sequence)
	}
	return nil
}

func TestDurableTerminalRequiresMatchingFinal(t *testing.T) {
	const (
		message  = `"assistantMessage":{"epoch":2,"displayText":"finished"}`
		usage    = `"usage":{"model":"example"}`
		complete = `"status":{"phase":"COMPLETED"}`
	)
	for _, tc := range []struct {
		name   string
		events []string
		err    string
	}{
		{"matching final", []string{message, usage, complete}, ""},
		{"missing terminal", []string{message, usage}, "outcome unresolved"},
		{"durable event gap", []string{message, "skip:" + usage, complete}, "durable event gap"},
		{"missing final", []string{usage, complete}, "without a matching durable final"},
		{"prior tool-bearing display", []string{message, usage, `"status":{"phase":"AWAITING_RUNNER"}`, usage, complete}, "without a matching durable final"},
		{"final for another execution", []string{"foreign:" + message, usage, complete}, "without a matching durable final"},
		{"failure", []string{message, usage, `"status":{"phase":"FAILED"}`}, "FAILED"},
		{"canceled", []string{`"status":{"phase":"CANCELED"}`}, "CANCELED"},
		{"ambiguous", []string{`"status":{"phase":"AMBIGUOUS"}`}, "AMBIGUOUS"},
		{"ambiguous effect", []string{`"toolObservation":{"operationId":"3","disposition":{"outcome":"AMBIGUOUS"}}`, message, usage, complete}, "ambiguous effect"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			log, err := os.Create(filepath.Join(t.TempDir(), "events.jsonl"))
			if err != nil {
				t.Fatal(err)
			}
			defer log.Close()
			reader, err := os.Open(log.Name())
			if err != nil {
				t.Fatal(err)
			}
			defer reader.Close()
			stream := &recordedStream{saved: json.NewDecoder(reader)}
			for i, detail := range tc.events {
				execution := 7
				if strings.HasPrefix(detail, "foreign:") {
					execution, detail = 8, strings.TrimPrefix(detail, "foreign:")
				}
				event := new(relmoor.DurableEvent)
				sequence := i + 1
				if strings.HasPrefix(detail, "skip:") {
					sequence, detail = sequence+1, strings.TrimPrefix(detail, "skip:")
				}
				data := fmt.Appendf(nil, `{"sequence":"%d","executionId":"%d",%s}`, sequence, execution, detail)
				if err := protojson.Unmarshal(data, event); err != nil {
					t.Fatal(err)
				}
				stream.pending = append(stream.pending, event)
			}
			final, err := captureTurn(context.Background(), stream, log, relmoor.ID{1}, 7, nil)
			if tc.err == "" {
				if err != nil || final != "finished" {
					t.Fatalf("final %q: %v", final, err)
				}
			} else if final != "" || err == nil || !strings.Contains(err.Error(), tc.err) {
				t.Fatalf("accepted incorrect terminal outcome: final %q, error %v (want %q)", final, err, tc.err)
			}
		})
	}
}
