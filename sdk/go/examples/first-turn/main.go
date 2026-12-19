package main

import (
	"context"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/signal"
	"path/filepath"
	"time"

	relmoor "github.com/Ryan-Kilgore/relmoor/sdk/go"
	"github.com/Ryan-Kilgore/relmoor/sdk/go/workspace"
)

const sample = "Hello from RELMOOR!\n"

func main() {
	if len(os.Args) != 6 {
		fmt.Fprintln(os.Stderr, "Run this example with just demo.")
		os.Exit(2)
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	if err := run(ctx, os.Args[1], os.Args[2], os.Args[3], os.Args[4], os.Args[5]); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(ctx context.Context, addr, private, observerPath, dir, prompt string) (err error) {
	seed, err := os.ReadFile(filepath.Join(private, "pairing.key"))
	if err != nil {
		return err
	}
	ca, err := os.ReadFile(filepath.Join(private, "ca.crt"))
	if err != nil {
		return err
	}
	observerPEM, err := os.ReadFile(observerPath)
	if err != nil {
		return err
	}
	observer, err := relmoor.ParsePrivateKey(observerPEM)
	if err != nil {
		return err
	}
	pairing := sha256.Sum256(append(seed, 'P', 0, 0, 0, 0))
	cfg := relmoor.ConnectionConfig{
		Address: addr, CAPEM: ca, Binding: relmoor.ID{0x42}, BindingVersion: 1,
		PairingKey: ed25519.NewKeyFromSeed(pairing[:]),
	}
	var owner, workspaceID relmoor.ID
	for i := range owner {
		owner[i], workspaceID[i] = 1, 2
	}
	root := filepath.Join(dir, "workspace")
	if err := os.Mkdir(root, 0700); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(root, "file_1.txt"), []byte(sample), 0600); err != nil {
		return err
	}
	tools, err := workspace.Open(workspace.Config{Root: root})
	if err != nil {
		return err
	}
	defer tools.Close()
	journal, err := relmoor.InitJournal(filepath.Join(dir, "runner.db"))
	if err != nil {
		return err
	}
	defer journal.Close()

	ctx, cancel := context.WithTimeout(ctx, 30*time.Second)
	defer cancel()
	allowRead := make(chan struct{})
	read := relmoor.Primitive{Action: "read_file", Version: 1}
	runner, err := relmoor.DialCombined(ctx, cfg, relmoor.RunnerConfig{
		Identity: relmoor.RunnerIdentity{
			Owner: owner, Workspace: workspaceID, Runner: relmoor.ID{0x52},
			Observer: relmoor.ID{0x4f}, Incarnation: 1, ObserverKeyVersion: 1,
		},
		ObserverKey: observer, Journal: journal,
		Handlers: map[relmoor.Primitive]relmoor.Handler{read: tools.Handlers()[read]},
		Approve: func(ctx context.Context, call relmoor.Invocation) bool {
			var args struct {
				Path string `json:"path"`
			}
			if call.Primitive != read || json.Unmarshal(call.Arguments, &args) != nil || args.Path != "file_1.txt" {
				return false
			}
			select {
			case <-allowRead:
				return true
			case <-ctx.Done():
				return false
			}
		},
	})
	if err != nil {
		return err
	}
	defer func() {
		cleanup, stop := context.WithTimeout(context.Background(), 5*time.Second)
		defer stop()
		err = errors.Join(err, runner.Shutdown(cleanup))
	}()

	saved, err := os.OpenFile(filepath.Join(dir, "events.jsonl"), os.O_CREATE|os.O_EXCL|os.O_RDWR, 0600)
	if err != nil {
		return err
	}
	defer saved.Close()

	if err := start(ctx, cfg, prompt, saved); err != nil {
		return err
	}
	if _, err := saved.Seek(0, 0); err != nil {
		return err
	}
	decoder := json.NewDecoder(saved)
	var last checkpoint
	for {
		if err := decoder.Decode(&last); errors.Is(err, io.EOF) {
			break
		} else if err != nil {
			return err
		}
	}
	if last.Sequence == 0 {
		return errors.New("no cursor recorded")
	}
	fmt.Printf("Saved cursor %d and closed the client connection.\n", last.Sequence)
	return resume(ctx, cfg, last, saved, allowRead)
}

type checkpoint struct {
	Session             relmoor.ID
	Sequence, Execution uint64
	Event               json.RawMessage
}

func save(file *os.File, sub *relmoor.Subscription, session relmoor.ID, delivery relmoor.Delivery) error {
	event, err := json.Marshal(delivery.Event)
	if err != nil {
		return err
	}
	if err := json.NewEncoder(file).Encode(checkpoint{session, delivery.Event.Sequence, delivery.Event.ExecutionId, event}); err != nil {
		return err
	}
	if err := file.Sync(); err != nil {
		return err
	}
	return sub.Commit(delivery)
}

func start(ctx context.Context, cfg relmoor.ConnectionConfig, prompt string, file *os.File) error {
	client, err := relmoor.Dial(ctx, cfg)
	if err != nil {
		return err
	}
	defer client.Close()
	session, sub, err := client.OpenAttached(ctx, relmoor.NewID(), nil)
	if err != nil {
		return err
	}
	if sub == nil {
		return errors.New("session did not attach")
	}
	defer sub.Close()
	admitted, err := client.Prompt(ctx, relmoor.NewID(), &relmoor.PromptOptions{
		SessionId: session.SessionId, Text: prompt,
	})
	if err != nil {
		return err
	}
	for {
		d, err := sub.Next(ctx)
		if err != nil {
			return err
		}
		if err := save(file, sub, relmoor.ID(session.SessionId), d); err != nil {
			return err
		}
		if d.Event.ExecutionId == admitted.ExecutionId && d.Event.GetStatus().GetPhase() == relmoor.Accepted {
			return nil
		}
	}
}

func resume(ctx context.Context, cfg relmoor.ConnectionConfig, last checkpoint, file *os.File, allowRead chan struct{}) error {
	client, err := relmoor.Dial(ctx, cfg)
	if err != nil {
		return err
	}
	defer client.Close()
	sub, err := client.Attach(ctx, last.Session, last.Sequence)
	if err != nil {
		return err
	}
	defer sub.Close()
	close(allowRead)
	want := last.Sequence + 1
	var output, final string
	for {
		d, err := sub.Next(ctx)
		if err != nil {
			return err
		}
		if d.Event.Sequence != want || d.Event.ExecutionId != last.Execution {
			return fmt.Errorf("unexpected replay coordinate: sequence %d, execution %d", d.Event.Sequence, d.Event.ExecutionId)
		}
		if want == last.Sequence+1 {
			fmt.Printf("Reconnected at sequence %d.\n", want)
		}
		want++
		if err := save(file, sub, last.Session, d); err != nil {
			return err
		}
		if chunk := d.Event.GetToolOutput(); chunk != nil {
			output += string(chunk.Data)
		}
		if message := d.Event.GetAssistantMessage(); message != nil {
			final = message.DisplayText
		}
		switch d.Event.GetStatus().GetPhase() {
		case relmoor.Completed:
			if output != sample || final != "Read file_1.txt." {
				return fmt.Errorf("unexpected tool or final response: %q, %q", output, final)
			}
			fmt.Printf("Tool result: %sFinal response: %s\n", output, final)
			return nil
		case relmoor.Failed, relmoor.Canceled, relmoor.Ambiguous:
			return fmt.Errorf("turn did not complete: %v", d.Event.GetStatus())
		}
	}
}
