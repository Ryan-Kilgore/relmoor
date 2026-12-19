package workspace

import (
	"bytes"
	"context"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"sync"
	"testing"
	"time"

	"github.com/Ryan-Kilgore/relmoor/sdk/go"
)

type blockedOutput struct {
	entered chan struct{}
	release chan struct{}
	once    sync.Once
	data    bytes.Buffer
}

func (w *blockedOutput) Write(p []byte) (int, error) {
	w.once.Do(func() { close(w.entered) })
	<-w.release
	return w.data.Write(p)
}

func TestLinuxSandboxDrainFailureJoinsOutput(t *testing.T) {
	out := &blockedOutput{entered: make(chan struct{}), release: make(chan struct{})}
	cmd := exec.Command("/bin/sh", "-c", "printf output; exec sleep 30")
	cmd.Stdout = out
	cmd.WaitDelay = 5 * time.Second
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	group := filepath.Join(t.TempDir(), "missing")
	var result relmoor.Result
	done := make(chan struct{})
	go func() {
		result = waitSandbox(ctx, cmd, group)
		close(done)
	}()
	var once sync.Once
	release := func() { once.Do(func() { close(out.release) }) }
	t.Cleanup(func() {
		cancel()
		_ = cmd.Process.Kill()
		release()
		select {
		case <-done:
		case <-time.After(6 * time.Second):
			t.Error("sandbox wait did not finish")
		}
	})
	select {
	case <-out.entered:
	case <-time.After(5 * time.Second):
		t.Fatal("child did not start copying output")
	}
	cancel()
	select {
	case <-done:
		t.Fatalf("sandbox returned while still copying output: %+v", result)
	case <-time.After(100 * time.Millisecond):
	}
	release()
	select {
	case <-done:
	case <-time.After(6 * time.Second):
		t.Fatal("sandbox did not join the output copy")
	}
	if result.Outcome != relmoor.ToolAmbiguous || out.data.String() != "output" {
		t.Fatalf("wanted ambiguous result after joining output, got %+v and %q", result, out.data.String())
	}
}

func TestLinuxSandbox(t *testing.T) {
	group := os.Getenv("RELMOOR_TEST_CGROUP")
	if group == "" {
		t.Skip("set RELMOOR_TEST_CGROUP to an exclusive delegated writable cgroup v2 subtree")
	}
	sandbox := LinuxSandbox{CgroupRoot: group}
	root := t.TempDir()
	outside := filepath.Join(t.TempDir(), "sentinel")
	if err := os.WriteFile(outside, []byte("private"), 0600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("RELMOOR_SANDBOX_TEST_SECRET", "private")
	var out, diagnostics bytes.Buffer
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	r := sandbox.Run(ctx, root, "test ! -e '"+outside+"' && test -z \"$RELMOOR_SANDBOX_TEST_SECRET\" && printf visible > inside && cat inside", &out, &diagnostics)
	if r.Outcome != relmoor.Succeeded || out.String() != "visible" {
		t.Fatalf("sandbox command: %+v %q (%s)", r, out.String(), diagnostics.String())
	}
	if data, err := os.ReadFile(filepath.Join(root, "inside")); err != nil || string(data) != "visible" {
		t.Fatalf("workspace write: %q %v", data, err)
	}
	timeout, stop := context.WithTimeout(ctx, time.Second)
	defer stop()
	r = sandbox.Run(timeout, root, "(sleep 2; touch timeout-escaped) & wait", io.Discard, io.Discard)
	if r.Outcome != relmoor.TimedOut {
		t.Fatalf("sandbox timeout: %+v", r)
	}
	canceled, stopCanceled := context.WithCancel(ctx)
	defer stopCanceled()
	result := make(chan relmoor.Result, 1)
	go func() {
		result <- sandbox.Run(canceled, root, "(sleep 2; touch cancel-escaped) & touch started; wait", io.Discard, io.Discard)
	}()
	for {
		if _, err := os.Stat(filepath.Join(root, "started")); err == nil {
			break
		}
		select {
		case early := <-result:
			t.Fatalf("sandbox exited before cancel: %+v", early)
		case <-ctx.Done():
			t.Fatal(ctx.Err())
		case <-time.After(10 * time.Millisecond):
		}
	}
	stopCanceled()
	if r = <-result; r.Outcome != relmoor.ToolCanceled {
		t.Fatalf("sandbox cancellation: %+v", r)
	}
	if r = sandbox.Run(ctx, root, "(sleep 2; touch exit-escaped) & :", io.Discard, io.Discard); r.Outcome != relmoor.Succeeded {
		t.Fatalf("sandbox normal exit with descendant: %+v", r)
	}
	sandbox.CgroupRoot = filepath.Join(group, "missing")
	if r = sandbox.Run(ctx, root, "touch unsandboxed", io.Discard, io.Discard); r.Outcome != relmoor.ToolFailed {
		t.Fatalf("missing delegation: %+v", r)
	}
	for _, name := range []string{"timeout-escaped", "cancel-escaped", "exit-escaped", "unsandboxed"} {
		if _, err := os.Stat(filepath.Join(root, name)); !os.IsNotExist(err) {
			t.Fatalf("unexpected effect %s: %v", name, err)
		}
	}
	entries, err := os.ReadDir(group)
	if err != nil {
		t.Fatal(err)
	}
	for _, entry := range entries {
		if entry.IsDir() {
			t.Fatalf("sandbox left a process cgroup: %s", entry.Name())
		}
	}
}
