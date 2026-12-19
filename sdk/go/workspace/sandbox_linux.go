package workspace

import (
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"time"

	"github.com/Ryan-Kilgore/relmoor/sdk/go"
)

// LinuxSandbox is an opt-in shell executor. CgroupRoot is an exclusive,
// delegated cgroup v2 subtree outside the workspace. The application owns the
// subtree and must preserve it across restarts to identify abandoned jobs.
type LinuxSandbox struct {
	CgroupRoot   string
	Bubblewrap   string
	MemoryBytes  int64
	MaxProcesses int
}

func (s LinuxSandbox) Run(ctx context.Context, root, command string, stdout, stderr io.Writer) relmoor.Result {
	if err := ctx.Err(); err != nil {
		return failed(err)
	}
	if !filepath.IsAbs(s.CgroupRoot) || !filepath.IsAbs(root) || root == "/" || related(root, s.CgroupRoot) {
		return failed(errors.New("shell requires a delegated cgroup outside the workspace"))
	}
	program := s.Bubblewrap
	if program == "" {
		program = "/usr/bin/bwrap"
	}
	if !filepath.IsAbs(program) {
		return failed(errors.New("bubblewrap path must be absolute"))
	}
	if s.MemoryBytes <= 0 {
		s.MemoryBytes = 512 << 20
	}
	if s.MaxProcesses <= 0 {
		s.MaxProcesses = 128
	}
	group := filepath.Join(s.CgroupRoot, "relmoor-"+relmoor.NewID().String())
	if err := os.Mkdir(group, 0700); err != nil {
		return failed(err)
	}
	defer os.Remove(group)
	for file, value := range map[string]string{"pids.max": strconv.Itoa(s.MaxProcesses), "memory.max": strconv.FormatInt(s.MemoryBytes, 10), "cpu.max": "100000 100000"} {
		if err := os.WriteFile(filepath.Join(group, file), []byte(value), 0600); err != nil {
			return failed(err)
		}
	}
	cgroup, err := os.Open(group)
	if err != nil {
		return failed(err)
	}
	defer cgroup.Close()
	args := []string{"--unshare-all", "--unshare-user", "--disable-userns", "--die-with-parent", "--new-session", "--cap-drop", "ALL",
		"--clearenv", "--setenv", "PATH", "/usr/bin:/bin", "--setenv", "HOME", "/tmp",
		"--setenv", "TMPDIR", "/tmp", "--proc", "/proc", "--dev", "/dev", "--size", "134217728", "--tmpfs", "/tmp",
		"--bind", root, "/workspace", "--chdir", "/workspace", "--ro-bind", "/usr", "/usr"}
	for _, path := range []string{"/bin", "/sbin", "/lib", "/lib64"} {
		if _, e := os.Stat(path); e == nil {
			args = append(args, "--ro-bind", path, path)
		}
	}
	args = append(args, "--", "/bin/sh", "-c", command)
	cmd := exec.Command(program, args...)
	cmd.Env = []string{}
	cmd.Stdout, cmd.Stderr = stdout, stderr
	cmd.SysProcAttr = &syscall.SysProcAttr{UseCgroupFD: true, CgroupFD: int(cgroup.Fd()), Pdeathsig: syscall.SIGKILL}
	cmd.WaitDelay = 5 * time.Second
	if err = cmd.Start(); err != nil {
		return failed(err)
	}
	return waitSandbox(ctx, cmd, group)
}

func waitSandbox(ctx context.Context, cmd *exec.Cmd, group string) relmoor.Result {
	wait := make(chan error, 1)
	go func() { wait <- cmd.Wait() }()
	var waitErr error
	finished := false
	select {
	case waitErr = <-wait:
		finished = true
	case <-ctx.Done():
	}
	drainErr := drainCgroup(group)
	if !finished {
		if drainErr != nil {
			_ = cmd.Process.Kill()
		}
		waitErr = <-wait
	}
	if drainErr != nil {
		return relmoor.Result{Outcome: relmoor.ToolAmbiguous, Detail: drainErr.Error()}
	}
	if ctx.Err() != nil {
		return failed(ctx.Err())
	}
	if waitErr == nil {
		exit := int32(0)
		return relmoor.Result{Outcome: relmoor.Succeeded, ExitCode: &exit}
	}
	var exitErr *exec.ExitError
	if errors.As(waitErr, &exitErr) {
		status := exitErr.Sys().(syscall.WaitStatus)
		if status.Signaled() {
			signal := uint32(status.Signal())
			return relmoor.Result{Outcome: relmoor.ToolFailed, Signal: &signal}
		}
		code := int32(status.ExitStatus())
		return relmoor.Result{Outcome: relmoor.ToolFailed, ExitCode: &code}
	}
	return failed(waitErr)
}

func related(a, b string) bool {
	a, b = filepath.Clean(a), filepath.Clean(b)
	return a == b || strings.HasPrefix(a, b+"/") || strings.HasPrefix(b, a+"/")
}
func drainCgroup(group string) error {
	events := filepath.Join(group, "cgroup.events")
	data, err := os.ReadFile(events)
	if err == nil && strings.Contains(string(data), "populated 0\n") {
		return nil
	}
	if err = os.WriteFile(filepath.Join(group, "cgroup.kill"), []byte("1"), 0600); err != nil {
		return err
	}
	for deadline := time.Now().Add(5 * time.Second); time.Now().Before(deadline); {
		data, err = os.ReadFile(events)
		if err != nil {
			return err
		}
		if strings.Contains(string(data), "populated 0\n") {
			return nil
		}
		time.Sleep(10 * time.Millisecond)
	}
	return fmt.Errorf("cgroup %s did not drain", filepath.Base(group))
}
