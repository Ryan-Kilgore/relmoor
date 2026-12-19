// The live acceptance client is built from sdk/go, without a separate module.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/netip"
	"os"
	"os/signal"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode/utf8"

	relmoor "github.com/Ryan-Kilgore/relmoor/sdk/go"
	"github.com/Ryan-Kilgore/relmoor/sdk/go/workspace"
	"golang.org/x/sys/unix"
	"google.golang.org/protobuf/encoding/protojson"
	"google.golang.org/protobuf/proto"
)

const defaultModel = "gpt-6.2-sol"

func main() {
	if len(os.Args) != 6 {
		fmt.Fprintln(os.Stderr, "usage: live-csv ADDRESS CLIENT_DIR WORKSPACE CGROUP TASK_FILE")
		os.Exit(2)
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, unix.SIGTERM, unix.SIGHUP)
	defer stop()
	if err := liveCSV(ctx, os.Args[1:]); err != nil {
		fmt.Fprintf(os.Stderr, "Live CSV acceptance did not pass: %+q\n", err.Error())
		os.Exit(1)
	}
}

func liveCSV(ctx context.Context, args []string) error {
	tty, err := openOperator()
	if err != nil {
		return err
	}
	defer unix.Close(tty.fd)
	final, err := run(ctx, tty, args[0], args[1], args[2], args[3], args[4])
	if err != nil {
		return err
	}
	display, cancel := context.WithTimeout(ctx, 5*time.Second)
	defer cancel()
	return tty.show(display, fmt.Sprintf("\nDurable final: %+q\nCompleted; all local attempts confirmed. Workspace evaluation is separate.\n", final))
}

func uuid(id relmoor.ID) string {
	s := id.String()
	return s[:8] + "-" + s[8:12] + "-" + s[12:16] + "-" + s[16:20] + "-" + s[20:]
}

func loadIDs(dir string) ([5]relmoor.ID, error) {
	var ids [5]relmoor.ID
	raw, err := os.ReadFile(filepath.Join(dir, "ids"))
	if err != nil {
		return ids, err
	}
	rows := strings.Split(strings.TrimSuffix(string(raw), "\n"), "\n")
	if len(rows) != len(ids) {
		return ids, errors.New("ids must contain binding, owner, workspace, runner and observer, one per line")
	}
	for i, row := range rows {
		id, err := relmoor.ParseID(row)
		if err != nil || row != uuid(id) {
			return ids, fmt.Errorf("ids line %d must contain a canonical UUID", i+1)
		}
		ids[i] = id
	}
	return ids, nil
}

func localInputs(addr, root, group string) error {
	host, port, err := net.SplitHostPort(addr)
	ip, ipErr := netip.ParseAddr(host)
	p, portErr := strconv.ParseUint(port, 10, 16)
	if err != nil || ipErr != nil || !ip.IsLoopback() || portErr != nil || p == 0 {
		return errors.New("ADDRESS must be a numeric loopback address with a port")
	}
	dir, err := os.Open(root)
	if err != nil {
		return err
	}
	_, err = dir.Readdirnames(1)
	_ = dir.Close()
	if err == nil {
		return errors.New("WORKSPACE must be empty")
	}
	if !errors.Is(err, io.EOF) {
		return err
	}
	var fs unix.Statfs_t
	if !filepath.IsAbs(group) || unix.Statfs(group, &fs) != nil || fs.Type != unix.CGROUP2_SUPER_MAGIC || unix.Access(group, unix.W_OK) != nil {
		return errors.New("CGROUP must be an absolute, writable delegated cgroup v2 directory")
	}
	controllers, err := os.ReadFile(filepath.Join(group, "cgroup.subtree_control"))
	if err != nil {
		return err
	}
	available := strings.Fields(string(controllers))
	for _, required := range []string{"cpu", "memory", "pids"} {
		if !slices.Contains(available, required) {
			return fmt.Errorf("CGROUP must delegate the %s controller", required)
		}
	}
	if err := unix.Access("/usr/bin/bwrap", unix.X_OK); err != nil {
		return errors.New("the delegated Linux sandbox needs executable /usr/bin/bwrap")
	}
	return nil
}

// Publish complete files to the monitor and never replace prior run artifacts.
func createArtifact(dir, name string, data []byte) (err error) {
	file, err := os.CreateTemp(dir, ".live-csv-*")
	if err != nil {
		return err
	}
	defer os.Remove(file.Name())
	_, err = file.Write(data)
	if err == nil {
		err = file.Sync()
	}
	if err = errors.Join(err, file.Close()); err != nil {
		return err
	}
	if err = unix.Renameat2(unix.AT_FDCWD, file.Name(), unix.AT_FDCWD, filepath.Join(dir, name), unix.RENAME_NOREPLACE); err != nil {
		return err
	}
	return syncDir(dir)
}

func syncDir(dir string) error {
	parent, err := os.Open(dir)
	if err != nil {
		return err
	}
	return errors.Join(parent.Sync(), parent.Close())
}

func saveRequest(dir, name string, id relmoor.RequestID, parameters proto.Message) error {
	payload, err := protojson.Marshal(parameters)
	if err != nil {
		return err
	}
	data, err := json.Marshal(struct {
		Request    string          `json:"request_id"`
		Parameters json.RawMessage `json:"parameters"`
	}{uuid(id), payload})
	if err != nil {
		return err
	}
	return createArtifact(dir, name+".request.json", append(data, '\n'))
}

// Never render remote failure detail: even escaped text could contain credentials.
func rpcError(op string, err error) error {
	var unknown *relmoor.UnknownReceipt
	var failure *relmoor.Failure
	switch {
	case errors.As(err, &unknown):
		return fmt.Errorf("%s receipt unresolved; retain the original request %s and its parameters", op, uuid(unknown.ID))
	case errors.As(err, &failure):
		return fmt.Errorf("%s rejected (%s)", op, failure.Kind)
	}
	for _, kind := range []error{context.Canceled, context.DeadlineExceeded, relmoor.ErrProtocol, relmoor.ErrUnavailable} {
		if errors.Is(err, kind) {
			return fmt.Errorf("%s: %w", op, kind)
		}
	}
	return fmt.Errorf("%s did not return a confirmed reply", op)
}

func run(ctx context.Context, tty *operator, addr, dir, root, group, taskPath string) (final string, err error) {
	root, err = filepath.Abs(root)
	if err != nil {
		return "", err
	}
	root, err = filepath.EvalSymlinks(root)
	if err != nil {
		return "", err
	}
	if err := localInputs(addr, root, group); err != nil {
		return "", err
	}
	ids, err := loadIDs(dir)
	if err != nil {
		return "", err
	}
	ca, err := os.ReadFile(filepath.Join(dir, "ca.crt"))
	if err != nil {
		return "", err
	}
	pairingPEM, err := os.ReadFile(filepath.Join(dir, "pairing.pem"))
	if err != nil {
		return "", err
	}
	pairing, err := relmoor.ParsePrivateKey(pairingPEM)
	if err != nil {
		return "", errors.New("pairing.pem must contain an Ed25519 key")
	}
	observerPEM, err := os.ReadFile(filepath.Join(dir, "observer.pem"))
	if err != nil {
		return "", err
	}
	observer, err := relmoor.ParsePrivateKey(observerPEM)
	if err != nil {
		return "", errors.New("observer.pem must contain an Ed25519 key")
	}
	text, err := os.ReadFile(taskPath)
	if err != nil {
		return "", err
	}
	task := string(text)
	if !utf8.ValidString(task) || strings.TrimSpace(task) == "" {
		return "", errors.New("TASK_FILE must contain a nonempty UTF-8 prompt")
	}
	if err := createArtifact(dir, "client.pid", fmt.Appendf(nil, "%d\n", os.Getpid())); err != nil {
		return "", err
	}

	tools, err := workspace.Open(workspace.Config{Root: root, Shell: workspace.LinuxSandbox{CgroupRoot: group}})
	if err != nil {
		return "", err
	}
	drained := true
	defer func() {
		if drained {
			err = errors.Join(err, tools.Close())
		}
	}()
	// No approval before this exact turn's admission receipt is durably saved.
	armed := make(chan struct{})
	var session relmoor.ID
	var execution uint64
	var turn context.Context
	approve := func(toolCtx context.Context, call relmoor.Invocation) bool {
		select {
		case <-armed:
		case <-toolCtx.Done():
			return false
		case <-ctx.Done():
			return false
		}
		if turn.Err() != nil || call.Attempt.Session != session || call.Attempt.Execution != execution {
			return false
		}
		review, cancel := context.WithCancel(toolCtx)
		stop := context.AfterFunc(turn, cancel)
		defer cancel()
		defer stop()
		return tty.approve(review, call) && turn.Err() == nil
	}

	journal, err := relmoor.InitJournal(filepath.Join(dir, "runner.db"))
	if err != nil {
		return "", err
	}
	defer func() {
		if drained {
			err = errors.Join(err, journal.Close())
		}
	}()
	client, err := relmoor.DialCombined(ctx, relmoor.ConnectionConfig{
		Address: addr, CAPEM: ca, Binding: ids[0], BindingVersion: 1, PairingKey: pairing,
	}, relmoor.RunnerConfig{
		Identity: relmoor.RunnerIdentity{
			Owner: ids[1], Workspace: ids[2], Runner: ids[3], Observer: ids[4], Incarnation: 1, ObserverKeyVersion: 1,
		},
		ObserverKey: observer, Journal: journal, Handlers: tools.Handlers(), Approve: approve,
	})
	if err != nil {
		return "", rpcError("Pairing", err)
	}
	defer func() {
		cleanup, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		defer cancel()
		if e := client.Shutdown(cleanup); e != nil {
			// A runner may still be using these handles. Leave them owned until process exit.
			drained = false
			err = errors.Join(err, errors.New("runner did not drain; tool outcomes remain unresolved"))
			return
		}
		err = errors.Join(err, checkPending(journal))
	}()

	status, err := client.ServerStatus(ctx)
	if err != nil {
		return "", rpcError("ServerStatus", err)
	}
	if status.PackageVersion != "0.0.1" || !status.DbReady {
		return "", errors.New("expected RELMOOR 0.0.1 with a ready database")
	}
	login, finishLogin := context.WithTimeout(ctx, 10*time.Minute)
	account, err := client.Login(login, func(endpoint string) error {
		if strings.IndexFunc(endpoint, func(r rune) bool { return r < 0x21 || r > 0x7e }) >= 0 {
			return errors.New("invalid sign-in URL")
		}
		return tty.show(login, "Open this URL locally to sign in, then return here:\n"+endpoint+"\n")
	})
	finishLogin()
	if err != nil || !account.GetSignedIn() {
		return "", errors.New("OAuth sign-in was not confirmed")
	}
	models, err := client.Models(ctx)
	if err != nil {
		return "", rpcError("Models", err)
	}
	model, err := chooseModel(ctx, tty, models)
	if err != nil {
		return "", err
	}

	var cancelTurn context.CancelFunc
	turn, cancelTurn = context.WithTimeout(ctx, 20*time.Minute)
	defer cancelTurn()
	openID, open := relmoor.NewID(), &relmoor.OpenOptions{Model: model, Attach: true}
	if err := saveRequest(dir, "open", openID, open); err != nil {
		return "", err
	}
	info, sub, err := client.OpenAttached(turn, openID, open)
	if err != nil {
		return "", rpcError("OpenAttached", err)
	}
	if sub == nil {
		return "", errors.New("OpenAttached receipt did not include an attachment; original request retained")
	}
	defer sub.Close()
	if info.AfterSequence != 0 || info.LatestSequence != 0 || info.Model != model {
		return "", errors.New("OpenAttached did not return a fresh session on the selected model")
	}
	session = relmoor.ID(info.SessionId)

	events, err := os.OpenFile(filepath.Join(dir, "events.jsonl"), os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return "", err
	}
	defer func() { err = errors.Join(err, events.Close()) }()
	if err := syncDir(dir); err != nil {
		return "", err
	}
	promptID, prompt := relmoor.NewID(), &relmoor.PromptOptions{SessionId: session[:], Text: task}
	if err := saveRequest(dir, "prompt", promptID, prompt); err != nil {
		return "", err
	}
	if err := createArtifact(dir, "inference.ready", []byte("SignedIn\n")); err != nil {
		return "", err
	}
	admitted, err := client.Prompt(turn, promptID, prompt)
	if err != nil {
		return "", rpcError("Prompt", err)
	}
	execution = admitted.ExecutionId
	defer func() {
		if final == "" && turn.Err() != nil {
			interrupt, cancel := context.WithTimeout(context.Background(), 5*time.Second)
			defer cancel()
			if e := client.Interrupt(interrupt, relmoor.NewID(), session, execution); e != nil {
				err = errors.Join(err, rpcError("Interrupt", e))
			}
		}
	}()
	if err := createArtifact(dir, "run.ids", fmt.Appendf(nil, "%s\n%d\n", uuid(session), execution)); err != nil {
		return "", err
	}
	close(armed)
	previewCtx, stopPreview := context.WithCancel(turn)
	previewDone := make(chan struct{})
	go func() {
		defer close(previewDone)
		for {
			p, err := sub.NextPreview(previewCtx)
			if err != nil || previewCtx.Err() != nil {
				return
			}
			if p.Execution == execution {
				tty.preview(p)
			}
		}
	}()
	inferenceMarker := filepath.Join(dir, "inference.active")
	defer os.Remove(inferenceMarker)
	final, err = captureTurn(turn, sub, events, session, execution, func(phase relmoor.Phase) error {
		if phase == relmoor.Inferencing {
			return os.WriteFile(inferenceMarker, []byte("1\n"), 0600)
		}
		if err := os.Remove(inferenceMarker); !errors.Is(err, os.ErrNotExist) {
			return err
		}
		return nil
	})
	stopPreview()
	<-previewDone
	if err != nil {
		return "", err
	}
	// Session events and ToolSettled travel on different streams. Keep reading
	// Control briefly before shutdown, which closes the association first.
	wait, stop := context.WithTimeout(turn, 5*time.Second)
	defer stop()
	ticker := time.NewTicker(50 * time.Millisecond)
	defer ticker.Stop()
	for {
		err = checkPending(journal)
		var pending *unconfirmedAttempt
		if !errors.As(err, &pending) {
			return final, err
		}
		select {
		case <-wait.Done():
			return final, err
		case <-ticker.C:
		}
	}
}

func chooseModel(ctx context.Context, tty *operator, models *relmoor.ModelList) (string, error) {
	var slugs []string
	for _, model := range models.GetModels() {
		slug := model.GetSlug()
		if slug == defaultModel {
			return slug, nil
		}
		if slug != "" && !strings.ContainsAny(slug, "\r\n") {
			slugs = append(slugs, slug)
		}
	}
	if len(slugs) == 0 {
		return "", errors.New("no selectable model returned by the signed-in service")
	}
	var list strings.Builder
	list.WriteString("\nAvailable model slugs:\n")
	for _, slug := range slugs {
		fmt.Fprintf(&list, "  %+q\n", slug)
	}
	line, err := tty.ask(ctx, list.String(), "Enter the full model slug: ")
	if err != nil {
		return "", fmt.Errorf("model selection: %w", err)
	}
	if !slices.Contains(slugs, line) {
		return "", errors.New("invalid model selection: enter exactly one returned slug")
	}
	return line, nil
}

type unconfirmedAttempt struct{ relmoor.Attempt }

func (e *unconfirmedAttempt) Error() string {
	a := e.Attempt
	return fmt.Sprintf("local attempt %s/%d/%d/%d/%d remains unresolved", uuid(a.Session), a.Execution, a.Operation, a.Attempt, a.Generation)
}

func checkPending(journal *relmoor.Journal) error {
	for after := ""; ; {
		pending, next, err := journal.Pending(after, 256)
		if err != nil {
			return err
		}
		if len(pending) != 0 {
			return &unconfirmedAttempt{pending[0].Attempt}
		}
		if next == "" {
			return nil
		}
		after = next
	}
}

type eventStream interface {
	Next(context.Context) (relmoor.Delivery, error)
	Commit(relmoor.Delivery) error
}

func captureTurn(ctx context.Context, sub eventStream, log *os.File, session relmoor.ID, execution uint64, onPhase func(relmoor.Phase) error) (string, error) {
	// The full protobuf (including unknown fields) is stored as base64 in each JSONL row.
	type checkpoint struct {
		Session   string `json:"session"`
		Sequence  uint64 `json:"sequence"`
		Execution uint64 `json:"execution"`
		Event     []byte `json:"event_protobuf"`
	}
	encoder := json.NewEncoder(log)
	var final string
	var finalSequence, usageSequence uint64
	for want := uint64(1); ; want++ {
		d, err := sub.Next(ctx)
		if err != nil {
			return "", rpcError("Durable outcome unresolved", err)
		}
		e := d.Event
		if e.Sequence != want {
			return "", fmt.Errorf("durable event gap: expected sequence %d, got %d", want, e.Sequence)
		}
		payload, err := proto.Marshal(e)
		if err != nil {
			return "", errors.New("could not encode the durable event")
		}
		if err := encoder.Encode(checkpoint{uuid(session), e.Sequence, e.ExecutionId, payload}); err != nil {
			return "", err
		}
		if err := log.Sync(); err != nil {
			return "", err
		}
		if err := sub.Commit(d); err != nil {
			return "", rpcError("Cursor commit", err)
		}
		if e.ExecutionId != execution {
			continue
		}
		if e.GetToolObservation().GetDisposition().GetOutcome() == relmoor.ToolAmbiguous {
			return "", errors.New("tool reported an ambiguous effect")
		}
		if message := e.GetAssistantMessage(); message != nil {
			final, finalSequence = message.DisplayText, e.Sequence
		}
		if e.GetUsage() != nil {
			usageSequence = e.Sequence
		}
		status := e.GetStatus()
		if status != nil && onPhase != nil {
			if err := onPhase(status.Phase); err != nil {
				return "", err
			}
		}
		switch phase := status.GetPhase(); phase {
		case relmoor.Completed:
			// A terminal inference publishes its display, usage and Completed together.
			// A display from an earlier tool-bearing epoch is not the durable final.
			if strings.TrimSpace(final) == "" || finalSequence+2 != e.Sequence || usageSequence+1 != e.Sequence {
				return "", errors.New("Completed without a matching durable final")
			}
			return final, nil
		case relmoor.Failed, relmoor.Canceled, relmoor.Ambiguous:
			return "", fmt.Errorf("execution ended with %s, not Completed", phase)
		}
	}
}

// The gate serializes prompts and keeps background previews out of approval UI.
// No keyboard reader survives ask: cancellation wakes the same poll that reads input.
type operator struct {
	fd   int
	gate chan struct{}
}

func openOperator() (*operator, error) {
	fd, err := unix.Open("/dev/tty", unix.O_RDWR|unix.O_NOCTTY|unix.O_CLOEXEC|unix.O_NONBLOCK, 0)
	if err != nil {
		return nil, errors.New("live acceptance requires the operator's controlling terminal")
	}
	attrs, ttyErr := unix.IoctlGetTermios(fd, unix.TCGETS)
	foreground, fgErr := unix.IoctlGetInt(fd, unix.TIOCGPGRP)
	if ttyErr != nil || fgErr != nil || attrs.Lflag&unix.ICANON == 0 || foreground != unix.Getpgrp() {
		_ = unix.Close(fd)
		return nil, errors.New("live acceptance requires a foreground terminal in canonical mode")
	}
	return &operator{fd, make(chan struct{}, 1)}, nil
}

type terminalIO struct {
	ctx      context.Context
	fd, wake int
}

func (o *operator) use(ctx context.Context, work func(terminalIO) error) error {
	select {
	case o.gate <- struct{}{}:
		defer func() { <-o.gate }()
	case <-ctx.Done():
		return ctx.Err()
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	var wake [2]int
	if err := unix.Pipe2(wake[:], unix.O_CLOEXEC|unix.O_NONBLOCK); err != nil {
		return err
	}
	done := make(chan struct{})
	stop := context.AfterFunc(ctx, func() {
		defer close(done)
		for {
			if _, err := unix.Write(wake[1], []byte{1}); err != unix.EINTR {
				return
			}
		}
	})
	defer func() {
		if !stop() {
			<-done
		}
		_ = unix.Close(wake[0])
		_ = unix.Close(wake[1])
	}()
	return work(terminalIO{ctx, o.fd, wake[0]})
}

func (t terminalIO) ready(events int16) error {
	fds := []unix.PollFd{{Fd: int32(t.fd), Events: events}, {Fd: int32(t.wake), Events: unix.POLLIN}}
	for {
		if err := t.ctx.Err(); err != nil {
			return err
		}
		if _, err := unix.Poll(fds, -1); err != nil {
			if err == unix.EINTR {
				continue
			}
			return err
		}
		if err := t.ctx.Err(); err != nil {
			return err
		}
		if fds[0].Revents&(unix.POLLHUP|unix.POLLERR|unix.POLLNVAL) != 0 {
			return io.EOF
		}
		if fds[0].Revents&events != 0 {
			return nil
		}
	}
}

func (t terminalIO) write(text string) error {
	data := []byte(text)
	for len(data) > 0 {
		if err := t.ready(unix.POLLOUT); err != nil {
			return err
		}
		n, err := unix.Write(t.fd, data)
		if err == unix.EINTR || err == unix.EAGAIN {
			continue
		}
		if err != nil {
			return err
		}
		data = data[n:]
	}
	return nil
}

func (t terminalIO) readLine() (string, error) {
	var buf [4096]byte // Linux canonical input cannot return more than one line of this size.
	for {
		if err := t.ready(unix.POLLIN); err != nil {
			return "", err
		}
		n, err := unix.Read(t.fd, buf[:])
		if err == unix.EINTR || err == unix.EAGAIN {
			continue
		}
		if err != nil {
			return "", err
		}
		if n == 0 || buf[n-1] != '\n' {
			return "", io.EOF // Ctrl-D, even after a partial answer, is not consent.
		}
		return string(buf[:n-1]), t.ctx.Err()
	}
}

func (o *operator) show(ctx context.Context, text string) error {
	return o.use(ctx, func(t terminalIO) error { return t.write(text) })
}

func (o *operator) ask(ctx context.Context, details, question string) (line string, err error) {
	err = o.use(ctx, func(t terminalIO) error {
		if err := t.write(details); err != nil {
			return err
		}
		if err := unix.IoctlSetInt(o.fd, unix.TCFLSH, unix.TCIFLUSH); err != nil {
			return err
		}
		if err := t.write(question); err != nil {
			return err
		}
		line, err = t.readLine()
		return err
	})
	return line, err
}

func (o *operator) approve(ctx context.Context, call relmoor.Invocation) bool {
	if ctx.Err() != nil {
		return false
	}
	var args struct {
		Path    string      `json:"path"`
		Timeout json.Number `json:"timeout_seconds"`
	}
	if json.Unmarshal(call.Arguments, &args) != nil {
		return false
	}
	target, timeout := args.Path, "no tool-specific timeout (cancelable)"
	if call.Primitive.Action == "run_shell" {
		target, timeout = "/workspace (delegated sandbox)", args.Timeout.String()+" seconds"
	} else if target == "" {
		target = "."
	}
	a := call.Attempt
	details := fmt.Sprintf("\nTOOL REVIEW\nPrimitive: %+q version %d\nTarget: %+q\nArguments: %+q\nTimeout: %s\nSession: %s; execution: %d; operation: %d; attempt: %d; generation: %d; nonce: %s\n",
		call.Primitive.Action, call.Primitive.Version, target, call.Arguments, timeout, uuid(a.Session), a.Execution, a.Operation, a.Attempt, a.Generation, uuid(a.Nonce))
	yes := "yes " + relmoor.NewID().String()[:12]
	line, err := o.ask(ctx, details, "Type "+yes+" to approve only this attempt; anything else denies: ")
	return err == nil && line == yes && ctx.Err() == nil
}

func (o *operator) preview(p relmoor.Preview) {
	select {
	case o.gate <- struct{}{}:
		defer func() { <-o.gate }()
	default:
		return
	}
	// Preview is lossy; do not delay a review on terminal backpressure.
	_, _ = unix.Write(o.fd, fmt.Appendf(nil, "\nSpeculative preview (epoch %d, gap=%t): %+q\n", p.Epoch, p.Gap, p.Text))
}
