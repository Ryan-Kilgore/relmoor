package workspace

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math/big"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/Ryan-Kilgore/relmoor/sdk/go"
)

type ShellExecutor interface {
	Run(ctx context.Context, root, command string, stdout, stderr io.Writer) relmoor.Result
}
type Config struct {
	Root           string
	Shell          ShellExecutor
	Snapshots      SnapshotSource
	MaxEntries     int
	MaxSearchBytes int64
}
type Workspace struct {
	cfg  Config
	root *os.Root
}

func Open(cfg Config) (*Workspace, error) {
	if cfg.Root == "" {
		return nil, errors.New("workspace root is required")
	}
	rootPath, err := filepath.Abs(cfg.Root)
	if err != nil {
		return nil, err
	}
	cfg.Root, err = filepath.EvalSymlinks(rootPath)
	if err != nil {
		return nil, err
	}
	if cfg.MaxEntries <= 0 {
		cfg.MaxEntries = 10000
	}
	if cfg.MaxSearchBytes <= 0 {
		cfg.MaxSearchBytes = 64 << 20
	}
	root, err := os.OpenRoot(cfg.Root)
	if err != nil {
		return nil, err
	}
	return &Workspace{cfg, root}, nil
}
func (w *Workspace) Close() error { return w.root.Close() }

type arguments struct {
	path, needle, content, old, new, command string
	offset, limit, timeout                   int64
}

func (w *Workspace) Handlers() map[relmoor.Primitive]relmoor.Handler {
	handlers := make(map[relmoor.Primitive]relmoor.Handler)
	for _, action := range []string{"read_file", "list_files", "search", "write_file", "replace_text", "run_shell"} {
		if action == "run_shell" && w.cfg.Shell == nil {
			continue
		}
		handlers[relmoor.Primitive{Action: action, Version: 1}] = relmoor.Handler{
			Validate: func(i relmoor.Invocation) error { _, err := w.parse(action, i); return err },
			Execute: func(ctx context.Context, i relmoor.Invocation, stdout, stderr io.Writer) relmoor.Result {
				args, err := w.parse(action, i)
				if err != nil {
					return failed(err)
				}
				if i.SnapshotSHA256 != nil {
					snapshot, err := w.openSnapshot(ctx, *i.SnapshotSHA256)
					if err != nil {
						return relmoor.Result{Outcome: relmoor.ToolAmbiguous, Detail: "Snapshot could not be verified."}
					}
					if err = snapshot.run(ctx, action, args, stdout, w.cfg.MaxSearchBytes); err != nil {
						return failed(err)
					}
					return relmoor.Result{Outcome: relmoor.Succeeded}
				}
				if action == "run_shell" {
					shellCtx, cancel := shellTimeout(ctx, args.timeout)
					defer cancel()
					return w.cfg.Shell.Run(shellCtx, w.cfg.Root, args.command, stdout, stderr)
				}
				if err = w.execute(ctx, action, args, stdout); err != nil {
					return failed(err)
				}
				return relmoor.Result{Outcome: relmoor.Succeeded}
			},
		}
	}
	return handlers
}

var errUnconfirmedWrite = errors.New("workspace write durability is unresolved")

func failed(err error) relmoor.Result {
	if errors.Is(err, errUnconfirmedWrite) {
		return relmoor.Result{Outcome: relmoor.ToolAmbiguous, Detail: err.Error()}
	}
	if errors.Is(err, context.Canceled) {
		return relmoor.Result{Outcome: relmoor.ToolCanceled}
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return relmoor.Result{Outcome: relmoor.TimedOut}
	}
	detail := strings.ToValidUTF8(err.Error(), "�")
	detail = strings.ReplaceAll(detail, "\x00", "")
	if len(detail) > 4096 {
		end := 4096
		for !utf8.RuneStart(detail[end]) {
			end--
		}
		detail = detail[:end]
	}
	return relmoor.Result{Outcome: relmoor.ToolFailed, Detail: detail}
}

func (w *Workspace) parse(action string, i relmoor.Invocation) (args arguments, err error) {
	if i.SnapshotSHA256 != nil && (w.cfg.Snapshots == nil || (action != "read_file" && action != "list_files" && action != "search")) {
		return args, errors.New("workspace handler cannot verify or operate on this snapshot")
	}
	d := json.NewDecoder(bytes.NewReader(i.Arguments))
	d.UseNumber()
	fields := map[string]any{}
	if err = d.Decode(&fields); err != nil {
		return args, err
	}
	str := func(name string, minLength, maxLength int) string {
		v, ok := fields[name].(string)
		delete(fields, name)
		if !ok || len(v) < minLength || len(v) > maxLength {
			err = fmt.Errorf("invalid %s", name)
		}
		return v
	}
	integer := func(name string, lo, hi int64) int64 {
		token, ok := fields[name].(json.Number)
		delete(fields, name)
		n, valid := workspaceInteger(token)
		if !ok || !valid || n < lo || n > hi {
			err = fmt.Errorf("invalid %s", name)
		}
		return n
	}
	if action == "run_shell" {
		args.command = str("command", 1, 16384)
		args.timeout = integer("timeout_seconds", 1, 120)
	} else {
		directory := action == "list_files" || action == "search"
		args.path = str("path", 0, 4096)
		if args.path == "" && directory {
			args.path = "."
		}
		if !filepath.IsLocal(args.path) || strings.Contains(args.path, "\\") {
			return args, errors.New("path must be workspace-relative")
		}
		for part := range strings.SplitSeq(args.path, "/") {
			if part == ".." {
				return args, errors.New("parent path is forbidden")
			}
		}
		switch action {
		case "read_file":
			args.offset = integer("offset", 0, 4294967295)
			args.limit = integer("limit", 1, 131072)
		case "search":
			args.needle = str("needle", 1, 4096)
		case "write_file":
			args.content = str("content", 0, 98304)
		case "replace_text":
			args.old, args.new = str("old_content", 1, 98304), str("new_content", 0, 98304)
			if len(args.old)+len(args.new) > 98304 {
				return args, errors.New("replacement exceeds catalog limit")
			}
		}
	}
	if len(fields) != 0 {
		return args, errors.New("unexpected tool arguments")
	}
	return args, err
}

func workspaceInteger(token json.Number) (int64, bool) {
	if len(token) > 1024 {
		return 0, false
	}
	s := string(token)
	if i := strings.IndexAny(s, "eE"); i >= 0 {
		exp, err := strconv.ParseInt(s[i+1:], 10, 64)
		if err != nil {
			return 0, false
		}
		// A nonzero mantissa of i bytes cannot absorb more than i decimal
		// shifts, and an int64 has at most 19 decimal digits.
		if exp < -int64(i) || exp > int64(i)+19 {
			return 0, strings.Trim(s[:i], "-.0") == ""
		}
	}
	value, ok := new(big.Rat).SetString(s)
	if !ok || !value.IsInt() || !value.Num().IsInt64() {
		return 0, false
	}
	return value.Num().Int64(), true
}

func (w *Workspace) execute(ctx context.Context, action string, a arguments, out io.Writer) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	switch action {
	case "read_file":
		f, err := openRegular(w.root, a.path)
		if err != nil {
			return err
		}
		defer f.Close()
		_, err = io.Copy(out, io.NewSectionReader(f, a.offset, a.limit))
		return err
	case "list_files":
		f, err := openFile(w.root, a.path)
		if err != nil {
			return err
		}
		defer f.Close()
		entries, err := f.ReadDir(w.cfg.MaxEntries + 1)
		if err != nil && err != io.EOF {
			return err
		}
		if len(entries) > w.cfg.MaxEntries {
			return errors.New("workspace listing limit reached")
		}
		for _, entry := range entries {
			if err = ctx.Err(); err != nil {
				return err
			}
			if _, err = fmt.Fprintf(out, "%q\n", entry.Name()); err != nil {
				return err
			}
		}
		return nil
	case "search":
		return w.search(ctx, a, out)
	case "write_file":
		return w.write(ctx, a.path, []byte(a.content))
	case "replace_text":
		f, err := openRegular(w.root, a.path)
		if err != nil {
			return err
		}
		data, err := io.ReadAll(io.LimitReader(f, 1<<20+1))
		_ = f.Close()
		if err != nil {
			return err
		}
		if len(data) > 1<<20 || !utf8.Valid(data) {
			return errors.New("expected one exact match in a bounded UTF-8 file")
		}
		old := []byte(a.old)
		at := bytes.Index(data, old)
		if at < 0 || at != bytes.LastIndex(data, old) {
			return errors.New("expected one exact match in a bounded UTF-8 file")
		}
		replacement := make([]byte, 0, len(data)-len(old)+len(a.new))
		replacement = append(replacement, data[:at]...)
		replacement = append(replacement, a.new...)
		replacement = append(replacement, data[at+len(old):]...)
		return w.write(ctx, a.path, replacement)
	}
	return errors.New("unknown workspace action")
}

func (w *Workspace) search(ctx context.Context, a arguments, out io.Writer) error {
	count := 0
	budget := w.cfg.MaxSearchBytes
	// Read one directory batch at a time so a huge directory cannot allocate
	// before the entry limit is checked.
	pending := []string{a.path}
	for len(pending) > 0 {
		if err := ctx.Err(); err != nil {
			return err
		}
		name := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		count++
		if count > w.cfg.MaxEntries {
			return errors.New("workspace search entry limit reached")
		}
		info, err := w.root.Lstat(name)
		if err != nil {
			return err
		}
		if info.IsDir() {
			dir, err := openFile(w.root, name)
			if err != nil {
				return err
			}
			entries, err := dir.ReadDir(w.cfg.MaxEntries - count - len(pending) + 1)
			_ = dir.Close()
			if err != nil && err != io.EOF {
				return err
			}
			if len(entries) > w.cfg.MaxEntries-count-len(pending) {
				return errors.New("workspace search entry limit reached")
			}
			for _, entry := range entries {
				pending = append(pending, filepath.Join(name, entry.Name()))
			}
			continue
		}
		if !info.Mode().IsRegular() {
			continue
		}
		f, err := openRegular(w.root, name)
		if err != nil {
			return err
		}
		data, err := io.ReadAll(io.LimitReader(f, min(budget, 1<<20)+1))
		_ = f.Close()
		if err != nil {
			return err
		}
		budget -= int64(len(data))
		if budget < 0 {
			return errors.New("workspace search byte limit reached")
		}
		if len(data) > 1<<20 || !utf8.Valid(data) || bytes.IndexByte(data, 0) >= 0 {
			continue
		}
		if err = writeMatches(out, name, data, a.needle); err != nil {
			return err
		}
	}
	return nil
}
func writeMatches(out io.Writer, name string, data []byte, needle string) error {
	lineNumber := 0
	for line := range bytes.SplitSeq(data, []byte{'\n'}) {
		lineNumber++
		if bytes.Contains(line, []byte(needle)) {
			if _, err := fmt.Fprintf(out, "%q:%d: %s\n", name, lineNumber, line); err != nil {
				return err
			}
		}
	}
	return nil
}

func (w *Workspace) write(ctx context.Context, name string, data []byte) error {
	p := filepath.Join(filepath.Dir(name), ".relmoor-"+relmoor.NewID().String())
	mode := fs.FileMode(0600)
	if info, err := w.root.Lstat(name); err == nil {
		if !info.Mode().IsRegular() {
			return errors.New("write target must be a regular file")
		}
		mode = info.Mode().Perm()
	} else if !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	f, err := w.root.OpenFile(p, os.O_CREATE|os.O_EXCL|os.O_WRONLY, mode)
	if err != nil {
		return err
	}
	defer w.root.Remove(p)
	_, err = f.Write(data)
	if err == nil {
		err = f.Sync()
	}
	closeErr := f.Close()
	if err != nil {
		return err
	}
	if closeErr != nil {
		return closeErr
	}
	if err = ctx.Err(); err != nil {
		return err
	}
	if err = w.root.Rename(p, name); err != nil {
		return err
	}
	dir, err := openFile(w.root, filepath.Dir(name))
	if err != nil {
		return errors.Join(errUnconfirmedWrite, err)
	}
	defer dir.Close()
	if err = dir.Sync(); err != nil {
		return errors.Join(errUnconfirmedWrite, err)
	}
	return nil
}
