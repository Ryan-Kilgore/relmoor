package workspace

import (
	"archive/tar"
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"path"
	"sort"
	"strings"
	"unicode/utf8"
)

// SnapshotSource opens the exact uncompressed tar archive for a digest. Supply a
// source scoped to the workspace the runner is configured to serve.
type SnapshotSource interface {
	OpenSnapshot(context.Context, [32]byte) (io.ReadCloser, error)
}

const maxSnapshotBytes = 16 << 20

type snapshot struct {
	files map[string][]byte
	dirs  map[string]bool
	paths []string
}

func (w *Workspace) openSnapshot(ctx context.Context, digest [32]byte) (snapshot, error) {
	reader, err := w.cfg.Snapshots.OpenSnapshot(ctx, digest)
	if err != nil {
		return snapshot{}, err
	}
	defer reader.Close()
	raw, err := io.ReadAll(io.LimitReader(reader, maxSnapshotBytes+1))
	if err != nil {
		return snapshot{}, err
	}
	if len(raw) > maxSnapshotBytes || sha256.Sum256(raw) != digest {
		return snapshot{}, errors.New("invalid snapshot size or digest")
	}
	if err = ctx.Err(); err != nil {
		return snapshot{}, err
	}
	return indexSnapshot(ctx, raw, w.cfg.MaxEntries)
}

func indexSnapshot(ctx context.Context, raw []byte, limit int) (snapshot, error) {
	invalid := errors.New("invalid or oversized snapshot archive")
	tree := snapshot{files: make(map[string][]byte), dirs: map[string]bool{".": true}}
	input := bytes.NewReader(raw)
	entries := tar.NewReader(input)
	for {
		if err := ctx.Err(); err != nil {
			return snapshot{}, err
		}
		boundary := (len(raw) - input.Len() + 511) &^ 511
		h, err := entries.Next()
		if err == io.EOF {
			if len(raw)-boundary < 1024 {
				return snapshot{}, invalid
			}
			for _, b := range raw[boundary:] {
				if b != 0 {
					return snapshot{}, invalid
				}
			}
			break
		}
		if err != nil {
			return snapshot{}, err
		}
		name := h.Name
		if h.Typeflag == tar.TypeDir {
			name = strings.TrimSuffix(name, "/")
		}
		if (h.Format != tar.FormatUSTAR && h.Format != tar.FormatPAX) || !fs.ValidPath(name) ||
			name == "." || len(name) > 4096 || strings.ContainsAny(name, "\\:\x00") ||
			len(h.PAXRecords) != 0 {
			return snapshot{}, invalid
		}
		_, fileExists := tree.files[name]
		directory, dirExists := tree.dirs[name]
		if fileExists || directory || (dirExists && h.Typeflag != tar.TypeDir) {
			return snapshot{}, invalid
		}
		for parent := path.Dir(name); parent != "."; parent = path.Dir(parent) {
			if _, ok := tree.files[parent]; ok {
				return snapshot{}, invalid
			}
			if _, ok := tree.dirs[parent]; ok {
				break
			}
			tree.dirs[parent] = false
			if len(tree.dirs)+len(tree.files) > limit+1 {
				return snapshot{}, invalid
			}
		}
		switch h.Typeflag {
		case tar.TypeDir:
			if h.Size != 0 {
				return snapshot{}, invalid
			}
			tree.dirs[name] = true
		case tar.TypeReg:
			start := len(raw) - input.Len()
			if h.Size < 0 || h.Size > int64(len(raw)-start) {
				return snapshot{}, invalid
			}
			tree.files[name] = raw[start : start+int(h.Size)]
			tree.paths = append(tree.paths, name)
			if _, err := io.CopyN(io.Discard, entries, h.Size); err != nil {
				return snapshot{}, err
			}
		default:
			return snapshot{}, invalid
		}
		if len(tree.dirs)+len(tree.files) > limit+1 {
			return snapshot{}, invalid
		}
	}
	// A tar terminator may be followed by padding, which must be all zero.
	for _, b := range raw[len(raw)-input.Len():] {
		if b != 0 {
			return snapshot{}, invalid
		}
	}
	sort.Strings(tree.paths)
	return tree, nil
}

func (s snapshot) run(ctx context.Context, action string, a arguments, out io.Writer, budget int64) error {
	name := path.Clean(a.path)
	switch action {
	case "read_file":
		data, ok := s.files[name]
		if !ok {
			return fs.ErrNotExist
		}
		begin := min(a.offset, int64(len(data)))
		_, err := out.Write(data[begin:min(begin+a.limit, int64(len(data)))])
		return err
	case "list_files":
		if _, ok := s.dirs[name]; !ok {
			return fs.ErrNotExist
		}
		children := make([]string, 0)
		for p := range s.dirs {
			if p != "." && path.Dir(p) == name {
				children = append(children, path.Base(p))
			}
		}
		for _, p := range s.paths {
			if path.Dir(p) == name {
				children = append(children, path.Base(p))
			}
		}
		sort.Strings(children)
		for _, p := range children {
			if err := ctx.Err(); err != nil {
				return err
			}
			if _, err := fmt.Fprintf(out, "%q\n", p); err != nil {
				return err
			}
		}
		return nil
	case "search":
		_, file := s.files[name]
		_, dir := s.dirs[name]
		if !file && !dir {
			return fs.ErrNotExist
		}
		for _, p := range s.paths {
			if err := ctx.Err(); err != nil {
				return err
			}
			if name != "." && p != name && !strings.HasPrefix(p, name+"/") {
				continue
			}
			data := s.files[p]
			budget -= int64(len(data))
			if budget < 0 {
				return errors.New("workspace search byte limit reached")
			}
			if len(data) > 1<<20 || !utf8.Valid(data) || bytes.IndexByte(data, 0) >= 0 {
				continue
			}
			if err := writeMatches(out, p, data, a.needle); err != nil {
				return err
			}
		}
		return nil
	}
	return errors.New("snapshot action is not supported")
}
