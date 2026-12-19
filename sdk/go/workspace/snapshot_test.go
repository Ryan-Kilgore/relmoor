package workspace

import (
	"archive/tar"
	"bytes"
	"context"
	"crypto/sha256"
	"io"
	"strings"
	"testing"

	"github.com/Ryan-Kilgore/relmoor/sdk/go"
)

type snapshotReader []byte

func (s snapshotReader) OpenSnapshot(context.Context, [32]byte) (io.ReadCloser, error) {
	return io.NopCloser(bytes.NewReader(s)), nil
}

func TestVerifiedSnapshot(t *testing.T) {
	makeArchive := func(names ...string) []byte {
		t.Helper()
		var data bytes.Buffer
		writer := tar.NewWriter(&data)
		for _, name := range names {
			if err := writer.WriteHeader(&tar.Header{Name: name, Mode: 0600, Size: 8, Typeflag: tar.TypeReg, Format: tar.FormatUSTAR}); err != nil {
				t.Fatal(err)
			}
			if _, err := io.WriteString(writer, "original"); err != nil {
				t.Fatal(err)
			}
		}
		if err := writer.Close(); err != nil {
			t.Fatal(err)
		}
		return data.Bytes()
	}
	raw := makeArchive("src/one.txt", "src/two.txt")
	w, err := Open(Config{Root: t.TempDir(), Snapshots: snapshotReader(raw)})
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	cases := []struct{ action, args, want string }{
		{"read_file", `{"path":"src/one.txt","offset":1,"limit":4}`, "rigi"},
		{"list_files", `{"path":"src"}`, "\"one.txt\"\n\"two.txt\"\n"},
		{"search", `{"path":"src","needle":"orig"}`, "\"src/one.txt\":1: original\n\"src/two.txt\":1: original\n"},
	}
	handlers := w.Handlers()
	digest := sha256.Sum256(raw)
	for _, c := range cases {
		h := handlers[relmoor.Primitive{Action: c.action, Version: 1}]
		i := relmoor.Invocation{Arguments: []byte(c.args), SnapshotSHA256: &digest}
		if err := h.Validate(i); err != nil {
			t.Fatal(err)
		}
		var out strings.Builder
		result := h.Execute(context.Background(), i, &out, io.Discard)
		if result.Outcome != relmoor.Succeeded || out.String() != c.want {
			t.Fatalf("%s: %+v %q", c.action, result, out.String())
		}
	}
	write := handlers[relmoor.Primitive{Action: "write_file", Version: 1}]
	if err = write.Validate(relmoor.Invocation{SnapshotSHA256: &digest, Arguments: []byte(`{"path":"src/one.txt","content":"new"}`)}); err == nil {
		t.Fatal("snapshot grants a mutable target")
	}
	digest[0] ^= 1
	h := handlers[relmoor.Primitive{Action: "read_file", Version: 1}]
	if r := h.Execute(context.Background(), relmoor.Invocation{SnapshotSHA256: &digest, Arguments: []byte(cases[0].args)}, io.Discard, io.Discard); r.Outcome != relmoor.ToolAmbiguous {
		t.Fatalf("bad digest caused a report: %+v", r)
	}
	for _, b := range [][]byte{makeArchive("../escape"), makeArchive("/escape"), makeArchive("duplicate", "duplicate"), makeArchive("node", "node/child"), raw[:512]} {
		if _, err := indexSnapshot(context.Background(), b, 100); err == nil {
			t.Fatal("invalid archive accepted")
		}
	}
	t.Run("links", func(t *testing.T) {
		var data bytes.Buffer
		writer := tar.NewWriter(&data)
		if err := writer.WriteHeader(&tar.Header{Name: "link", Typeflag: tar.TypeSymlink, Linkname: "/etc/passwd", Mode: 0600, Format: tar.FormatUSTAR}); err != nil {
			t.Fatal(err)
		}
		if err := writer.Close(); err != nil {
			t.Fatal(err)
		}
		if _, err := indexSnapshot(context.Background(), data.Bytes(), 100); err == nil {
			t.Fatal("symlink accepted")
		}
	})
}
