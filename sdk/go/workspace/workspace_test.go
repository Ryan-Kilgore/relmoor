package workspace

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"testing"

	"github.com/Ryan-Kilgore/relmoor/sdk/go"
)

func TestWorkspaceHandlers(t *testing.T) {
	root := t.TempDir()
	w, err := Open(Config{Root: root})
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	h := w.Handlers()
	if _, ok := h[relmoor.Primitive{Action: "run_shell", Version: 1}]; ok {
		t.Fatal("shell was advertised without an executor")
	}
	call := func(action, args string) (relmoor.Result, []byte, error) {
		handler := h[relmoor.Primitive{Action: action, Version: 1}]
		inv := relmoor.Invocation{Arguments: []byte(args)}
		if err := handler.Validate(inv); err != nil {
			return relmoor.Result{}, nil, err
		}
		var out bytes.Buffer
		result := handler.Execute(context.Background(), inv, &out, io.Discard)
		return result, out.Bytes(), nil
	}
	good := func(action, args string) []byte {
		t.Helper()
		r, data, err := call(action, args)
		if err != nil || r.Outcome != relmoor.Succeeded {
			t.Fatalf("%s: %+v %v", action, r, err)
		}
		return data
	}
	good("write_file", `{"path":"a.txt","content":"alpha bravo\nalphabet"}`)
	good("replace_text", `{"path":"a.txt","old_content":"bravo","new_content":"charlie"}`)
	data := good("read_file", `{"path":"a.txt","offset":6,"limit":7}`)
	if string(data) != "charlie" {
		t.Fatalf("read returned %q", data)
	}
	for _, tc := range []struct{ name, input, old string }{
		{"overlapping ASCII", "aaa", "aa"},
		{"overlapping UTF-8", "界界界", "界界"},
		{"disjoint", "aa-aa", "aa"},
		{"missing", "abc", "aa"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := filepath.Join(root, "match.txt")
			if err := os.WriteFile(path, []byte(tc.input), 0600); err != nil {
				t.Fatal(err)
			}
			r, _, err := call("replace_text", fmt.Sprintf(`{"path":"match.txt","old_content":%q,"new_content":"replacement"}`, tc.old))
			if err != nil || r.Outcome != relmoor.ToolFailed {
				t.Fatalf("replace_text: %+v %v", r, err)
			}
			if got, err := os.ReadFile(path); err != nil || string(got) != tc.input {
				t.Fatalf("workspace changed after rejection: %q %v", got, err)
			}
			if err := os.Remove(path); err != nil {
				t.Fatal(err)
			}
		})
	}
	if data = good("read_file", `{"path":"a.txt","offset":60e-1,"limit":7.0}`); string(data) != "charlie" {
		t.Fatalf("read with exact decimal integers returned %q", data)
	}
	if _, _, err = call("read_file", `{"path":"a.txt","offset":6.5,"limit":7}`); err == nil {
		t.Fatal("fractional offset accepted")
	}
	if data = good("search", `{"path":".","needle":"charlie"}`); !bytes.Contains(data, []byte("alpha charlie")) {
		t.Fatalf("search returned %q", data)
	}
	if data = good("list_files", `{"path":"."}`); string(data) != "\"a.txt\"\n" {
		t.Fatalf("list returned %q", data)
	}
	if _, _, err = call("read_file", `{"path":"../outside","offset":0,"limit":5}`); err == nil {
		t.Fatal("parent traversal accepted")
	}
	outside := filepath.Join(t.TempDir(), "secret")
	if err = os.WriteFile(outside, []byte("secret"), 0600); err != nil {
		t.Fatal(err)
	}
	if err = os.Symlink(outside, filepath.Join(root, "outside")); err == nil {
		r, _, err := call("read_file", fmt.Sprintf(`{"path":"%s","offset":0,"limit":6}`, "outside"))
		if err != nil || r.Outcome == relmoor.Succeeded {
			t.Fatal("external symlink was readable")
		}
	}
}
