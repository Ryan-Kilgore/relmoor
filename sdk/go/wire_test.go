package relmoor

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	pb "github.com/Ryan-Kilgore/relmoor/sdk/go/internal/wirepb"
	"google.golang.org/protobuf/proto"
)

func TestParseID(t *testing.T) {
	const compact = "0123456789abcdef0123456789abcdef"
	for _, input := range []string{compact, "01234567-89ab-cdef-0123-456789abcdef"} {
		id, err := ParseID(input)
		if err != nil || id.String() != compact {
			t.Fatalf("ParseID(%q) = %v, %v", input, id, err)
		}
	}
	for _, input := range []string{compact + "00", compact[:31], strings.Repeat("0", 32)} {
		if id, err := ParseID(input); err == nil || id != (ID{}) {
			t.Fatalf("ParseID(%q) = %v, %v, want invalid ID", input, id, err)
		}
	}
}

func TestIndependentVectors(t *testing.T) {
	var vectors struct {
		Pairing struct {
			Input struct {
				Exporter       string `json:"exporter_hex"`
				Binding        string `json:"binding_id"`
				BindingVersion uint64 `json:"binding_version"`
				Roles          uint32
				Instance       string `json:"instance_id"`
				Capabilities   uint64
				Primitives     []Primitive
			}
			Statement string `json:"statement_hex"`
			Key       string `json:"public_key_hex"`
			Signature string `json:"signature_hex"`
		}
		Arguments []struct {
			Name, Text string
			Valid      bool
			Trailing   int `json:"trailing_spaces"`
		}
	}
	data, err := os.ReadFile("../../proto/vectors.json")
	if err != nil {
		t.Fatal(err)
	}
	if err = json.Unmarshal(data, &vectors); err != nil {
		t.Fatal(err)
	}
	unhex := func(s string) []byte {
		b, e := hex.DecodeString(s)
		if e != nil {
			t.Fatal(e)
		}
		return b
	}
	p := vectors.Pairing.Input
	h := &pb.Hello{BindingId: unhex(p.Binding), BindingVersion: p.BindingVersion, Roles: p.Roles, InstanceId: unhex(p.Instance), Capabilities: p.Capabilities}
	for _, v := range p.Primitives {
		h.Primitives = append(h.Primitives, &pb.Primitive{Action: v.Action, Version: v.Version})
	}
	statement := pairingStatement(unhex(p.Exporter), h)
	if !bytes.Equal(statement, unhex(vectors.Pairing.Statement)) || !ed25519.Verify(unhex(vectors.Pairing.Key), statement, unhex(vectors.Pairing.Signature)) {
		t.Fatal("pairing vectors differ")
	}
	for _, v := range vectors.Arguments {
		t.Run(v.Name, func(t *testing.T) {
			err := validateArguments([]byte(v.Text + strings.Repeat(" ", v.Trailing)))
			if (err == nil) != v.Valid {
				t.Fatalf("valid=%v, got %v", v.Valid, err)
			}
		})
	}
}
func TestJournalPreservesIntentAndResult(t *testing.T) {
	name := filepath.Join(t.TempDir(), "journal.db")
	if j, err := OpenJournal(name); err == nil {
		j.Close()
		t.Fatal("open initialized a missing journal")
	}
	journal, err := InitJournal(name)
	if err != nil {
		t.Fatal(err)
	}
	scope := [32]byte{1}
	if err = journal.scope(scope); err != nil {
		t.Fatal(err)
	}
	i := Invocation{Attempt: Attempt{Session: NewID(), Execution: 1, Operation: 1, Attempt: 1, Generation: 1, Nonce: NewID()}, Arguments: []byte("{ \"a\": 1 }  ")}
	if err = journal.insert(i); err != nil {
		t.Fatal(err)
	}
	other := i
	other.Attempt.Nonce = NewID()
	if err = journal.insert(other); err == nil {
		t.Fatal("changed nonce acquired second permit")
	}
	if err = journal.update(i.Attempt, func(r *journalRecord) error { r.Completion = []byte{1, 0, 255}; return nil }); err != nil {
		t.Fatal(err)
	}
	if err = journal.Close(); err != nil {
		t.Fatal(err)
	}
	journal, err = OpenJournal(name)
	if err != nil {
		t.Fatal(err)
	}
	defer journal.Close()
	if err = journal.scope([32]byte{2}); err == nil {
		t.Fatal("wrong authority opened the journal")
	}
	record, err := journal.load(i.Attempt)
	if err != nil || !bytes.Equal(record.Intent.Arguments, i.Arguments) || !bytes.Equal(record.Completion, []byte{1, 0, 255}) {
		t.Fatalf("saved record changed: %+v %v", record, err)
	}
}

func TestReopenedJournalRequiresExactSettlement(t *testing.T) {
	path := filepath.Join(t.TempDir(), "runner.db")
	j, err := InitJournal(path)
	if err != nil {
		t.Fatal(err)
	}
	p := Primitive{Action: "read_file", Version: 1}
	inv := Invocation{
		Attempt:   Attempt{Session: NewID(), Execution: 1, Operation: 2, Attempt: 3, Generation: 4, Nonce: NewID()},
		Primitive: p, Arguments: []byte("{ \"path\": \"x\" }"),
	}
	inv.ArgumentsSHA256 = sha256.Sum256(inv.Arguments)
	r := runnerState{journal: j, key: ed25519.NewKeyFromSeed(bytes.Repeat([]byte{1}, 32))}
	welcome := &pb.Welcome{
		Primitives: []*pb.Primitive{{Action: p.Action, Version: p.Version}},
		Limits:     &pb.ServerLimits{MaxFrameBytes: maxFrame},
	}
	if err = j.insert(inv); err != nil {
		t.Fatal(err)
	}
	before, err := j.load(inv.Attempt)
	if err != nil || r.verifyEvidence(before, welcome, maxOutput) == nil {
		t.Fatal("intent without result can reconcile")
	}
	chunks := []outputChunk{{Channel: 1, Sequence: 1, Data: []byte{0, 255}}}
	digest, err := hashChunks(chunks, maxOutput)
	if err != nil {
		t.Fatal(err)
	}
	id := NewID()
	d := &pb.Disposition{Outcome: Succeeded, FinalSequence: 1}
	completion, err := proto.Marshal(&pb.ToolCompletion{
		RequestId: id[:], Disposition: d, ChunkSha256: digest[:],
		Signature: ed25519.Sign(r.key, r.join(inv, digest, d)),
	})
	if err != nil {
		t.Fatal(err)
	}
	if err = j.update(inv.Attempt, func(r *journalRecord) error {
		r.Chunks, r.Completion = chunks, completion
		return nil
	}); err != nil {
		t.Fatal(err)
	}
	if err = j.Close(); err != nil {
		t.Fatal(err)
	}
	j, err = OpenJournal(path)
	if err != nil {
		t.Fatal(err)
	}
	defer j.Close()
	r.journal = j
	saved, err := j.load(inv.Attempt)
	if err != nil || !bytes.Equal(saved.Completion, completion) || r.verifyEvidence(saved, welcome, maxOutput) != nil {
		t.Fatalf("reopened evidence differs: %v", err)
	}
	a := inv.Attempt
	ack, err := proto.Marshal(&pb.ToolSettled{Ref: &pb.AttemptRef{
		SessionId: a.Session[:], ExecutionId: a.Execution, OperationId: a.Operation, AttemptId: a.Attempt,
		Generation: a.Generation, Nonce: a.Nonce[:],
	}})
	if err != nil {
		t.Fatal(err)
	}
	r.settled(NewID(), ack)
	if stage, err := j.Stage(a); err != nil || stage != CompletionSaved {
		t.Fatalf("wrong receipt changed stage: %d %v", stage, err)
	}
	r.settled(id, ack)
	if stage, err := j.Stage(a); err != nil || stage != SettlementConfirmed {
		t.Fatalf("matching receipt did not confirm stage: %d %v", stage, err)
	}
}

func TestFramingExactExtent(t *testing.T) {
	var wire bytes.Buffer
	if err := send(&wire, []byte{1, 2, 3}, 3); err != nil {
		t.Fatal(err)
	}
	body, err := frame(&wire, 3)
	if err != nil || !bytes.Equal(body, []byte{1, 2, 3}) || wire.Len() != 0 {
		t.Fatalf("frame: %x %v", body, err)
	}
	for _, record := range [][]byte{{0, 0}, {0, 0, 0, 0}, {0, 0, 0, 4}, {0, 0, 0, 1}} {
		if _, err := frame(bytes.NewReader(record), 3); !errors.Is(err, ErrProtocol) {
			t.Fatalf("invalid frame %x accepted: %v", record, err)
		}
	}
}

func TestPendingJournalScan(t *testing.T) {
	path := filepath.Join(t.TempDir(), "pending.db")
	j, err := InitJournal(path)
	if err != nil {
		t.Fatal(err)
	}
	defer j.Close()
	session := NewID()
	for n := uint64(1); n <= 3; n++ {
		attempt := Attempt{Session: session, Execution: 1, Operation: n, Attempt: 1, Generation: 1, Nonce: NewID()}
		r := journalRecord{Intent: Invocation{Attempt: attempt, Primitive: Primitive{Action: "read_file", Version: 1}}}
		if n <= 2 {
			r.Completion = []byte{1}
			r.Settled = n == 1
		}
		if err := j.insertRecord(r); err != nil {
			t.Fatal(err)
		}
	}
	items, next, err := j.Pending("", 1)
	if err != nil || len(items) != 0 || next == "" {
		t.Fatalf("settled record consumed unbounded scan: %v %q %v", items, next, err)
	}
	items, next, err = j.Pending(next, 1)
	if err != nil || len(items) != 1 || next == "" || items[0].Stage != CompletionSaved {
		t.Fatalf("unconfirmed completion missing: %v %q %v", items, next, err)
	}
	items, next, err = j.Pending(next, 1)
	if err != nil || len(items) != 1 || next != "" || items[0].Stage != IntentSaved {
		t.Fatalf("intent missing: %v %q %v", items, next, err)
	}
	if _, _, err = j.Pending("bad cursor", 1); err == nil {
		t.Fatal("invalid cursor accepted")
	}
}
