package relmoor

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"testing"

	pb "github.com/Ryan-Kilgore/relmoor/sdk/go/internal/wirepb"
)

func TestJoinVectors(t *testing.T) {
	var vectors struct {
		Joins []struct {
			Name  string
			Input struct {
				Session        string `json:"session_id"`
				Execution      uint64 `json:"execution_id"`
				Operation      uint64 `json:"operation_id"`
				Attempt        uint64 `json:"attempt_id"`
				Generation     uint64
				Nonce          string
				Owner          string `json:"owner_id"`
				Workspace      string `json:"workspace_id"`
				Binding        string `json:"runner_binding_id"`
				BindingVersion uint64 `json:"runner_binding_version"`
				Runner         string `json:"runner_id"`
				Incarnation    uint64 `json:"runner_incarnation"`
				Observer       string `json:"observer_id"`
				KeyVersion     uint64 `json:"observer_key_version"`
				Primitive      Primitive
				Arguments      string  `json:"arguments_json"`
				Snapshot       *string `json:"snapshot_text"`
				Chunks         []struct {
					Sequence uint32
					Channel  byte
					Data     string `json:"data_hex"`
				}
				Outcome       Outcome
				ExitCode      *int32 `json:"exit_code"`
				Signal        *uint32
				FinalSequence uint32 `json:"final_sequence"`
				Truncated     bool
				Detail        string
			}
			Statement string `json:"statement_hex"`
			Key       string `json:"public_key_hex"`
			Signature string `json:"signature_hex"`
			Chunk     string `json:"chunk_sha256_hex"`
		}
	}
	data, err := os.ReadFile("../../proto/vectors.json")
	if err != nil {
		t.Fatal(err)
	}
	if err = json.Unmarshal(data, &vectors); err != nil {
		t.Fatal(err)
	}
	for _, v := range vectors.Joins {
		t.Run(v.Name, func(t *testing.T) {
			unhex := func(s string) []byte {
				b, err := hex.DecodeString(s)
				if err != nil {
					t.Fatal(err)
				}
				return b
			}
			parseID := func(s string) ID { return ID(unhex(s)) }
			i := v.Input
			runner := runnerState{
				identity: RunnerIdentity{parseID(i.Owner), parseID(i.Workspace), parseID(i.Runner), parseID(i.Observer), i.Incarnation, i.KeyVersion},
				binding:  parseID(i.Binding), bindingVersion: i.BindingVersion,
			}
			invocation := Invocation{
				Attempt:   Attempt{parseID(i.Session), i.Execution, i.Operation, i.Attempt, i.Generation, parseID(i.Nonce)},
				Primitive: i.Primitive, Arguments: []byte(i.Arguments), ArgumentsSHA256: sha256.Sum256([]byte(i.Arguments)),
			}
			if i.Snapshot != nil {
				snapshot := sha256.Sum256([]byte(*i.Snapshot))
				invocation.SnapshotSHA256 = &snapshot
			}
			chunks := make([]outputChunk, 0, len(i.Chunks))
			for _, c := range i.Chunks {
				chunks = append(chunks, outputChunk{c.Channel, c.Sequence, unhex(c.Data)})
			}
			digest, err := hashChunks(chunks, maxOutput)
			if err != nil || !bytes.Equal(digest[:], unhex(v.Chunk)) {
				t.Fatal("chunk digest differs", err)
			}
			statement := runner.join(invocation, digest, &pb.Disposition{Outcome: i.Outcome, ExitCode: i.ExitCode, Signal: i.Signal, FinalSequence: i.FinalSequence, Truncated: i.Truncated, Detail: i.Detail})
			if !bytes.Equal(statement, unhex(v.Statement)) || !ed25519.Verify(unhex(v.Key), statement, unhex(v.Signature)) {
				t.Fatal("signed statement differs")
			}
		})
	}
}
