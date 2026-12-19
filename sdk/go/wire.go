package relmoor

import (
	"bytes"
	"crypto/rand"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"io"

	"google.golang.org/protobuf/proto"
)

type ID [16]byte
type RequestID = ID

func NewID() (id ID)         { _, _ = rand.Read(id[:]); return }
func (id ID) String() string { return hex.EncodeToString(id[:]) }
func ParseID(s string) (ID, error) {
	var id ID
	if len(s) == 36 && s[8] == '-' && s[13] == '-' && s[18] == '-' && s[23] == '-' {
		s = s[:8] + s[9:13] + s[14:18] + s[19:23] + s[24:]
	}
	if len(s) != hex.EncodedLen(len(id)) {
		return ID{}, errors.New("invalid ID")
	}
	if _, err := hex.Decode(id[:], []byte(s)); err != nil || id == (ID{}) {
		return ID{}, errors.New("invalid ID")
	}
	return id, nil
}

const maxFrame = 1048576
const maxControl = 8192
const maxOutput = 131072
const maxCoordinate = 1<<63 - 1

var ErrProtocol = errors.New("HARNESS-LANES protocol error")
var ErrUnavailable = errors.New("association or stream unavailable")
var ErrClosed = errors.New("SDK closed")

func frame(r io.Reader, limit int) ([]byte, error) {
	var header [4]byte
	if _, err := io.ReadFull(r, header[:]); err != nil {
		if err == io.ErrUnexpectedEOF {
			return nil, fmt.Errorf("%w: truncated record header", ErrProtocol)
		}
		return nil, err
	}
	n := binary.BigEndian.Uint32(header[:])
	if n == 0 || n > uint32(limit) {
		return nil, fmt.Errorf("%w: invalid record size %d", ErrProtocol, n)
	}
	data := make([]byte, n)
	_, err := io.ReadFull(r, data)
	if err == io.EOF || err == io.ErrUnexpectedEOF {
		return nil, fmt.Errorf("%w: truncated record body", ErrProtocol)
	}
	return data, err
}
func send(w io.Writer, data []byte, limit int) error {
	if len(data) == 0 || len(data) > limit {
		return fmt.Errorf("%w: invalid output record size", ErrProtocol)
	}
	var header [4]byte
	binary.BigEndian.PutUint32(header[:], uint32(len(data)))
	if n, err := w.Write(header[:]); err != nil {
		return err
	} else if n != len(header) {
		return io.ErrShortWrite
	}
	n, err := w.Write(data)
	if err == nil && n != len(data) {
		return io.ErrShortWrite
	}
	return err
}
func child(op byte, id ID, msg proto.Message) ([]byte, error) {
	if id == (ID{}) {
		return nil, errors.New("zero request ID")
	}
	return proto.MarshalOptions{Deterministic: true}.MarshalAppend(append([]byte{op}, id[:]...), msg)
}
func decode(b []byte, msg proto.Message) error {
	if err := (proto.UnmarshalOptions{RecursionLimit: 32}).Unmarshal(b, msg); err != nil {
		return fmt.Errorf("%w: %v", ErrProtocol, err)
	}
	return nil
}
func match(b []byte, op byte, id ID, msg proto.Message) error {
	if len(b) < 17 || !bytes.Equal(b[1:17], id[:]) {
		return ErrProtocol
	}
	if b[0] == replyFailure {
		return decodeFailure(b[17:])
	}
	if b[0] != op {
		return ErrProtocol
	}
	return decode(b[17:], msg)
}
