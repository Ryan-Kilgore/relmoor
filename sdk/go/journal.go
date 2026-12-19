package relmoor

import (
	"bytes"
	"crypto/sha256"
	"encoding/base64"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"time"

	"go.etcd.io/bbolt"
)

type Journal struct{ db *bbolt.DB }
type journalRecord struct {
	Intent     Invocation
	Chunks     []outputChunk
	Completion []byte
	Settled    bool
}

var metaBucket = []byte("meta")
var attemptsBucket = []byte("attempts")
var versionKey = []byte("version")
var scopeKey = []byte("scope")

// InitJournal creates a new journal. Keep this file across runner restarts.
func InitJournal(path string) (*Journal, error) {
	options := &bbolt.Options{Timeout: time.Second, OpenFile: func(name string, flags int, mode os.FileMode) (*os.File, error) {
		return os.OpenFile(name, flags|os.O_CREATE|os.O_EXCL, mode)
	}}
	db, err := bbolt.Open(path, 0600, options)
	if err != nil {
		return nil, err
	}
	err = db.Update(func(tx *bbolt.Tx) error {
		b, e := tx.CreateBucket(metaBucket)
		if e != nil {
			return e
		}
		if e = b.Put(versionKey, []byte{1}); e != nil {
			return e
		}
		_, e = tx.CreateBucket(attemptsBucket)
		return e
	})
	if err == nil {
		var parent *os.File
		parent, err = os.Open(filepath.Dir(path))
		if err == nil {
			err = parent.Sync()
			_ = parent.Close()
		}
	}
	if err != nil {
		_ = db.Close()
		return nil, err
	}
	return &Journal{db}, nil
}
func OpenJournal(path string) (*Journal, error) {
	db, err := bbolt.Open(path, 0600, &bbolt.Options{Timeout: time.Second, OpenFile: func(name string, flags int, _ os.FileMode) (*os.File, error) {
		info, e := os.Lstat(name)
		if e != nil {
			return nil, e
		}
		if !info.Mode().IsRegular() || info.Mode().Perm()&0077 != 0 || info.Size() == 0 {
			return nil, errors.New("journal must be a private regular file")
		}
		return os.OpenFile(name, flags & ^os.O_CREATE, 0600)
	}})
	if err != nil {
		return nil, err
	}
	err = db.View(func(tx *bbolt.Tx) error {
		b := tx.Bucket(metaBucket)
		if b == nil || !bytes.Equal(b.Get(versionKey), []byte{1}) || tx.Bucket(attemptsBucket) == nil {
			return errors.New("unrecognized journal")
		}
		return nil
	})
	if err != nil {
		_ = db.Close()
		return nil, err
	}
	return &Journal{db}, nil
}
func (j *Journal) Close() error { return j.db.Close() }
func (j *Journal) scope(scope [32]byte) error {
	return j.db.Update(func(tx *bbolt.Tx) error {
		b := tx.Bucket(metaBucket)
		actual := b.Get(scopeKey)
		if actual == nil {
			return b.Put(scopeKey, scope[:])
		}
		if !bytes.Equal(actual, scope[:]) {
			return errors.New("journal belongs to another authority")
		}
		return nil
	})
}
func saveRecord(b *bbolt.Bucket, key []byte, r journalRecord) error {
	data, err := json.Marshal(r)
	if err != nil {
		return err
	}
	digest := sha256.Sum256(data)
	return b.Put(key, append(digest[:], data...))
}
func loadRecord(raw []byte) (journalRecord, error) {
	var record journalRecord
	if len(raw) < 32 {
		return record, errors.New("missing journal record")
	}
	digest := sha256.Sum256(raw[32:])
	if !bytes.Equal(digest[:], raw[:32]) {
		return record, errors.New("journal checksum mismatch")
	}
	err := json.Unmarshal(raw[32:], &record)
	return record, err
}
func (j *Journal) insert(intent Invocation) error {
	return j.insertRecord(journalRecord{Intent: intent})
}

func (j *Journal) insertRecord(record journalRecord) error {
	return j.db.Update(func(tx *bbolt.Tx) error {
		b := tx.Bucket(attemptsBucket)
		key := record.Intent.Attempt.key()
		if b.Get(key) != nil {
			return errors.New("attempt already journaled")
		}
		return saveRecord(b, key, record)
	})
}
func (j *Journal) update(a Attempt, change func(*journalRecord) error) error {
	return j.db.Update(func(tx *bbolt.Tx) error {
		b := tx.Bucket(attemptsBucket)
		key := a.key()
		r, err := loadRecord(b.Get(key))
		if err != nil {
			return err
		}
		if r.Intent.Attempt != a {
			return errors.New("journal attempt mismatch")
		}
		if err = change(&r); err != nil {
			return err
		}
		return saveRecord(b, key, r)
	})
}
func (j *Journal) load(a Attempt) (r journalRecord, err error) {
	err = j.db.View(func(tx *bbolt.Tx) error {
		var e error
		r, e = loadRecord(tx.Bucket(attemptsBucket).Get(a.key()))
		if e == nil && r.Intent.Attempt != a {
			return errors.New("journal attempt mismatch")
		}
		return e
	})
	return r, err
}

// AttemptStage describes the journal's local knowledge of an attempt.
type AttemptStage uint8

const (
	IntentSaved AttemptStage = iota + 1
	CompletionSaved
	SettlementConfirmed
)

// Stage looks up the exact attempt, including its nonce.
func (j *Journal) Stage(attempt Attempt) (AttemptStage, error) {
	record, err := j.load(attempt)
	if err != nil {
		return 0, err
	}
	if record.Settled {
		return SettlementConfirmed, nil
	}
	if len(record.Completion) != 0 {
		return CompletionSaved, nil
	}
	return IntentSaved, nil
}

// PendingAttempt reports local journal knowledge for an unconfirmed attempt.
type PendingAttempt struct {
	Attempt   Attempt
	Primitive Primitive
	Stage     AttemptStage
}

// Pending scans up to scanLimit records (1 through 256) after an opaque cursor.
// An empty result can still have a next cursor. Pages are independent reads.
func (j *Journal) Pending(after string, scanLimit int) (attempts []PendingAttempt, next string, err error) {
	if scanLimit < 1 || scanLimit > 256 {
		return nil, "", errors.New("journal scan limit must be 1 through 256")
	}
	var afterKey []byte
	if after != "" {
		if len(after) != 64 {
			return nil, "", errors.New("invalid journal cursor")
		}
		afterKey, err = base64.RawURLEncoding.Strict().DecodeString(after)
		if err != nil || len(afterKey) != 48 {
			return nil, "", errors.New("invalid journal cursor")
		}
	}
	err = j.db.View(func(tx *bbolt.Tx) error {
		cursor := tx.Bucket(attemptsBucket).Cursor()
		k, v := cursor.First()
		if afterKey != nil {
			k, v = cursor.Seek(afterKey)
			if bytes.Equal(k, afterKey) {
				k, v = cursor.Next()
			}
		}
		for n := 0; k != nil && n < scanLimit; n++ {
			record, err := loadRecord(v)
			if err != nil {
				return err
			}
			if !bytes.Equal(k, record.Intent.Attempt.key()) || (record.Settled && len(record.Completion) == 0) {
				return errors.New("inconsistent journal record")
			}
			if !record.Settled {
				stage := IntentSaved
				if len(record.Completion) != 0 {
					stage = CompletionSaved
				}
				attempts = append(attempts, PendingAttempt{record.Intent.Attempt, record.Intent.Primitive, stage})
			}
			next = base64.RawURLEncoding.EncodeToString(k)
			k, v = cursor.Next()
		}
		if k == nil {
			next = ""
		}
		return nil
	})
	if err != nil {
		return nil, "", err
	}
	return attempts, next, nil
}
