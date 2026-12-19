package relmoor

import (
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"strconv"
	"unicode/utf8"
)

var errArguments = errors.New("invalid tool JSON arguments")

func validateArguments(raw []byte) error {
	if len(raw) == 0 || len(raw) > 262144 || !utf8.Valid(raw) || bytes.IndexByte(raw, 0) >= 0 {
		return errArguments
	}
	// encoding/json accepts invalid surrogate escapes and replaces them with U+FFFD.
	for i := 0; i < len(raw); i++ {
		if raw[i] != '\\' {
			continue
		}
		i++
		if i >= len(raw) {
			return errArguments
		}
		if raw[i] != 'u' {
			continue
		}
		if i+4 >= len(raw) {
			return errArguments
		}
		n, err := strconv.ParseUint(string(raw[i+1:i+5]), 16, 16)
		if err != nil || n == 0 || n >= 0xdc00 && n <= 0xdfff {
			return errArguments
		}
		i += 4
		if n >= 0xd800 && n <= 0xdbff {
			if i+6 >= len(raw) || raw[i+1] != '\\' || raw[i+2] != 'u' {
				return errArguments
			}
			lo, e := strconv.ParseUint(string(raw[i+3:i+7]), 16, 16)
			if e != nil || lo < 0xdc00 || lo > 0xdfff {
				return errArguments
			}
			i += 6
		}
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	token, err := d.Token()
	if err != nil || token != json.Delim('{') {
		return errArguments
	}
	if err = validateContainer(d, '{', 1); err != nil {
		return err
	}
	if _, err = d.Token(); err != io.EOF {
		return errArguments
	}
	return nil
}

func validateContainer(d *json.Decoder, kind json.Delim, depth int) error {
	if depth > 32 {
		return errArguments
	}
	var seen map[string]struct{}
	if kind == '{' {
		seen = make(map[string]struct{})
	}
	for d.More() {
		if seen != nil {
			name, err := d.Token()
			key, ok := name.(string)
			if err != nil || !ok {
				return errArguments
			}
			if _, dup := seen[key]; dup {
				return errArguments
			}
			seen[key] = struct{}{}
		}
		value, err := d.Token()
		if err != nil {
			return errArguments
		}
		if nested, ok := value.(json.Delim); ok {
			if nested != '{' && nested != '[' {
				return errArguments
			}
			if err = validateContainer(d, nested, depth+1); err != nil {
				return err
			}
		}
	}
	end, err := d.Token()
	if err != nil || (kind == '{' && end != json.Delim('}')) || (kind == '[' && end != json.Delim(']')) {
		return errArguments
	}
	return nil
}
