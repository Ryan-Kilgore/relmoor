//go:build !linux

package workspace

import (
	"errors"
	"os"
)

func openFile(root *os.Root, name string) (*os.File, error) {
	info, err := root.Stat(name)
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() && !info.IsDir() {
		return nil, errors.New("expected a workspace file or directory")
	}
	return root.Open(name)
}
