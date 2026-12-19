package workspace

import (
	"context"
	"errors"
	"os"
	"time"
)

func shellTimeout(ctx context.Context, seconds int64) (context.Context, context.CancelFunc) {
	return context.WithTimeout(ctx, time.Duration(seconds)*time.Second)
}
func openRegular(root *os.Root, name string) (*os.File, error) {
	f, err := openFile(root, name)
	if err != nil {
		return nil, err
	}
	info, err := f.Stat()
	if err == nil && !info.Mode().IsRegular() {
		err = errors.New("expected a regular workspace file")
	}
	if err != nil {
		_ = f.Close()
		return nil, err
	}
	return f, nil
}
