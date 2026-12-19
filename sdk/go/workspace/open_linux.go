package workspace

import (
	"os"
	"syscall"
)

func openFile(root *os.Root, name string) (*os.File, error) {
	return root.OpenFile(name, syscall.O_NONBLOCK|os.O_RDONLY, 0)
}
