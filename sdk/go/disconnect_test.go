package relmoor

// DisconnectForTest drops the current transport while keeping the SDK alive.
func DisconnectForTest(c *Client) error {
	c.mu.Lock()
	a := c.current
	c.mu.Unlock()
	return a.conn.CloseWithError(0, "test disconnect")
}
