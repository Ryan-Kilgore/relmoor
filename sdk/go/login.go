package relmoor

import (
	"context"
	"crypto/subtle"
	"errors"
	"fmt"
	"net"
	"net/http"
	"net/url"
	"sync/atomic"
	"time"
)

// Login receives the OAuth callback on loopback. present supplies the URL to the
// application UI. Login returns after PostgreSQL handles the callback result.
func (c *Client) Login(ctx context.Context, present func(string) error) (*Account, error) {
	return c.login(ctx, present, func(u *url.URL) bool {
		return u.Scheme == "https" && u.Host == "auth.openai.com" && u.Path == "/api/accounts/authorize"
	})
}

func (c *Client) login(ctx context.Context, present func(string) error, allow func(*url.URL) bool) (*Account, error) {

	if present == nil {
		return nil, errors.New("missing OAuth URL presenter")
	}
	ctx, cancel := context.WithTimeout(ctx, 10*time.Minute)
	defer cancel()
	listener, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		return nil, err
	}
	defer listener.Close()
	endpoint, err := c.LoginStart(ctx, uint16(listener.Addr().(*net.TCPAddr).Port))
	if err != nil {
		return nil, err
	}
	authURL, err := url.Parse(endpoint)
	if err != nil || !allow(authURL) || authURL.User != nil || authURL.Fragment != "" {
		return nil, ErrProtocol
	}
	query, err := url.ParseQuery(authURL.RawQuery)
	if err != nil {
		return nil, ErrProtocol
	}
	state := query.Get("state")
	registered := query.Get("client_id")
	if state == "" || len(query["state"]) != 1 || len(query["client_id"]) != 1 || registered == "" ||
		len(query["redirect_uri"]) != 1 || query.Get("redirect_uri") != "http://"+listener.Addr().String()+"/auth/callback" {
		return nil, ErrProtocol
	}
	result := make(chan *LoginResult, 1)
	var accepted atomic.Bool
	server := &http.Server{
		ReadHeaderTimeout: 5 * time.Second, ReadTimeout: 5 * time.Second, WriteTimeout: 5 * time.Second, MaxHeaderBytes: 16384,
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Cache-Control", "no-store")
			if r.Method != http.MethodGet || r.URL.Path != "/auth/callback" || r.Host != listener.Addr().String() || len(r.URL.RawQuery) > 32768 {
				http.Error(w, "Invalid callback", http.StatusBadRequest)
				return
			}
			q, err := url.ParseQuery(r.URL.RawQuery)
			if err != nil || len(q["state"]) != 1 || subtle.ConstantTimeCompare([]byte(state), []byte(q.Get("state"))) != 1 {
				http.Error(w, "Invalid state", http.StatusBadRequest)
				return
			}
			code, failure := q.Get("code"), q.Get("error")
			if (code == "") == (failure == "") || len(q["code"]) > 1 || len(q["error"]) > 1 {
				http.Error(w, "Invalid result", http.StatusBadRequest)
				return
			}
			issued, alias := q.Get("client_id"), q.Get("issued_client_id")
			if len(q["client_id"]) > 1 || len(q["issued_client_id"]) > 1 || (issued != "" && alias != "" && issued != alias) {
				http.Error(w, "Invalid client ID", http.StatusBadRequest)
				return
			}
			if issued == "" {
				issued = alias
			}
			answer := &LoginResult{State: state}
			if failure != "" {
				answer.Result = &LoginError{Error: failure}
			} else {
				if registered == "dynamic_agent_client" {
					if issued == "" || issued == registered {
						http.Error(w, "Missing issued client ID", http.StatusBadRequest)
						return
					}
				} else if issued != "" && issued != registered {
					http.Error(w, "Invalid client ID", http.StatusBadRequest)
					return
				} else {
					issued = registered
				}
				answer.IssuedClientId = issued
				answer.Result = &LoginCode{Code: code}
			}
			if !accepted.CompareAndSwap(false, true) {
				http.Error(w, "Callback already received", http.StatusConflict)
				return
			}
			result <- answer
			_, _ = fmt.Fprintln(w, "Sign-in response received. Return to the application.")
		}),
	}
	defer func() {
		shutdown, cancel := context.WithTimeout(context.Background(), time.Second)
		defer cancel()
		if server.Shutdown(shutdown) != nil {
			_ = server.Close()
		}
	}()
	go func() { _ = server.Serve(listener) }()
	if err = present(endpoint); err != nil {
		return nil, err
	}
	select {
	case <-ctx.Done():
		return nil, ctx.Err()
	case answer := <-result:
		return c.LoginResult(ctx, answer)
	}
}
