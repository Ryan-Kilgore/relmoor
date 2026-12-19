package relmoor

import (
	"context"
	"crypto"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha256"
	"encoding/base64"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"net"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
)

// TestOAuthProvider is a subprocess of the PostgreSQL fixture driver.
func TestOAuthProvider(t *testing.T) {
	if os.Getenv("RELMOOR_GO_OAUTH_PROVIDER") != "1" {
		t.Skip("provider fixture subprocess")
	}
	key, err := rsa.GenerateKey(rand.Reader, 2048)
	if err != nil {
		t.Fatal(err)
	}
	listener, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer listener.Close()
	mux := http.NewServeMux()
	var mu sync.Mutex
	pending := make(map[string]url.Values)
	const client = "oaiapp_relmoor_fixture"
	mux.HandleFunc("/api/accounts/authorize", func(w http.ResponseWriter, r *http.Request) {
		q := r.URL.Query()
		callback, err := url.Parse(q.Get("redirect_uri"))
		if err != nil || callback.Scheme != "http" || callback.Hostname() != "127.0.0.1" || callback.Path != "/auth/callback" ||
			q.Get("code_challenge_method") != "S256" || q.Get("nonce") == "" || q.Get("state") == "" {
			http.Error(w, "invalid fixture authorization", 400)
			return
		}
		code := NewID().String()
		mu.Lock()
		pending[code] = q
		mu.Unlock()
		result := url.Values{"state": {q.Get("state")}, "code": {code}}
		if q.Get("client_id") == "dynamic_agent_client" {
			result.Set("client_id", client)
		} else if q.Get("client_id") != client {
			http.Error(w, "invalid fixture client", 400)
			return
		}
		callback.RawQuery = result.Encode()
		http.Redirect(w, r, callback.String(), http.StatusFound)
	})
	mux.HandleFunc("/api/accounts/oauth/token", func(w http.ResponseWriter, r *http.Request) {
		r.Body = http.MaxBytesReader(w, r.Body, 32768)
		if r.Method != "POST" || r.ParseForm() != nil {
			http.Error(w, "invalid fixture request", 400)
			return
		}
		code := r.Form.Get("code")
		mu.Lock()
		request := pending[code]
		delete(pending, code)
		mu.Unlock()
		digest := sha256.Sum256([]byte(r.Form.Get("code_verifier")))
		if request == nil || r.Form.Get("grant_type") != "authorization_code" || r.Form.Get("client_id") != client ||
			request.Get("code_challenge") != base64.RawURLEncoding.EncodeToString(digest[:]) ||
			request.Get("redirect_uri") != r.Form.Get("redirect_uri") || r.Form.Get("resource") != "https://api.openai.com/v1" {
			http.Error(w, "invalid fixture exchange", 400)
			return
		}
		encode := func(v any) string { raw, _ := json.Marshal(v); return base64.RawURLEncoding.EncodeToString(raw) }
		token := encode(map[string]any{"alg": "RS256", "kid": "fixture"}) + "." + encode(map[string]any{
			"iss": "https://auth.openai.com", "aud": client, "sub": "relmoor-fixture-subject", "nonce": request.Get("nonce"),
			"iat": time.Now().Unix(), "exp": time.Now().Add(time.Hour).Unix(),
		})
		hash := sha256.Sum256([]byte(token))
		sig, err := rsa.SignPKCS1v15(rand.Reader, key, crypto.SHA256, hash[:])
		if err != nil {
			http.Error(w, "fixture signing failed", 500)
			return
		}
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(map[string]any{
			"access_token": "fixture-access", "refresh_token": "fixture-refresh", "token_type": "Bearer", "expires_in": 3600,
			"scope":    "openid profile email offline_access resource.invoke chatgpt.tokens.use.direct",
			"id_token": token + "." + base64.RawURLEncoding.EncodeToString(sig),
		})
	})
	mux.HandleFunc("/.well-known/jwks.json", func(w http.ResponseWriter, r *http.Request) {
		_ = json.NewEncoder(w).Encode(map[string]any{"keys": []map[string]string{{
			"kid": "fixture", "kty": "RSA", "alg": "RS256", "use": "sig",
			"n": base64.RawURLEncoding.EncodeToString(key.N.Bytes()),
			"e": base64.RawURLEncoding.EncodeToString(big.NewInt(int64(key.E)).Bytes()),
		}}})
	})
	fmt.Printf("http://%s\n", listener.Addr())
	t.Fatal(http.Serve(listener, mux))
}

func integrationConfig(t *testing.T) ConnectionConfig {
	t.Helper()
	address := os.Getenv("RELMOOR_GO_TEST_ADDR")
	if address == "" {
		t.Skip("run the PostgreSQL fixture driver")
	}
	read := func(name string) []byte {
		data, err := os.ReadFile(filepath.Join(os.Getenv("RELMOOR_GO_TEST_PRIVATE"), name))
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	seed := sha256.Sum256(append(read("pairing.key"), 'P', 0, 0, 0, 0))
	binding, err := ParseID("42000000000000000000000000000000")
	if err != nil {
		t.Fatal(err)
	}
	return ConnectionConfig{Address: address, CAPEM: read("ca.crt"), Binding: binding, BindingVersion: 1, PairingKey: ed25519.NewKeyFromSeed(seed[:])}
}

func TestOAuthPostgreSQL(t *testing.T) {
	fixture := os.Getenv("RELMOOR_GO_OAUTH_ORIGIN")
	real := os.Getenv("RELMOOR_GO_OAUTH_REAL") == "1"
	if fixture == "" && !real {
		t.Skip("OAuth fixture is opt-in")
	}
	cfg := integrationConfig(t)
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Minute)
	defer cancel()
	c, err := Dial(ctx, cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	if real {
		account, err := c.Login(ctx, func(auth string) error { fmt.Printf("RELMOOR_BROWSER %s\n", auth); return nil })
		if err != nil {
			t.Fatal(err)
		}
		if !account.SignedIn {
			t.Fatal("provider account did not sign in")
		}
	} else {
		allow := func(u *url.URL) bool { return u.Scheme+"://"+u.Host == fixture && u.Path == "/api/accounts/authorize" }
		request := func(endpoint string, want int) error {
			req, err := http.NewRequestWithContext(ctx, "GET", endpoint, nil)
			if err != nil {
				return err
			}
			res, err := http.DefaultClient.Do(req)
			if err != nil {
				return err
			}
			defer res.Body.Close()
			body, err := io.ReadAll(res.Body)
			if err != nil {
				return err
			}
			if res.StatusCode != want {
				return fmt.Errorf("callback status %d, want %d", res.StatusCode, want)
			}
			if want == 200 && !strings.Contains(string(body), "Sign-in response received.") {
				return errors.New("callback confirmation missing")
			}
			return nil
		}
		browser := make(chan error, 1)
		_, err = c.login(ctx, func(auth string) error {
			u, _ := url.Parse(auth)
			go func() {
				browser <- request(u.Query().Get("redirect_uri")+"?state="+url.QueryEscape(u.Query().Get("state"))+"&error=access_denied", 200)
			}()
			return nil
		}, allow)
		var rejected *Failure
		if !errors.As(err, &rejected) || rejected.Kind != Forbidden {
			t.Fatalf("denied OAuth: %v", err)
		}
		if err := <-browser; err != nil {
			t.Fatal("browser confirmation:", err)
		}
		for _, expected := range []string{"dynamic_agent_client", "oaiapp_relmoor_fixture"} {
			result, err := c.login(ctx, func(auth string) error {
				u, _ := url.Parse(auth)
				q := u.Query()
				if q.Get("client_id") != expected {
					return errors.New("unexpected registration client")
				}
				callback := q.Get("redirect_uri")
				if err := request(callback+"?state=wrong&code=test", 400); err != nil {
					return err
				}

				invalid := callback + "?state=" + url.QueryEscape(q.Get("state")) + "&code=test"
				if expected != "dynamic_agent_client" {
					invalid += "&client_id=oaiapp_different"
				}
				if err := request(invalid, 400); err != nil {
					return err
				}
				if err := request(auth, 200); err != nil {
					return err
				}
				return request(auth, 409)
			}, allow)
			if err != nil || !result.SignedIn || result.Label != "ChatGPT" {
				t.Fatalf("OAuth account did not verify: %v", err)
			}
		}
	}
	if err = c.Close(); err != nil {
		t.Fatal(err)
	}
	c, err = Dial(ctx, cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	account, err := c.Account(ctx)
	if err != nil || !account.SignedIn {
		t.Fatalf("stored account unavailable: %v", err)
	}
	if real && strings.Contains(account.Label, "not authorized") {
		t.Log("Identity verified, plan usage permission was declined")
	}
}
