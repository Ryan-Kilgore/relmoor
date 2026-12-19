# Run a local server

This guide walks through building RELMOOR, starting a persistent local
PostgreSQL 19 server, and pairing a Go client to check its status.

Run these steps on Linux x86-64 using an unprivileged account and Bash from the
checkout root. Install the [host prerequisites](../docs/toolchain.md) first,
including the OpenSSL 3 CLI for generating pairing keys.

```sh
just app-build
just app-start
```

The default profile listens for QUIC connections on UDP `127.0.0.1:55443` and
keeps its administrative PostgreSQL Unix socket private to your user account.
Start with a fresh profile; earlier development catalogs do not upgrade to
`0.0.1`. For an operator-approved coding session with live OAuth, see the
[live acceptance procedure](VERIFICATION.md#verify-a-live-provider).

## Pair a client

This walkthrough sets up a status-only `CLIENT` identity for one workspace. It
does not grant `RUNNER` authority to execute tools. If you want to see a full
tool-backed turn right away, run `just demo` (requires Go 1.26) and read the
[first-turn example](../sdk/go/examples/first-turn/main.go).

The script below generates an Ed25519 keypair, copies the server's CA
certificate, and registers the 32-byte public key plus a placeholder OAuth
profile in PostgreSQL. Your private key never leaves `.local/example-client`.

Run this block once to create a fresh client directory (it exits if the
directory already exists). Keep that directory around to reconnect later:

```sh
(
  set -euo pipefail
  umask 077
  client="$PWD/.local/example-client"
  profile="$PWD/.local/application/profiles/default"
  mkdir "$client"
  openssl genpkey -algorithm ED25519 -out "$client/pairing.pem"
  pub=$(openssl pkey -in "$client/pairing.pem" -pubout -outform DER |
    tail -c 32 | od -An -tx1 -v | tr -d ' \n')
  cp "$profile/private/ca.crt" "$client/ca.crt"
  .local/postgres/postgresql-19.0/bin/psql -X -qAt -v ON_ERROR_STOP=1 \
    -h "$profile/s" -p 5432 -U core3_admin -d postgres -v pub="$pub" \
    > "$client/binding" <<'SQL'
BEGIN;
SELECT gen_random_uuid() AS owner, gen_random_uuid() AS workspace,
       gen_random_uuid() AS binding, gen_random_uuid() AS credential \gset
SELECT harness.app_v2_put_credential(
  :'owner', :'credential', 0, 'oauth_codex', 'https://api.openai.com/v1',
  NULL, NULL, true) AS version \gset
SELECT harness.app_v2_put_binding(
  :'binding', 1, :'owner', :'workspace', 1, 'workspace', decode(:'pub', 'hex'),
  NULL, NULL, NULL, NULL, :'credential', ARRAY[]::text[], ARRAY[]::integer[]
) AS registered \gset
COMMIT;
SELECT :'binding';
SQL
)
```

## Check the connection

With Go 1.26, initialize a tiny Go module inside `.local/example-client` and
point a Go workspace at this checkout's SDK:

```sh
(
  set -eu
  sdk="$PWD/sdk/go"
  cd .local/example-client
  go mod init example.org/relmoor-client
  go work init . "$sdk"
)
```

Save this as `.local/example-client/main.go`:

```go
package main

import (
	"context"
	"fmt"
	"log"
	"os"
	"strings"
	"time"

	relmoor "github.com/Ryan-Kilgore/relmoor/sdk/go"
)

func must[T any](value T, err error) T {
	if err != nil {
		log.Fatal(err)
	}
	return value
}

func main() {
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	id := strings.TrimSpace(string(must(os.ReadFile("binding"))))
	client := must(relmoor.Dial(ctx, relmoor.ConnectionConfig{
		Address:        "127.0.0.1:55443",
		CAPEM:          must(os.ReadFile("ca.crt")),
		Binding:        must(relmoor.ParseID(id)),
		BindingVersion: 1,
		PairingKey:     must(relmoor.ParsePrivateKey(must(os.ReadFile("pairing.pem")))),
	}))
	defer client.Close()
	status := must(client.ServerStatus(ctx))
	fmt.Printf("RELMOOR %s, database ready=%t\n", status.PackageVersion, status.DbReady)
}
```

Run it:

```sh
(cd .local/example-client && CGO_ENABLED=0 go run .)
```

You should see `RELMOOR 0.0.1, database ready=true` once the worker finishes
starting. Try running `just app-restart` and calling it again to confirm your
binding survives a server restart.

## Provider access and tools

To run actual model turns, you have two credential options:

- **Direct OAuth:** Complete the SDK's `Login` flow against the OAuth profile
  created above.
- **OpenAI-compatible API key:** Register a credential with type
  `openai_compatible`, an HTTPS base URL, and a bound bearer token. Keep keys
  out of shell history and logs.

See [identity management](../extension/sql/app/20-identity.sql) for the exact
credential and binding version rules.

Because this example only grants `CLIENT`, it cannot execute workspace tools. A
runner needs its own `RUNNER` binding, a separate Ed25519 observer key, an
approval policy, and a persistent local journal. Read the
[Go SDK](../sdk/go/README.md), [C++ SDK](../sdk/README.md), and
[security guide](../SECURITY.md) before enabling tools.

## Manage profiles

- **Stop the server:** `just app-stop` shuts down PostgreSQL while keeping your
  profile and paired identities intact.
- **Run multiple profiles:** Set `RELMOOR_PROFILE` before starting for an
  isolated database and TLS CA. Keep the same value across start, restart, and
  stop commands, and use a separate client directory per profile.
- **Change the port:** Set `RELMOOR_PORT` and update the SDK address if UDP
  `55443` is already in use.
- **Switch worker layouts:** By default, a dedicated I/O worker handles QUIC
  while a separate database worker runs transactions. Set
  `RELMOOR_SPLIT_WORKERS=0` on start or restart to combine them into one worker
  (omit it or set `1` to restore split mode). In combined mode, slow SQL can
  delay network traffic; the
  [local benchmark notes](../evidence/application-v1/0.0.1/README.md#interpreting-the-benchmark)
  recorded single-worker ping timeouts under mixed load.

Next steps: [verification](VERIFICATION.md) and [benchmarks](benchmarks/README.md).
