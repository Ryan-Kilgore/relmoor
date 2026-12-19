# Use the RELMOOR Go SDK

The Go SDK requires Go 1.26 and builds with `CGO_ENABLED=0` (pure Go, no CGo).
It connects directly to PostgreSQL's QUIC listener. You can use the client on
its own, run a local workspace tool runner, or combine both in one process.

If you want to see it running first, try the
[standalone pairing example](../../application/README.md#pair-a-client) against
a persistent server, or run `just demo` from the checkout root and follow the
[first-turn example](examples/first-turn/main.go).

## Add the SDK to your module

The SDK is currently consumed from a local RELMOOR checkout rather than a
published Go module tag. From your application's module directory, wire it in
with a Go workspace (use `go work use` instead of `go work init` if you already
have a `go.work` file):

```sh
go work init . /path/to/relmoor/sdk/go
CGO_ENABLED=0 go build ./...
```

Import `github.com/Ryan-Kilgore/relmoor/sdk/go` as `relmoor`.

## Connect a client

Provision a `CLIENT` binding in PostgreSQL and load its binding UUID, version,
Ed25519 private pairing key, and server CA certificate. Pass the UDP listener
address (such as `127.0.0.1:55443`), and set `ServerName` if the address does
not match the certificate name:

```go
client, err := relmoor.Dial(ctx, relmoor.ConnectionConfig{
	Address:        addr,
	CAPEM:          caPEM,
	Binding:        binding,
	BindingVersion: version,
	PairingKey:     pairingKey,
})
if err != nil {
	return err
}
defer client.Close()

session, events, err := client.OpenAttached(ctx, relmoor.NewID(), &relmoor.OpenOptions{})
if err != nil {
	return err
}
if events == nil {
	events, err = client.Attach(ctx, relmoor.ID(session.SessionId), storedCursor)
	if err != nil {
		return err
	}
}
defer events.Close()
```

Key patterns when building a client:

- **Idempotent mutations:** Pass a caller-owned request ID to `Prompt` and
  `Interrupt`. Persist the ID and parameters before the first send if you need
  to recover across a restart. On `UnknownReceipt`, retry with the exact same
  ID and parameters; when `Failure` carries a retry hint, follow it.
- **OAuth sign-in:** Use `Login` with a URL presenter, or drive the flow
  manually with `LoginStart` and `LoginResult`.
- **Durable cursors and previews:** Call `Next` from one consumer per
  subscription, and persist the event and its sequence number before calling
  `Commit`. On restart, pass that saved sequence to `Attach` (and handle
  `CursorExpired` using the server's retention fields). Use `NextPreview` for
  live streaming display, then replace it with durable events. If a `Watch`
  returns `Restarted`, refresh your state with `ListSessions`.
- **Reconnection and errors:** Use `WaitReady` to wait for reauthentication
  after a transient drop. The SDK backs off exponentially, gives a dropped
  previously authenticated connection a 30-second grace period for pre-`Welcome`
  auth rejections, and allows one recovery episode for a remote protocol-error
  close (a repeat within 30 seconds closes the connection). Explicit live auth
  failures and supersession end the connection immediately. Check `Err` for the
  terminal cause.

## Run local tools

To execute workspace tools, provision a `RUNNER` binding with its own separate
Ed25519 observer key. Initialize a local journal once with `InitJournal`, and
reopen it with `OpenJournal` on later runs. Store the journal on durable local
disk outside the workspace directory.

```go
journal, err := relmoor.OpenJournal(journalPath)
if err != nil {
	return err
}
defer journal.Close()

tools, err := workspace.Open(workspace.Config{Root: root})
if err != nil {
	return err
}
defer tools.Close()

return relmoor.RunRunner(ctx, runnerConnection, relmoor.RunnerConfig{
	Identity:    runnerIdentity,
	ObserverKey: observerKey,
	Journal:     journal,
	Handlers:    tools.Handlers(),
	Approve:     approve,
})
```

`RunRunner` runs until `ctx` is canceled or the runner loses authority. If one
process holds both `CLIENT` and `RUNNER` roles, use `DialCombined` and finish
`Shutdown` before closing the journal.

Important runner behaviors to keep in mind:

- **Approval and custom handlers:** Use `workspace.Open(...).Handlers()` for
  built-in file tools, or register custom handlers by exact primitive and
  version. Enforce local permissions in `RunnerConfig.Approve` (returning a
  denial records a signed `DECLINED` result with no output). A custom handler
  must stop and drain all work before returning a definite result; return
  `ToolAmbiguous` when the outcome is unknown, and keep unresolved journal
  entries for reconciliation.
- **Diagnostics and restart recovery:** Set `RunnerConfig.OnError` to inspect
  `ToolError` events (which include the attempt address once read). After a
  restart, scan unresolved attempts with `Journal.Pending` until no next cursor
  is returned, even if an intermediate page is empty. Unconfirmed results stay
  in the journal if a settlement reply is lost.
- **Snapshot-bound reads:** Set `workspace.Config.Snapshots` with a
  workspace-scoped `SnapshotSource` to serve reads from uncompressed tar
  archives verified by SHA-256 against the grant digest (16 MiB input limit,
  regular files and directories). Built-in snapshot tools cover read, list, and
  search; writes or commands on snapshots need a custom handler.
- **Linux shell sandbox:** The client, runner, and file tools work without a
  shell executor. To enable commands, builds, and tests on Linux, set
  `workspace.Config.Shell` to `workspace.LinuxSandbox{CgroupRoot: path}` using
  an exclusive writable cgroup v2 subtree with `memory`, `pids`, and `cpu`
  delegated, plus `bubblewrap` at `/usr/bin/bwrap` (or set `Bubblewrap`). The
  sandbox runs with an empty environment, a private network namespace, and a
  read-only system toolchain. Keep journals and credentials outside the mounted
  workspace, or plug in a custom `ShellExecutor`.

## Verify the SDK

Run unit, vet, and QUIC race tests from `sdk/go` (requires loopback UDP):

```sh
go mod verify
CGO_ENABLED=0 go test -count=1 ./...
CGO_ENABLED=0 go vet ./...
RELMOOR_GO_TEST_QUIC=1 go test -race -count=1 ./...
```

Run the live PostgreSQL integration suite from the repository root:

```sh
scripts/application/build.sh fixture
python3 -I -B application/tests/go_sdk_live.py
python3 -I -B application/tests/go_sdk_runner_faults.py
python3 -I -B application/tests/go_sdk_oauth.py
```

These tests cover both worker layouts, runner recovery and revocation, snapshot
grants, and a local OAuth fixture (pass `--real` to `go_sdk_oauth.py` for an
interactive sign-in test).

### Regenerate protobuf bindings

If `proto/harness.proto` changes, regenerate opcodes and Go bindings from the
repository root using the repository's `protoc` 3.21.12 and `protoc-gen-go`
v1.36.11 on your `PATH`:

```sh
python3 scripts/application/generate-go-opcodes.py
module=$(cd sdk/go && go list -m)
.local/application/native/current/bin/protoc -I proto --go_out=sdk/go \
  --go_opt=module="$module" --go_opt=Mharness.proto="$module/internal/wirepb" proto/harness.proto
```

### Test the Linux shell sandbox

On Linux with systemd user delegation, run
`scripts/application/test-go-sdk-shell.sh` from the repository root. If you
already have a delegated cgroup, point `RELMOOR_TEST_CGROUP` at an empty,
writable cgroup v2 subtree and run:

```sh
CGO_ENABLED=0 go test ./workspace -run TestLinuxSandbox -count=1
```
