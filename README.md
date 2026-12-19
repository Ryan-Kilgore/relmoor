# RELMOOR

*v0.0.1, early release*

RELMOOR is a durable AI agent runtime built inside PostgreSQL 19 as a native
extension (`CREATE EXTENSION harness`).

Most agent frameworks keep turns, in-flight tool calls, and retry state in an
ephemeral app process. If a laptop sleeps, a network drops, or a worker crashes
mid-turn, it is hard to know what happened or pick up cleanly. RELMOOR puts the
runtime in the database instead. PostgreSQL background workers call the model
provider over HTTPS, schedule tool calls, and commit the full session history as
a durable event stream. There is no separate coordinator daemon.

Clients and tool runners connect directly to PostgreSQL over QUIC using the
[Go SDK](sdk/go/README.md) or [C++23 SDK](sdk/README.md):

- **PostgreSQL 19 (`harness` extension)** owns sessions, turn scheduling, tool
  grants, and event history. By default, one I/O worker talks to one database
  worker over bounded queues, and split mode scales up to eight database
  workers.
- **Clients** open sessions, submit prompts, receive live streaming previews,
  and save a cursor so they can disconnect and replay committed events later.
- **Runners** execute workspace tools. PostgreSQL records each tool grant before
  offering work to a runner, and the runner applies its local approval policy
  before returning signed results.


## Try a turn

The fastest way to see RELMOOR work is the local demo. It spins up a disposable
PostgreSQL cluster, connects a real client and runner over QUIC, and uses a
local model fixture so you do not need a provider API key.

Install the [build prerequisites](docs/toolchain.md#build-and-local-launch)
(including Go 1.26) and run from the checkout root:

```sh
just demo
```

You should see output like this mixed in with the build and cluster logs:

```text
Saved cursor 2 and closed the client connection.
Reconnected at sequence 3.
Tool result: Hello from RELMOOR!
Final response: Read file_1.txt.
```

Here is what the demo actually does:

1. The [Go example](sdk/go/examples/first-turn/main.go) submits a prompt and
   writes each received event and cursor to disk before acknowledging it. Right
   after PostgreSQL admits the prompt, the client disconnects at cursor 2 while
   the runner stays connected.
2. A fresh client connects and resumes after sequence 2. Only then does the
   runner allow the read of `file_1.txt`. The client verifies every event
   sequence starting at 3.
3. The [database check](application/harness/first_turn.py) confirms PostgreSQL
   committed exactly one tool row and a non-null final completion.

## Failure and recovery

Reconnecting with a saved cursor replays retained history automatically without
resubmitting commands. Where recovery gets tricky is external side effects: if a
tool runner stops replying, PostgreSQL cannot tell from silence alone whether
the tool already ran, so RELMOOR surfaces the ambiguity instead of guessing.

| What happened | How to recover |
| --- | --- |
| [The Prompt receipt was lost](application/tests/server_v2_live.py#L268) | Retry with the same request ID and parameters. PostgreSQL returns the original execution receipt without mutating state again. |
| [The database worker crashed before primary WAL flush](application/tests/server_v2_suite.py#L181) | The server fences the old connection. Treat held output as unacknowledged, reconnect, and read the committed outcome. |
| [The tool outcome is unknown](docs/durability.md#runner-recovery) | Keep the runner journal and reconcile the original attempt. Re-running blindly could repeat an external effect. |

Read the [architecture guide](application/ARCHITECTURE.md) for a step-by-step
walkthrough of a turn and the [protocol docs](docs/protocol.md) for wire
details.

## Run a persistent server

Start from a fresh PostgreSQL 19 profile. Earlier development catalogs do not
upgrade to `0.0.1`.

```sh
just app-build
just app-start
```

Once the server is up, [pair a client](application/README.md#pair-a-client) to
check status at `127.0.0.1:55443` (note that the sample Go client is status-only,
not a full agent frontend). Review [security](SECURITY.md) before granting
runner access. Run `just app-stop` to shut down the server while keeping your
[profile](application/README.md#manage-profiles) and pairing intact.

## Verify the server

Run the offline checks from the checkout root:

```sh
just freeze
just structure
just publication
```

For full server integration, install the
[qualification prerequisites](docs/toolchain.md#server-qualification) and follow
the [verification procedure](application/VERIFICATION.md):

```sh
just setup
just app-verify server
```

[Benchmarks](application/benchmarks/README.md) run separately from server
integration.

---

[Contributing](CONTRIBUTING.md) · [Contract and amendments](docs/decisions.md) ·
[Roadmap](ROADMAP.md) · [Apache License 2.0](LICENSE)
