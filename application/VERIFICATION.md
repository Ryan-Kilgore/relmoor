# Verify RELMOOR

Install the [qualification prerequisites](../docs/toolchain.md#server-qualification).
Run the setup and integration suite from the checkout root.

```sh
scripts/application/check-verification-pins.sh
just structure
just publication
just setup
just app-verify server
```

## Verification profiles

| Command | What it checks |
| --- | --- |
| `just check` | Frozen pins, repository structure, and formal agent-turn outcomes against the installed catalog and signed settlements |
| `just app-verify development` | The quick checks, builds, both oracles, selected Lean roots, networking, and the ten server scenarios |
| `just app-verify server` | Integration qualification. Adds publication hygiene, full Lean audits, frozen acceptance and PostgreSQL integration, catalog and build checks, allocation checks, PostgreSQL I/O probes, and sanitizers. |
| `just app-verify release` | The same gates as the server profile |
| `just app-fault-test` | The ten server scenarios only |

`just app-verify release` runs the same automated profile as `server`.
Neither runs [interactive OAuth and CSV acceptance](#verify-a-live-provider),
the [Go SDK suite](../sdk/go/README.md#verify-the-sdk) or
[performance qualification](benchmarks/README.md).

The driver prints a report directory under
`.local/application/verification/`. Open `gates.tsv` for each gate's status,
exit code, and log. A blocked gate reports the missing prerequisite or test
condition. Use the accompanying log to diagnose a failure.

## What the checks establish

- The [publication manifest](../evidence/application-v1/publication-baseline.tsv)
  pins frozen files by content and executable mode. The gate also checks the
  frozen inventories and [Lean 1.1 inputs](../toolchain/application/core3-oracle-v1.1.sha256).
  The [baseline record](../docs/decisions.md#adopted-baseline-relmoor-001-publication)
  identifies the source commits held in the history archive.
- The Lean audit checks the formal source. The oracles compare bounded
  execution traces and the formal agent-turn gate compares modeled outcomes
  with PostgreSQL. These checks have separate coverage from the server tests.
- Runtime fixtures run the packaged extension in disposable PostgreSQL
  clusters with QUIC clients, runners, and a local provider. They check
  recovery, replay, tool settlement, and both worker layouts. The catalog
  test checks the `0.0.1` identity and absence of an older upgrade path.
- The [primary WAL flush test](tests/server_v2_suite.py#L181) holds back
  the flush and checks that durable output stays private until the primary
  flushes it. A crash during the hold fences the old connection. This tests
  local durability, not replication.
- The allocation gate measures steady-state C++ worker turns after warmup.
  The sanitizer gates exercise transport and runtime paths under ASan, UBSan,
  and TSan. MSan checks the allocator.
- While a database worker is blocked on a row lock, every runtime build
  must return all 128 authenticated Ping replies at 2.5 ms probe spacing
  without an early Prompt receipt or write. The ordinary build also requires
  p99 below 1 ms. Sanitizer builds report p99 for diagnosis only; they still
  check the abort and exactly one committed execution on retry.

## Verify the SDKs

The server profile exercises the C++ SDK. To test the Go SDK against the
native fixture, run the following commands with Go 1.26 installed.

```sh
scripts/application/build.sh fixture
python3 -I -B application/tests/go_sdk_live.py
```

See the [Go SDK testing instructions](../sdk/go/README.md#verify-the-sdk) for
runner fault, shell executor, and OAuth fixtures.

## Verify a live provider

The [0.0.1 qualification record](../evidence/application-v1/0.0.1/README.md)
covers local execution. Interactive provider acceptance is still pending.

The automated suites use fixture credentials. For live acceptance, run
`just live-csv` in your own terminal with Go 1.26, bubblewrap, systemd user
cgroup delegation, and loopback UDP port 55444 free. Do not record the
terminal or share the sign-in URL. Complete the
[Sign in with ChatGPT](https://developers.openai.com/siwc/token-sharing-open-source)
flow in your local browser and approve or deny each tool invocation yourself.

The command uses a fresh production server profile and an empty workspace
for the [CSV task](benchmarks/csv-task.txt). It checks the scoped durable
outcome, signed tool settlements, and provider socket ownership. The
independent evaluator must score 9/9. Review the durable final, the
actual test command, and the generated assertions before confirming.
The command keeps the profile, journal, and workspace private; publish
only sanitized counts, digests, and verdicts. This is not a substitute
for server and timing qualification.
