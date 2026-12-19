# Phase 3 — independent verification suite receipt

The source-independent [acceptance entrypoint](../../tests/run.py), [versioned JSONL protocol](../../tests/protocol/README.md), [SQL contract and roles](../../tests/protocol/SQL.md), [fixture boundary](../../tests/protocol/fixture.md), [SQL composition inputs](../../tests/demos/) and [verification matrix](../../docs/verification-matrix.md) are in place. No extension sources existed when executing this phase. The integration/stress/fuzz paths require real `CREATE EXTENSION harness`; they are not claimed as passed or equivalent to the independent paths.

Executed at the checkout root, Python 3.14 with `-I -B`, using the pinned Lean and PostgreSQL kits in [the preflight](toolchain-preflight.md) and [Phase 1](phase-1.md):

| Command | Exit | Executed evidence |
| --- | ---: | --- |
| `python3 -I -B tests/run.py oracle` | 0 | 6,347 pinned Lean JSONL queries; 9,527 property assertions; five fixture families; all eight seeds, 64 histories and 1,047 physical steps across eight models; 390 generated crossed pairs; 1,468 rejected exact trace candidates and 67 rejected public inputs; 13 exact named mutation subcases rejected |
| `python3 -I -B tests/run.py reference` | 0 | Nine runtime reference traces passed and 15 isolated mutations rejected at named obligations, without a harness binary or any claim of runtime refinement |
| `python3 -I -B tests/run.py simulator` | 0 | 24 counted external calls; three physical effects and zero pending; hard process kill after lost receipt, durable readback, deduplication, active/disabled fence, early join denial, cancellation enabled/disabled and readback disabled |
| `python3 -I -B tests/run.py driver` | 0 | Real PostgreSQL `190000` and separate named logins/PIDs; uncommitted insert invisible, rollback clean, queued SQLSTATE `3F000` propagated, backend termination rolls back open work, immediate restart preserves committed row but not open insert; `fsync` and `synchronous_commit` both `on`. This uses a plain SQL probe and is not an extension test. |
| `python3 -I -B tests/run.py absent` | 3 (expected rejection) | Actual `CREATE EXTENSION harness` reports SQLSTATE `0A000`, `extension "harness" is not available`; no tests skipped and this does not count as mutant detection |

`ast.parse` accepted all 13 Python suite inputs without generating bytecode. The independent reference owns its own expected results; the driver only binds SQL arguments, executes real sessions and reports SQLSTATEs and libpq status. Recipient faults are test-only process controls, not substituted PostgreSQL calls. Exact scope and seeds are tracked under `tests/`.

Before advancing, bootstrap protected paths and the Phase 1 oracle/gate/manifest matched their trusted Git commits via `git diff --exit-code`; the oracle manifest digest returned `OK` for the [recorded SHA-256](phase-1.md). `just freeze` exited 0 with `PASS: core3-v1 (102 files)` and `PASS: lean (8 files)`.
