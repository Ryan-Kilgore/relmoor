# Decisions and changes to frozen semantics

The [application contract](../application/CONTRACT.md) governs development
after the completed substrate phases. Read it with the following amendments.
The [adoption records](decisions-history.md) retain the rationale, historical
hashes, and scope of each change.

## Execution and recovery

PostgreSQL owns the ledger and executes all runtime SQL. The test driver
uses JSONL to exercise the same database rules. Production clients send
typed messages. A runner needs its own grant and evidence key. A client
can keep observing a session while a different peer performs the work.

The concurrency amendment permits one to eight database workers in split
mode. Workspace locks serialize conflicting operations. Independent tool
calls can settle out of order. The controller waits for all required
outcomes and constructs context in call order. See the
[turn model](../application/tests/server-formal/AgentTurn.lean) and the
[server tests](../application/tests/m4_verification.py).

## Adopted amendment: HARNESS-LANES

Use [wire version 1](../proto/HARNESS-LANES.md), the
[protobuf schema](../proto/harness.proto), and the [vectors](../proto/vectors.json).
The sole ALPN is `harness`. CLIENT replacement uses a signed instance ID.
RUNNER authority is exclusive. The four reliable stream types carry
control, replay, tools, and RPCs. Preview datagrams may disappear.
Both SDKs follow the same framing and pairing rules. The
[Go transport amendment](../proto/HARNESS-LANES.md#go-sdk-transport)
covers stock quic-go.

A binding can select an owner-scoped OAuth or OpenAI-compatible credential.
The interactive acceptance task specifically requires direct OAuth. Local
fixtures and API-key sessions cannot establish that result.

## Defect amendment

1. Stop the affected phase. Record a minimal reproducible counterexample, expected versus actual behavior, missing guarantee and impact on source correspondence, acceptance and prior receipts.
2. Obtain explicit user approval for a named new baseline or governing contract revision. Do not edit a frozen version in place or quietly switch expectations to fit the runtime.
3. Retain the old version and history; record the new Git commit and, for frozen artifact changes, the new manifest path and SHA-256. Document the rationale, support envelope and superseded pins here.
4. Invalidate and replay affected gates, with executed receipts, before resuming. A scope change is not evidence that the old check passed.

## Adopted baseline: RELMOOR 0.0.1 publication

The first publication uses a single initial Git commit. In a test checkout
with that shape, the frozen inventory checks passed and the original pin
gate exited 128 because the historical Git commit was absent.

The owner approved the publication baseline with a SHA-256 manifest of the
same protected bytes and executable modes. The manifest was derived from
three commits in the local history archive.

| Protected inputs | Source commit |
| --- | --- |
| Lean reference, initial contract, and toolchain | `69f3867a73cd33c4ae113f80f976176a79d88bf7` |
| Base oracle | `d33893d56b71ad9334f05d7ac47f28bce0a3611a` |
| Acceptance suite and freeze registry | `5d3bb42bbfc8fe85a662f08e3e8719e126b384dd` |

The [publication manifest](../evidence/application-v1/publication-baseline.tsv)
has SHA-256 `7456d4cc7b8118c941fa7c14d8aca6d1df714936182e00c69796d02c2ea94f42`.
The gate checks this digest, the listed files, and the existing frozen
inventories. The frozen manifests and both oracle inputs remain intact.
Application verification continues to use Lean oracle 1.1.

The initial application installs as `0.0.1` on a fresh PostgreSQL 19 cluster.
Earlier development catalogs and migration scripts remain in the local
archive. The protocol starts at version 1 using the existing wire bytes,
including ALPN `harness`, the Control preface, opcodes, protobuf fields, and
signed statements. The extension's base-build `1.0` identity remains pinned to
the frozen acceptance suite.
