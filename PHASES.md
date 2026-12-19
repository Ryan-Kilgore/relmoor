# Sequential implementation gates

Bootstrap imports the reference, proves SHA-256 integrity, provisions checkout-local Lean and runs a narrow Mathlib-using audit. It does not complete Phase 0. Follow [CONTRACT.md](CONTRACT.md), [AGENTS.md](AGENTS.md) and the [verification matrix](docs/verification-matrix.md).

## Advancing a phase

Use [phase-status.json](evidence/manifests/phase-status.json) as the index into executed receipts. Each `bootstrap` or `phases["0".."6"]` entry has `status` and `evidence` (repo-relative receipt paths). Advance only after the predecessor is `completed`. Change `not_started` to `in_progress` when beginning; `blocked` and `completed` require actual evidence. A block records the failing result and missing prerequisite, not a passed or skipped gate. On resumption, read the tracker and receipts rather than relying on chat. Receipts record exact commands, inputs and tool pins, exit/result or witness and durable artifact references; keep relevant traces without committing bulky transient output.

Before advancing, run `scripts/gates/check-freeze.sh` and verify all active trusted pins per [decisions](docs/decisions.md). Do not retroactively weaken or rewrite prior artifacts. Paths listed below are the phase's write scope; evidence and the tracker are maintained throughout.

## Phase 0 — Reference baseline

**Writes:** `evidence/` only. Run the freeze gate and `scripts/gates/verify-core3.sh` with no module arguments. Use the checkout-local toolchain. Require exit 0, 85 audited modules, 7,280 summed audit declarations, zero warnings, and the checker's transitive axiom gate. Record actual stdout/stderr and counts. If the pinned setup does not reproduce the baseline, block; bootstrap's `Retention` smoke is not a substitute.

## Phase 1 — Executable Lean oracle

**Writes:** `oracle/lean/`, oracle freeze manifest/registration, evidence. Build a thin versioned JSONL adapter over the consumer surface: `FenceTags`, `Retention`, `Mailbox`, `MailboxDurable`, `RemoteDelegation`, `PublicEvidence` (including `DurableInFlight`), `SplitWinnerRefinement`, and `CompositionalCert`. Transitive imports are expected; do not expose the research solvers. Expose model ID, permitted commands, paired successor enumeration, public-evidence stop checks and trace validation. Execute representative positive and negative traces with pinned Lean. Freeze the validated files with `evidence/manifests/oracle-lean.sha256`, gate registration and a trusted Git commit.

## Phase 2 — Formal crossover

**Writes:** `models/tla/`, `models/alloy/`, `docs/model-crossover.md`, repo-owned model tool pins/provisioning and evidence. Provision the pinned checkers with `scripts/setup-model-toolchain.sh`. Run TLA+ checks for interleavings, crashes, timeout/reclaim and addressed supply with explicit fairness, and matched unfair counterexamples. Run Alloy checks of identity, ownership, delegation and reservation bounds with stated scopes, witnesses and countermodels. Use [the crossover mapping](docs/model-crossover.md) for states, commands, paired outcomes and evidence; record differences and limitations. Bounded checks are not equivalence or production correctness and depth-first safety alone is not a temporal pass.

## Phase 3 — Independent verification suite

**Writes:** `tests/`, `docs/verification-matrix.md` and evidence. Define one versioned JSONL test-driver protocol in `tests/protocol/`, mapping to the extension's internal SQL, roles, transaction/session boundaries and controlled recipient simulator. The driver calls real PostgreSQL backends for integration and does not implement Core3 decisions. Put all authoritative suite inputs, SQL demos, build entrypoints, seeds and mutant controls in `tests/`. Use the oracle and belief sets for unit, contract, countermodel, property, stateful, concurrency, crash/recovery, behavior, e2e, stress and mutant checks. Test matrix runtime-specific obligations as such. Define the one-operation/two-worker/one-recipient scenario, atomic rollback, pinned revisions, no-dispatch replay and three same-build SQL compositions. Demonstrate trace/fixture/generator paths run independently of the native binary; absence must not pass, skip or count as mutant rejection.

## Phase 4 — Validate and freeze verification

**Writes:** `tests/` until frozen, `docs/verification-matrix.md`, acceptance freeze manifest/registration and evidence. Independently rerun formal/oracle trace checks. Exercise fixture triggers, generators and positive trace/reference controls. Validate positive and negative reference traces for runtime-only obligations without attributing them to Lean. Show that the suite rejects an absent extension for the expected reason and separately rejects every mutant at a named obligation. A harness crash is not mutant detection. Freeze the validated suite, protocol and SQL demos with `evidence/manifests/acceptance-tests.sha256`, registration and a trusted Git commit. The Phase 1 oracle remains pinned.

## Phase 5 — Implement and load the extension

**Writes:** `extension/`, repo-owned PostgreSQL provisioning and evidence. Provision PostgreSQL 19 and matching server headers with `scripts/setup-postgres.sh`. Build a server-loadable C++ `MODULE` target with `extension/CMakeLists.txt` and Ninja, using the pinned `pg_config` to locate headers and install destinations. Package `extension/harness.control` and versioned install SQL in `extension/sql/`. Prove `CREATE EXTENSION harness` and load/execute through the frozen suite on the pinned server. Exercise separate-session commit/rollback and stale-authority rejection, worker/backend and server restart/recovery, recipient fault injection, and the matrix race/recovery case. Demonstrate pinned revisions, causal queryable evidence and recorded replay without redispatch. Run the coding/ReAct, durable and recursive/delegating SQL compositions in order against the same binary digest. No mocked database, standalone harness, direct library invocation or paradigm-specific native branch passes this gate.

## Phase 6 — Harden and complete

**Writes:** extension/build paths, review and evidence. Require clean ASan+UBSan and a separate clean TSan run, instrumenting the server/module as needed. Execute fuzzing with recorded seeds, regression suite and real PostgreSQL crash/concurrency stress. Independent review against the contract and watchdog verifies database-enforced authority/projections, common native primitives and declarative behaviors. Look for avoidable wire hops, serialization, allocation, copying, scheduling hops, broad locks and full-history scans.

Declare workloads, environment and methodology before profiling. Record throughput and commit-latency distributions under one and concurrent workers, round trips, lock waits, WAL/flush, claim/settle and scheduling costs, memory/allocations, and recovery and replay costs. Record measured results rather than invented targets. Run the final freeze gate and verify trusted pins. No completion claim until every applicable gate has passing evidence; no silent skips.
