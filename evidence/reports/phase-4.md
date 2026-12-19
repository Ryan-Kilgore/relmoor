# Phase 4 — validation and acceptance freeze receipt

Trusted acceptance freeze commit: `5d3bb42bbfc8fe85a662f08e3e8719e126b384dd`. SHA-256 of [`acceptance-tests.sha256`](../manifests/acceptance-tests.sha256): `2366965885c5c47fa5eaed8997622887c4907501cd8f26cc83e02c7469d52561`. Covers all 22 files under `tests/`, including fixtures, executable entrypoints, SQL demos, protocol and seed inputs.

## Independent formal executions

- `bash oracle/lean/oracle.sh build` exited 0 with 45 built modules under pinned Lean 4.35.0. `python3 -I -B oracle/lean/check.py` independently passed seven witness groups. Replayed all seven [saved queries](phase-2-oracle.jsonl) through `bash oracle/lean/oracle.sh run`, comparing the expected and actual `jq -cS` responses; diff exit 0.
- `just setup-models` reverified both pinned JARs. Reran all 11 TLC configurations with the exact flags in [Phase 2](phase-2.md), with a fresh metadata directory per config. Each exit and named result agreed, each state count matched the [recorded receipt](phase-2-tlc.jsonl), and the `SupplyLeftUnfair` lasso again contains real right activity while left stays pending. The fair mailbox/supply runs exported fresh DOT graphs with `-dump dot,actionlabels`.
- Reran all named Alloy commands with SAT4J JSON and a separate `PhysicalFirst` XML capture, using the same Phase 2 commands and fresh output paths. Compared normalized `jq -Sc` command records: exact kind, name, SAT/UNSAT, bitwidth and scope for all 16 agreed with [Phase 2](phase-2-alloy.jsonl). Both checker invocations exited 0. Key order in JSON serialization is not a semantic difference.
- `python3 -I -B models/tla/compare_lean.py "$graphs" "$graphs/RecoveryWitness.log" "$graphs/xml/PhysicalFirst-solution-0.xml"` on those new outputs exited 0: 126 mailbox and eight addressed-supply paired triples, plus the same A-applied/B-acknowledged/B-won cut across the three checkers. Removing one real `Arrive` edge from a scratch copy of the DOT graph caused exit 1 at the correspondence assertion, reporting exactly the missing accepted-work pair and successor at the initial empty store. No frozen model or input was changed.

## Validated matrix controls

All commands ran from the repository root with `python3 -I -B`.

| Command | Exit | Actual validation |
| --- | ---: | --- |
| `tests/run.py oracle` | 0 | 6,347 real baseline Lean queries, 9,524 property checks, eight seeds/64 histories/1,047 physical steps, 390 generated crossed pairs. Started a fresh Lean process for each of 13 single-output mutants. Each exact unmodified exchange first matched its positive baseline; scoped mutations altered a real response before the unchanged normal validation, then failed exactly its named obligation. |
| `tests/run.py reference` | 0 | Nine positive and 15 distinct mutated reference traces crossed a child process boundary into the same validator. Each mutant child exited 1 with its exact `VIOLATION` name. A malformed trace piped to `tests/reference_suite.py --validate partial-transition` returned exit 2 and `INFRASTRUCTURE: JSONDecodeError`, not a counted mutant. |
| `tests/run.py simulator` | 0 | 24 calls, three physical effects, no pending. Durable SQLite-backed lost receipt, hard recipient shutdown and recovery, fence, dedup, cancellation and quiescence controls. |
| `tests/run.py driver` | 0 | Genuine PostgreSQL 19.0: created stock PL/pgSQL from the staged control directory, then real separate-session isolation, queued SQLSTATE, backend termination and immediate recovery. PostgreSQL appends `extension/` to `extension_control_path`, so the fixture passes the staged sharedir root. |
| `tests/run.py absent` and `tests/run.py integration` with no harness build | 3 each | Actual `CREATE EXTENSION harness` SQLSTATE `0A000`, `extension "harness" is not available`. Neither emitted a pass or recorded a mutant rejection. |

Compared exact labels with the matrix: **17 matrix families, 28 rejected variants**; the causal-replay link check is an additional subcase. Formal cases mutate candidate behavior without editing the pinned Lean code; the strong/weak capability controls query an alternate real Lean configuration. Runtime-only controls concern observable linked traces and the external fixture, not a substituted SQL engine. This gate does not claim a tested or mutated extension binary.

## Pin verification

`git diff --exit-code` passed for bootstrap protected paths against `69f3867a73cd33c4ae113f80f976176a79d88bf7` (see Phase 0/1), oracle files and manifest against `d33893d56b71ad9334f05d7ac47f28bce0a3611a`, and `tests`, acceptance manifest and registry gate against the acceptance commit above. The new gate compared byte-for-byte to Phase 1's gate after dropping exactly the new `acceptance-tests.sha256` registry row. `sha256sum --strict --check` passed both manifest digests. `just freeze` and direct `scripts/gates/check-freeze.sh` both exited 0: `PASS: core3-v1 (102 files)`, `PASS: lean (8 files)`, `PASS: tests (22 files)`.
