# Bootstrap receipt

This receipt covers repository setup, not the extension or a future phase. Commands ran at the repository root except for the isolated fixture invocations described below.

## Provenance and freeze

- `git init -b main` initialized a normal Git root. The annotated `core3-v1.0` tag and peeled commit were independently resolved before exporting pinned Git blobs. See [source-index.md](../../docs/source-index.md) for both inputs and the difference between the Phase 15 report and v1.0. Both source repositories were read only.
- `sha256sum --strict --check --quiet evidence/manifests/core3-v1.sha256`: exit 0. `wc -l reference/core3-v1/formalization/core3/*.lean`: `18172 total`. `scripts/gates/check-freeze.sh`: exit 0, `PASS: core3-v1 (102 files)`.
- `git check-attr text filter ident working-tree-encoding -- reference/core3-v1/formalization/core3/check.py`: `unset`, `unset`, `unset`, `unspecified`. `git check-ignore --no-index .local/core3/lean/bin/lean build/harness.so .env`: all three listed. `git check-ignore --no-index reference/core3-v1/formalization/core3/check.py evidence/manifests/core3-v1.sha256 tests/protocol/schema.json`: exit 1, no paths.
- A temporary copy of the gate and intact corpus passed when invoked from `/`. One byte appended to its `check.py`, removing `check.py`, adding `reference/core3-v1/extra`, and replacing `check.py` with a symlink to the correct bytes each produced exit 1: respectively `SHA-256 digest mismatch`, `missing frozen file`, `unexpected file in frozen tree`, and `symlink`. In the intact fixture without local tools, `scripts/gates/verify-core3.sh Retention` exited 1 with `Core3 toolchain is not ready; run scripts/setup-core3-toolchain.sh from the repository root.`

## Checkout-local Lean smoke

With a freshly created empty fixture home, using `env -i HOME="$fixture/home" PATH=/usr/bin:/bin "$root/scripts/setup-core3-toolchain.sh"`, provisioning exited 0. The official Lean archive digest was `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`; Lean reported `4.35.0`, build `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Lake fetched Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and all eight inherited revisions in the [lock](../../toolchain/core3/lake-manifest.json); that lock's inherited entries were independently compared with the pinned upstream manifest. Mathlib's cache reported `Decompressed 590 file(s)` and setup finished with `PASS: repo-local Lean 4.35.0 and pinned Mathlib cache (7 direct imports)`.

From the fixture cwd, `env -i HOME="$fixture/home" PATH=/usr/bin:/bin "$root/scripts/gates/verify-core3.sh" Retention` exited 0. No personal Lean/Lake setup or neighboring research cache was used. Relevant exact output:

```text
PASS: core3-v1 (102 files)
...
Retention
...
kernel audit: 268 declarations
PASS: 24 fresh modules; transitive axiom audit
```

Ellipses omit pinned package HEADs, per-module output and the Retention example value. The 268 declarations are from `Retention` itself, not the whole closure. Pointing the fixture's `.local/core3` at the valid provisioned checkout and invoking the fixture's verifier exited 1 with `out-of-checkout toolchain path`. The real freeze gate still reported `PASS: core3-v1 (102 files)` afterward. **The full 85-module release audit was not run here**; its 7,280-declaration count is upstream evidence until Phase 0 reruns it.

## OMP and future gate readiness

`omp --version`: `omp/19.1.0`. `omp config list --scope=project --json` returned exactly the keys below. `omp config get <key> --json` resolved the same values:

| Key | Value |
| --- | --- |
| `goal.enabled` | `true` |
| `advisor.enabled` | `true` |
| `task.autoParallel` | `suggest` |
| `task.maxConcurrency` | `4` |
| `task.isolation.enabled` | `true` |
| `task.isolation.apply` | `false` |

`omp --help` confirmed `--goal=<value>` (interactive, no positional prompt), `--resume` and `--restore`; no run was launched. No advisor role or credentials were configured. TLC is installed on the bootstrap host; project model pins and temporal execution remain a Phase 2 prerequisite. Matching PostgreSQL server, `pg_config`, server headers and PGXS remain a Phase 5 prerequisite; no server was started or loaded. See [toolchain.md](../../docs/toolchain.md) and [open questions](../../docs/open-questions.md).

Cross-checked [contract](../../CONTRACT.md) and [architecture](../../docs/architecture.md) for transactional authority versus external work, and [phases](../../PHASES.md), [matrix](../../docs/verification-matrix.md) and [goal](../../GOAL.md) for rollback/restart, immutable definition pins, replay without dispatch, and the three SQL compositions on one loaded binary. Those are documented requirements, not executed runtime checks. No extension, oracle, crossover model or acceptance-test sources were added.
