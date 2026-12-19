# Phase 0 — reference baseline receipt

Trusted bootstrap commit: `69f3867a73cd33c4ae113f80f976176a79d88bf7`. `git diff --exit-code` against that commit returned 0 for `reference/core3-v1/`, `evidence/manifests/core3-v1.sha256`, `scripts/gates/{check-freeze,verify-core3}.sh`, `scripts/{core3-toolchain,setup-core3-toolchain}.sh`, `toolchain/core3/`, and `CONTRACT.md`.

From the repository root, `env PATH=/usr/bin:/bin scripts/gates/verify-core3.sh` exited 0 with repo-local Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and the Mathlib package commits in [`lake-manifest.json`](../../toolchain/core3/lake-manifest.json). See the [complete combined stdout/stderr](phase-0-audit.log).

```text
PASS: core3-v1 (102 files)
PASS: 85 fresh modules; transitive axiom audit
```

Counting the `kernel audit: N declarations` lines and warnings in the captured output gave 85 modules, 7,280 summed declarations, and zero warnings. The unchanged checker allowed only `propext` and `Quot.sound`. This reproduces the full release audit; it does not verify an executable oracle or the extension.
