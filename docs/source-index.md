# Core3 research sources

The two pinned Core3 research imports and the harness report are distributed
under this repository's [Apache License 2.0](../LICENSE), as confirmed by
the owner. The versions serve different verification tasks.

## v1.1: application verification

The application audit reads the [Core3 v1.1 research archive](../toolchain/application/core3-v1.1.tar.gz).
The [SHA-256 inventory](../toolchain/application/core3-oracle-v1.1.sha256)
pins that archive, the audit script and the [application oracle](../application/tests/oracle-v11/).
This input does not replace the frozen v1.0 substrate.

The archived checkers retain defaults from their original environment.
Use [the application audit](../scripts/application/audit-corpus.sh) for
v1.1 and [the substrate audit](../scripts/gates/verify-core3.sh) for v1.0.
Both supply checkout-local `LEAN` and `PACKAGES` paths without editing
the imported files.

## v1.0: frozen substrate and harness report

The frozen corpus is in [`reference/core3-v1/`](../reference/core3-v1/). [`core3-v1.sha256`](../evidence/manifests/core3-v1.sha256) records the SHA-256 of every file, derived from the pinned Git blobs rather than the working trees. Verify it with `scripts/gates/check-freeze.sh`.

| One-time import source | Pinned identity | Included bytes |
| --- | --- | --- |
| `formal-agent` (Git metadata `.research-git/`) | Annotated tag `core3-v1.0`, tag object `31f0215152a70ad1fffb0194109cd535ff230251`, peeling to merge commit `34fb7abdcc1d7204c7989520420df4eb8a5a6d4e` | 85 flat `.lean` modules, `check.py`, `LEDGER.md`, and `LOG.md` under `formalization/core3/`; eight flat `research/synthesis/core3*.md` and five flat `research/literature/core3*.md` |
| `scheme-harness` | Commit `5e34b59eeb02dc76bf2870f264311f1c01135a3c` | [`core3-harness-report.md`](../reference/core3-v1/core3-harness-report.md) |

Total: 102 regular files, byte for byte. Core2, legacy material, generated files, Mathlib sources/cache, and source repository metadata are excluded. The source locations are provenance only. Archival links inside the frozen files may point to the original repository layout; they are not runtime dependencies or edited here.

### Recorded upstream audit

The report describes Phase 15 (`e6719c48e2fbc098b310b12a90311fe9ca8d2276`). The release includes close-out `1cd49e9aa388f7118786ee71fb7021599b56fd5e`: it adds `SplitWinnerRefinement.pubQuiescent_terminalSafe` for all finite horizons and clarifies the scope of the `pubNoQuery` witness and other v1.0 claims. Across the same 85 modules, physical Lean lines rose from 18,136 to 18,172 (+36); audited kernel declarations rose from 7,277 to 7,280 (+3, not three new theorems).

The [upstream audit log](../reference/core3-v1/formalization/core3/LOG.md) records zero warnings and only `propext` and `Quot.sound` (no `Classical.choice`), with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [theorem ledger](../reference/core3-v1/formalization/core3/LEDGER.md) describes checked statements and their scope. The [bootstrap receipt](../evidence/reports/bootstrap.md) is separate evidence; its narrow audit does not reproduce the full release count.
