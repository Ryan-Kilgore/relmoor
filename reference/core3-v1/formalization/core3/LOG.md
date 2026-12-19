# Core3 verification

Commit subjects identify the source revisions; no declaration or fingerprint locks. Run `python3 formalization/core3/check.py` from the repository root. With module names it builds just their transitive closure. Every compilation uses fresh temporary output, the absolute Lean 4.35.0 binary and installed package oleans; no Lake invocation or package fetch. The checker audits transitive axioms of the current module's declarations, not an enumerated theorem list.

## Build the guarded arena spine and separate crash objectives

`check.py Crash Contracts Simulation`: **PASS, eight fresh modules**. This is the full Lean tree at this checkpoint. Checked category, both coalgebra lifts, contract functor, Moore finality, four pointed witnesses, finite traces, maximal extension, safety fixed point and terminal/compulsory split. Protected core2 diff clean. No writes to the pinned project; the three configuration mtimes were unchanged. The pre-existing toolchain README edit is outside this check.

## Enforce the choice-free boundary and verify executable source oracles

The earlier checkpoint `6f3f68a793` used the **old** allowed axiom set, including `Classical.choice`. Before the requirement changed, the full 15-module experiment passed (1,736 Lean lines). This was a kernel acceptance result, not computability. In particular `#print axioms` reported `[propext, Classical.choice, Quot.sound]` for both `game_winning` and `winning_down`. An isolated probe on `inferInstance : CompleteLattice (Set (Set S))` reported the same three; generic `OrderHom.le_gfp` alone reported `propext`. A transitive scan also found choice in maximal extension, strategy extraction, disclosure, coalgebra instances and schedule proofs. The tightened checker rejected even the old `rfl` theorem on `Fintype.card`: `Fintype.elems` itself depends on choice at this pin.

**Disposition:** the [classical comparison](../../research/experiments/core3-classical/) is retained as rejected research evidence, not an alternative implementation, oracle, dependency or frozen-reference gate. No checker switch permits `Classical.choice`. The guarded category's associativity now uses explicit middle witnesses, the finite-memory theorem transports an explicit numbering, and the obstruction only imports concrete prefix semantics. The executable oracles take enumerated rows and supplied controllers. See [the verdict](../../research/synthesis/core3.md) for the change in scope.

**Strict release command:** `python3 formalization/core3/check.py` → **PASS: 10 fresh modules**, 436 kernel declaration audits, including generated declarations; only `propext` and `Quot.sound` permitted. `ChoiceBoundary.extraction_implies_choice` reports **no axioms**. The independent source relation tests returned `true, false`; bounded/initial oracle tests `true, false, true, false`; inductive certificate tests `true, false`. Correctness is by proof, not by these evaluations. Protected core2 diff clean; no regular file in the pinned project had an mtime later than the creation of the core3 tree. No older project replay, dependency resolution or code fetch.

## Phase 1: finite synthesis, numbered memory and certificate transport

**Derived (Lean-checked).** From base `63a11aace5`, `python3 formalization/core3/check.py` passed **17 fresh modules and 693 transitive kernel declaration audits**, under the unchanged Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` verifier. Only `propext` and `Quot.sound` are allowed; no `Classical.choice` or comparison imports. `Synthesis.lean` is the 343-line finite baseline. The completeness, closure, transport and benchmark proofs are separate flat modules. `git diff --quiet -- formalization/core2/` passed against `.research-git`. The pinned toolchain project and pre-existing research edits, including `STATUS.md`, were left untouched.

**Execution evidence.** Before proving the synthesis laws, bit launch evaluated to `some (true, 3)` with injective reports and `none` with erasure. The final run repeated those outcomes, printed `(5, some (true, 3))` for total belief count and the numbered certificate after GameMap transport, `[some (true, 1), some (true, 1), some (true, 1), none]` for the three pairs and the triple, and `(none, some (true, 2))` for the exact versus incomplete successor tables. These outputs are also covered by kernel proofs; acceptance on the incomplete table does not imply source safety.

[Phase 1 research status, proofs and next source-adapter obligation](../../research/synthesis/core3-synthesis.md)

## Phase 2: disclosure-driven tractability

**Derived (Lean-checked).** Starting at `485c2f0`, the closed `Nat` arena regression first passed in the 17-module tree and was committed as `324ecb1ea6`. The final `python3 formalization/core3/check.py` passed **27 fresh flat modules, 1,053 transitive kernel declaration audits**, warning-free, using Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The only allowed axioms are `propext` and `Quot.sound`; zero declarations depend on `Classical.choice`. Both working and staged `git diff --quiet -- formalization/core2/` passed against `.research-git`. No dependency resolution, edits to the pinned toolchain, or edits to pre-existing research changes.

**Execution evidence.** At 3, 4, 6, and 8 states the explicit candidate counts were 7, 15, 63, and 255; final and peak antichain width was 2, 3, 5, and 7 in each reporting mode. Both paths took two passes with revealing reports and three with erasure. The revealing certificates passed, while erased launches returned no controller. The [complete benchmark table](../../research/synthesis/core3-complexity.md#antichain-synthesis-c) reports modes and certificate pairs separately. Kernel proofs also cover the closed-Nat transport, oversized entrance, factored countermodels, finite code search, and the two-mode upper and one-mode lower for bit launch.

**Tool boundary.** Lean checks finite executable agreement and source-relative safety. The cover and memory complexity reductions are paper arguments using the [inspected primary sources](../../research/literature/core3-complexity.md); SAT/SMT or bounded model checking would not prove their asymptotic statements and was not used. The external-source correspondence and a linear-time safety worklist remain separate from this phase.

## Phase 3: terminal diagnostics and DA0 source correspondence

**Derived (Lean-checked).** From `f8c822d60b`, `python3 formalization/core3/check.py` passed **36 fresh flat modules and 1,760 transitive kernel declaration audits**, warning-free. Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` were used offline; only `propext` and `Quot.sound` are allowed. No declaration uses `Classical.choice`; no legacy proof modules were imported. The staged and working `formalization/core2/` diffs were clean. The inherited synthesis, antichain, bounded-disclosure and factored-disclosure checks passed.

**Execution evidence.** The direct crash cut returned `some true`, and the empty, lossy and unreliable-handoff variants returned `none`. DA0's carriers have 11 and 29 states at budgets one and two. Its width-one checks returned `(false, true)` for global observation-cell bound and singleton preservation. At `H=1` both starts passed certificates with one mode and six pairs on the full menu, and three modes and eight pairs on the completion-only menu. The known-start exact-belief run evaluated to three modes and three pairs; the numbered merge checked with two modes and the same three physical/memory pairs in count. The omission countermodel certifies only on the broken table. See the [Phase 3 research record](../../research/synthesis/core3-phase3.md) for ceiling widths, the source trust boundary, and the stochastic next cut.

**Axiom boundary.** The concrete merge uses decidable propositional equality on `Fin 2`, not the imported Boolean comparison whose transitive proof uses choice. The range enumeration uses an audited constructive duplicate-freedom proof. No dependency resolution or change to the pinned toolchain was needed.

## Phase 3.5: finite forced termination

**Derived (Lean-checked).** From `a9d0ae9cd3`, `python3 formalization/core3/check.py` passed **42 fresh flat modules and 2,025 transitive kernel declaration audits**, warning-free. Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` were used offline. Only `propext` and `Quot.sound` are permitted; no choice, admission, native oracle, or legacy proof import. The working and staged `formalization/core2/` diffs were clean. Pre-existing research edits and the pinned dependencies were left untouched.

**Execution evidence.** DA0 at `H=1` on the query-first full menu gave one safety mode and six pairs with a query loop. Both progress solvers gave rank 1 at `service` and rank 0 at the two truthful stops (three modes with six explicit or eight antichain pairs). At `H=2`, 29 states, the safety run gave one mode and 21 pairs with a query loop; the progress antichain gave four layers with 2, 11, 18, and 26 ceilings, and an accepted bound of 3 (nine reachable modes, 43 pairs). Both crash-cut runs certified `attempt` then `unknown`, and rejected an empty report menu. [Progress proof and worklist scope](../../research/synthesis/core3-progress.md).

**Axiom boundary.** The first-match bound uses structural induction with `List.findIdx_cons`; the imported `List.findIdx_eq` transitively uses choice in this toolchain. The no-report proof likewise uses list cases rather than `List.eq_nil_iff_forall_not_mem`. The optional indexed worklist is paper-level only; its counter, queue and reverse-index invariants were not mechanized.

## Phase 4: optional finite-rational probability

**Derived (Lean-checked).** From `eec6bbc392`, `python3 formalization/core3/check.py` passed **52 fresh flat modules and 2,477 transitive declaration audits** (452 new), warning-free. Lean 4.35.0 and pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` were used offline. Only `propext` and `Quot.sound` are permitted; no declaration depends on `Classical.choice`. No legacy probability imports, rational library, or dependency resolution. Working and staged `formalization/core2/` diff gates passed. Phases 0–3.5 and pre-existing dirty and untracked research files were left untouched.

**Execution evidence.** The equal-support escalation evaluations reduced to `9/10` (passes `4/5`) and `1/10` (fails); both are not sure. Separate DA0 `by decide` gates derive `401/850` and `359/670` from the instrument before the lift. From the rank-one controller, the two evaluated triples `(any truthful stop, stop true, stop false)` were `(1, 401/850, 449/850)` and `(1, 359/670, 311/670)`. The sure guarantee is proved by transporting the accepted rank certificate then applying exact support agreement, independently of the report evaluations.

[Phase 4 semantics and proof boundaries](../../research/synthesis/core3-probability.md) · [Primary-source inspection and access limits](../../research/literature/core3-probability.md).

## Phase 5: finite-history schedulers and coupling transport

**Derived / Refuted (Lean-checked).** From `d2ce47b`, `python3 formalization/core3/check.py` passed **57 fresh flat modules and 2,743 transitive declaration audits**, warning-free. Lean 4.35.0 and pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` were used offline. Only `propext` and `Quot.sound` are permitted; no `Classical.choice`, legacy imports, or new dependencies. Working and staged `git diff --quiet -- formalization/core2/` passed. Pre-existing dirty and untracked research files were not part of the change.

**Evidence.** The full audit checks schedulers at arbitrary histories, greedy attainment, coupling transport, support/Dirac bridges, and the initial-mixture and reduction laws. The split-mass witness certifies `1/2` on both kernels with a non-diagonal joint. The inherited escalation evaluations still report `9/10` and `1/10`; the new map exists only in the increasing direction at the pinned interface. The inherited DA3 evaluations still report `(1, 401/850, 449/850)` and `(1, 359/670, 311/670)` for `(any truthful stop, stop true, stop false)`; both pointed quantitative directions are now excluded at the pinned interface. The Dirac-lift countermodel separates terminal truth from physical readiness.

[Phase 5 synthesis](../../research/synthesis/core3-coupling.md) · [Source inspection and access limits](../../research/literature/core3-coupling.md).

## Phase 6: three-bucket contracts

**Derived / Refuted (Lean-checked).** From `d12871c`, `python3 formalization/core3/check.py` passed **63 fresh flat modules and 3,516 transitive declaration audits**, warning-free. Absolute-path Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` were used offline, with only `propext` and `Quot.sound` allowed. No legacy imports or toolchain changes. Both staged and working-tree `git diff --quiet -- formalization/core2/` gates passed. Pre-existing research edits, including `STATUS.md`, remain outside the change.

**Execution evidence.** Readback and no-readback synthesis accepted at ranks 2 and 1; only the latter reports `unknown` at the shared timeout. Retry at `r=2` evaluated to `(7 states, rank 2, accepted)`, and the rank certificate is proved for all `r`. Fence at `h=2,3` evaluated to `(4 states, rank 1, 3 modes)` and `(8 states, rank 2, 6 modes)`, both accepted. At `(m,c)=(2,1)`, retention covered 12 states; the rank-1 policy probes identity 0 and reports `unseen` or `evicted` according to the reply.

**Constructive boundaries.** Finite table equality computes through Boolean cells and compares finite indices via natural values or constructive propositional equality. Retention membership scans natural values; the imported generic membership decision can select choice-dependent `Fin` Boolean equality. Proofs inside `isTrue`/`isFalse` do not obstruct kernel computation of the synthesized probes. The pigeonhole proof uses no cardinality API. The strengthened reverse escalation obstruction allows arbitrary command, reply, and diagnosis translations. The optional composite was not attempted.

[Three-bucket synthesis](../../research/synthesis/core3-contracts.md) · [S104–S108 and source access limits](../../research/literature/core3-contracts.md).

## Phase 7: bounds, composition, and converse

**Derived / Refuted (Lean-checked).** From `d8135e0`, `python3 formalization/core3/check.py` passed **67 fresh flat modules and 4,041 transitive kernel declaration audits**, warning-free. The audit used absolute-path Lean 4.35.0 and offline Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; only `propext` and `Quot.sound` are allowed. Working and staged `git diff --quiet -- formalization/core2/` passed. The source check also found no `omega`, `Init.Data.Rat`, or `core2` import in Core3. Pre-existing edits, including `STATUS.md`, and the reference-only tag note were left untouched.

**Execution evidence.** The unchanged retry-budget slice at `r=2` reports seven states, rank two, accepted. Concrete readback and holder probes retain their Phase 6 ranks. Receipt-only retention at `(m,c)=(2,1)` enumerates three store states and accepts both probe and submit at rank one. Modular routing at `(H,D,M)=(2,1,3)` accepts at rank one with two live slots and one rejection. The complete crash controller at `r=2` enumerates 16 physical states (including bad states), with certified rank three. Crash ⊗ fence accepts rank two: stale retry stops inconclusively, live acknowledgment stops done, and both timeout classes continue to readback. The one-identity exact-dedup witness accepts rank two; the lower bounds quantify over controllers, not solver samples.

**Axiom boundary.** The retention classifier tests natural values; no lifetime bits enter store equality or certification. The tag threshold uses natural arithmetic and neither decision branch of the impossibility requires choosing a witness from an unenumerated set. The subset lower uses indices into a constructive duplicate-free enumeration and searches the finite query alphabet for a disagreeing cell. No new primary source, toolchain change, or dependency resolution.

[Phase 7 synthesis](../../research/synthesis/core3-contracts.md#phase-7-bounds-composition-and-converse--2026-11-22) · [S104–S108](../../research/literature/core3-contracts.md).

## Phase 8: source-enforced bounds and retention obstruction

**Derived / Refuted (Lean-checked).** From `d36e6af`, `python3 formalization/core3/check.py` passed **68 fresh flat modules and 4,300 transitive declaration audits**, warning-free. Absolute-path Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` were used offline; only `propext` and `Quot.sound` are allowed. Working and staged `git diff --quiet -- formalization/core2/` passed; no legacy or rational imports or prohibited proof shortcuts were added. No changes to the pinned toolchain or pre-existing dirty files.

**Evidence and exit.** `FenceTags` has 196 audited declarations, including the uniform exact finite model, progress lift, one-shot invariant and three rule-class obstructions. `Retention` has 236, including the new exact store/ghost pairing and the proof that the empty-only policy safely executes an initial miss at every positive capacity. This refutes the requested Item 2 dichotomy. The corrected full-store boundary requires independent fresh-receipt preparation. The ordered run stopped there; `CrashComplete`, `CrashFence` and the bounded dedup proof code are unchanged. The existing rank-two crash-fence and one-identity dedup probes still pass.

[Phase 8 synthesis](../../research/synthesis/core3-contracts.md#phase-8-source-enforced-bounds-and-the-retention-obstruction) · [Primary-source comparisons](../../research/literature/core3-contracts.md#phase-8--split-checks-and-tag-wraparound).

## Phase 8b: sharpened source contracts

**Derived / Refuted (Lean-checked).** From `a47f2440fb`, `python3 formalization/core3/check.py` passed **70 fresh flat modules and 4,753 transitive declaration audits**, warning-free. The run used absolute-path Lean 4.35.0 and pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` offline. Only `propext` and `Quot.sound` are allowed. Staged and working-tree diffs were clean for `formalization/core2/` and `FenceTags.lean`; the pinned dependencies and pre-existing dirty paths were left untouched.

**Cleanup:** removed `CrashComplete.Obs.crashRecovered`; it had exactly the same pre- and post-effect successor pairs as `timeout`.

**Evidence.** The retention proof crosses the participant-to-policy boundary on actual receipt and submit edges. The race keeps both negative-readback endpoints, while the modular fence proof keeps all in-window replacements and expiry paired with the timeout. The old retry-first bounds survive; one-step early recovery and the bounded dedup minimum are proved directly. Nat dedup has finite branching but no finite exact closed presentation. The enumeration proofs use explicit list membership constructors; broad simplification on the two new dedup proofs was rejected by the axiom audit.

[Phase 8b synthesis](../../research/synthesis/core3-contracts.md#phase-8b--completing-the-source-contracts) · [Theorem ledger](LEDGER.md#phase-8b-sharpened-source-contracts).

## Phase 9: shared-state composition and conditional discharge

**Derived / Refuted (Lean-checked).** Base `cbf945f479`. The focused `python3 formalization/core3/check.py SharedObligationExamples` run printed `PASS: 8 fresh modules; transitive axiom audit`. The new modules accounted for 53 (`SharedCompose`), 48 (`Obligation`), and 92 (`SharedObligationExamples`) declarations. Kernel proofs evaluate both initial certificate checks to `true` on the same model and controller, apply the joint-invariant theorem, and exhibit a defer/release/serve path.

**Release gates.** `python3 formalization/core3/check.py` used Lean 4.35.0 and the unchanged offline Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. The transitive audit allows only `propext` and `Quot.sound`; no declaration depends on `Classical.choice`. Exact checker receipt and exit summaries:

```text
PASS: 73 fresh modules; transitive axiom audit
Core3 checker: exit 0
Audit summary: 73 modules; 4946 declarations; 0 warnings
git diff --quiet formalization/core2/: exit 0
git diff --cached --quiet -- formalization/core2/: exit 0
```

[Phase 9 contracts](../../research/synthesis/core3-contracts.md#phase-9-shared-state-composition-and-conditional-discharge) · [Theorem ledger](LEDGER.md#phase-9-shared-state-composition-and-conditional-discharge).

## Phase 10: projected observers and durable crash boundaries

**Derived / Refuted (Lean-checked).** Base `91bb5bc6df`, Lean 4.35.0, unchanged offline Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. `ProjectedController` checks the two-secret separation against arbitrary local and scheduler carriers. `CrashBoundary` lifts exact rows and durable invariants; the finite witness loses a volatile invariant. The composed smoke checks both certificates on the same finite table, extracts both source guarantees, and exhibits a path that clears a true cache flag before a truthful stop.

**Release gates.** The command `python3 formalization/core3/check.py` audits transitive axioms of every declaration, allowing only `propext` and `Quot.sound`. Exact checker receipt and exit summaries:

```text
PASS: 76 fresh modules; transitive axiom audit
Core3 checker: exit 0
Audit summary: 76 modules; 5128 declarations; 0 warnings
git diff --quiet formalization/core2/: exit 0
git diff --cached --quiet -- formalization/core2/: exit 0
```

[Phase 10 contracts](../../research/synthesis/core3-contracts.md#phase-10-projected-observers-and-durable-crash-boundaries) · [Theorem ledger](LEDGER.md#phase-10-projected-observers-and-durable-crash-boundaries).

## Phase 11: environment crashes and the FIFO mailbox

**Derived / Refuted (Lean).** Base `85eea12`, Lean 4.35.0 and the unchanged offline Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. This phase checks the environment-reset lift, the one-mode durable-state family, mutation and guard removal in the projected gate, the parametric FIFO service bound, the strict-priority starvation family, and durable mailbox safety versus volatile loss. The `(2,1)` FIFO and crash certificates use the existing initial checkers. Pre-existing edits, including `STATUS.md`, are out of scope.

`python3 formalization/core3/check.py` allowed only `propext` and `Quot.sound`; no declaration used `Classical.choice`. Exact checker receipt and gate summaries:

```text
PASS: 78 fresh modules; transitive axiom audit
Core3 checker: exit 0
Audit summary: 78 modules; 5529 declarations; 0 warnings
git diff --quiet formalization/core2/: exit 0
git diff --cached --quiet -- formalization/core2/: exit 0
```

[Phase 11 contracts](../../research/synthesis/core3-contracts.md#phase-11-environment-crashes-and-the-fifo-mailbox) · [Theorem ledger](LEDGER.md#phase-11-environment-crashes-and-the-fifo-mailbox).

## Phase 12: durable inbox and restricted delegation

**Derived / Refuted (Lean).** Base `2e5e05b`, Lean 4.35.0 and unchanged offline Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. `MailboxDurable` reuses the exact shared mailbox rows and keeps FIFO order and rank through environment crashes; arbitrary-controller safety and conditional service bounds are separate from the finite `(2,1)` certificates. `Delegation` checks both run and cancel intents on one strictly projected policy and table. Actual parent join replies, durable revocation, the volatile-revoke orphan, and the unfenced matched-cut impossibility are checked. Pre-existing edits, including `STATUS.md`, are out of scope.

`python3 formalization/core3/check.py` allowed only `propext` and `Quot.sound`; no declaration used `Classical.choice`. Exact checker receipt and gate summaries:

```text
PASS: 80 fresh modules; transitive axiom audit
Core3 checker: exit 0
Audit summary: 80 modules; 5896 declarations; 0 warnings
git diff --quiet formalization/core2/: exit 0
git diff --cached --quiet -- formalization/core2/: exit 0
```

[Phase 12 contracts](../../research/synthesis/core3-contracts.md#phase-12-durable-inbox-and-restricted-delegation) · [Theorem ledger](LEDGER.md#phase-12-durable-inbox-and-restricted-delegation).

## Phase 13: public projection and the non-atomic remote effect boundary

**Scope.** Base `b190d5f`; Lean 4.35.0 and unchanged offline Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. The public-projection laws use arbitrary memory types. The remote model separates durable local authority, durable recipient effects, and the crash-erased channel. Its all-key safety induction is independent of the launch-key-`0` finite certificates; both definite reports have actual four-edge stopping witnesses for every launch key. Phase 11–12 theorem statements and pre-existing dirty files are out of scope.

**Release gates.** `python3 formalization/core3/check.py` allowed only `propext` and `Quot.sound`; no declaration used `Classical.choice`. Exact checker receipt and gate summaries:

```text
PASS: 81 fresh modules; transitive axiom audit
Core3 checker: exit 0
Audit summary: 81 modules; 6289 declarations; 0 warnings
git diff --quiet formalization/core2/: exit 0
git diff --cached --quiet -- formalization/core2/: exit 0
```

[Phase 13 contracts](../../research/synthesis/core3-contracts.md#phase-13-public-projection-and-the-non-atomic-remote-effect-boundary) · [Theorem ledger](LEDGER.md#phase-13-public-projection-and-the-non-atomic-remote-effect-boundary).

## Phase 14: public evidence, local certificates, and two-child delegation

**Scope.** Base `edf94b9`; Lean 4.35.0 and unchanged offline Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. Exact public-history correctness is shared by the volatile-wire and durable-recipient-slot models. The local checker enumerates one peer at a time; the rank proof uses the other peer's safety guarantee, not its progress. The two winner reports are reached through concrete projected paths with independently updated durable credits. Existing Lean modules and pre-existing dirty files are out of scope.

**Release gates.** `python3 formalization/core3/check.py` allowed only `propext` and `Quot.sound`; no declaration used `Classical.choice`. Exact checker receipt and gate summaries:

```text
PASS: 84 fresh modules; transitive axiom audit
Core3 checker: exit 0
Audit summary: 84 modules; 6934 declarations; 0 warnings
git diff --quiet formalization/core2/: exit 0
git diff --cached --quiet -- formalization/core2/: exit 0
```

[Phase 14 contracts](../../research/synthesis/core3-contracts.md#phase-14-public-evidence-local-certificates-and-two-child-delegation) · [Theorem ledger](LEDGER.md#phase-14-public-evidence-local-certificates-and-two-child-delegation).

## Phase 15: executable local obligations and split winner atomicity

**Scope.** Base `58cca93`; Lean 4.35.0 and unchanged offline Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. The executable local rank checker and both composition witnesses have non-`Unit` private plant state in their instances. The split source reuses the actual recipient guard and the environment crash lift. Its concrete witnesses exercise retry, first-applier/winner divergence, held credit after loss, and both definite stops with quiescent evidence. The arbitrary-key invariant is independent of the finite, key-`0` completion certificates.

**Release gates.** `python3 formalization/core3/check.py` allowed only `propext` and `Quot.sound`; no audited declaration depended on `Classical.choice`. Exact checker receipt and gate summaries:

```text
PASS: 85 fresh modules; transitive axiom audit
Core3 checker: exit 0
Audit summary: 85 modules; 7277 declarations; 0 warnings
git diff --quiet formalization/core2/: exit 0
git diff --cached --quiet -- formalization/core2/: exit 0
```

[Phase 15 contracts](../../research/synthesis/core3-contracts.md#phase-15-executable-local-obligations-and-split-winner-atomicity) · [Theorem ledger](LEDGER.md#phase-15-executable-local-obligations-and-split-winner-atomicity).

## Core3 v1.0 close-out

**Scope.** Base `e6719c4`; Lean 4.35.0 and unchanged offline Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. Added `SplitWinnerRefinement.pubQuiescent_terminalSafe` (all finite horizons `n`, via `public_terminalSafe_iff_justified_at` and `pubQuiescent_justified`), tightened the `pubNoQuery` wording (`always-none`, fixed guessing policy at horizon `6`), and recorded the Phase 15 private-state rank constancy and accepted v1.0 scope items in `LEDGER.md` and `core3-contracts.md`.

**Release gates.** `python3 formalization/core3/check.py` allowed only `propext` and `Quot.sound`; no audited declaration depended on `Classical.choice`. Exact checker receipt and gate summaries:

```text
PASS: 85 fresh modules; transitive axiom audit
Core3 checker: exit 0
Audit summary: 85 modules; 7280 declarations; 0 warnings
git diff --quiet formalization/core2/: exit 0
git diff --cached --quiet -- formalization/core2/: exit 0
```
