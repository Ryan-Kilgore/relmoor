# Transition ledger: what crosses the Phase 0 boundary?

Relative to [LADDER](../core2/LADDER.md), [COMPACT](../core2/COMPACT.md), [OPEN](../core2/OPEN.md) and [UNIFY](../core2/UNIFY.md), not to the entire archive. **Re-derived** and **subsumed** below are local Lean-checked claims *at the scope named in the row*. **Deferred** and **dropped** are argued scope decisions. Dropping an API does not refute its theorems. Names are under `Core3`; no old theorem is imported.

**Acceptance after the computability clarification.** This table records the experiment, not 36 passed release gates. Entries in [the classical comparison](../../research/experiments/core3-classical/) are **deferred for the choice-free implementation**, even when a theorem was re-derived in that experiment. This includes `Step1`, `Contract`, `Winning`, maximal-play extraction, general disclosure, belief lifting and schedule limits. The active source checker instead proves `SourceOracle.check_iff_safe` and `certify_sound`; no comparison module is imported. `ChoiceBoundary.extraction_implies_choice` is the no-go for unrestricted policy extraction, not a deferred Lean tactic.

| Family or obligation | Disposition | Entry point or missing obligation |
|---|---|---|
| Rung 1: paired finite paths and existential inclusion | Re-derived | `StepTrace`, `Sim.trace`, `Sim.trace_inclusion` preserve one joint endpoint witness. |
| Rung 1: two-sided step matching | Re-derived | `bisim_iff_sims`; `bisim_iff_sim_and_gameMap` additionally needs identity labels and readiness/permission hypotheses. |
| Deterministic graph matching | Re-derived | `graph_sim_iff_match`, `graph_gameMap_iff_match` (latter: total graphs, full menus, identity lens). |
| Greatest bisimilarity and quotient exactness | Deferred | Need a quotient observation contract; safety order is not behavioral equality. |
| Bounded adaptive test syntax | Dropped | No spike needs the free syntax; `Moore.history_final` gives a behavioral controller. |
| UNIFY powerset/reader plant | Re-derived | `Step1.toStep_ofStep`, `shape_map` in `Step1`; independent universes outside the bridge. |
| Observation relabeling and constant offers | Re-derived | `Step1.relabel_step`, `Step1.offer_step` identify the lifted coalgebra rows. |
| Exact two-way word image under a report | Deferred | `Sim.trace` gives inclusion, not reflection or a quotient. |
| State-dependent control and reporting | Re-derived | `Contract.ready_iff`, `Contract.toArenas`; report factors only on valid emitted target edges. |
| Fixed-endpoint control arrows | Subsumed | `GameMap.comp` and the guarded category allow relations on different state carriers, including a valid diagonal. |
| Equal-label trace refinement versus strategic refinement | Re-derived | `Reporting.forward`, `not_reverse`, `reverse_gameMap`, `not_forward_gameMap` in `Reporting`; every witness/obstruction is pointed. |
| Uniform history strategy/action translation | Re-derived | `Moore.map_comp`, `mapGame_update`, `map_finite_iff`; the same `Fin n` presentation works after translation. The original `Fintype.card` statement pulled in choice through Mathlib. |
| Sure safety: strategy semantics versus greatest fixed point | Re-derived | `winning_iff_maximal`, via actual compatible prefixes and `exists_maximal_extension`. |
| Safety transfer under observer/control maps | Subsumed | `game_winning`: target need only be nonempty and covered by the relational image; `winning_down` handles arbitrary nonempty subsets. |
| OPEN exact readout and information intervals | Deferred | Need grounded evidence and a designated readout, not merely selection of a safe move. |
| Minimum initial alphabet, ongoing control | Subsumed | `release_iff_cover` on arbitrary set-valued initial uncertainty; specialize to `Fin k` for a size test. |
| Release monotonicity under later observation refinements | Subsumed | `cover_gameMap`, `release_gameMap` allow different state sets and pointwise coverage. |
| No coarsest safe partition | Re-derived | `DisclosureObstruction.no_coarsest_safe_partition` uses ongoing loops and actual release feasibility. |
| General connected-component criterion for a greatest partition | Deferred | Witness above is not the general criterion. Need component-union certification. |
| Finite winning table, effective selector | Deferred | Need finite encodings, terminating computation and correctness; existential strategy selection is not an algorithm. |
| Bit launch and erasure | Subsumed | `BitLaunch.winning_iff_injective`, `refinement_pointed`, `no_pointed_reverse` (in `BitLaunch`); excludes arbitrary pointed game maps. |
| Reachable belief construction | Re-derived | `Belief.winning_iff`: singleton of the initial information state in the perfect-information arena, versus the entire original uncertainty set. |
| Belief arrow laws | Re-derived | `Belief.lift_comp`, `lift_id`, `action_id`, `action_comp`, `action_order` (in `Belief`); the guarded identity needs valid beliefs. |
| Rung 2: crash cut and at-most-once | Re-derived | `Crash.ambiguity`, `Crash.split`: no-retry slice, same public reply and two terminal counts. |
| Rung 2: retry iff and mandatory truthful unknown | Deferred | Need an actually offered retry and a truth/report obligation; terminal safety alone forces neither. |
| Rung 3: sampled time and lease expiry | Deferred | Need clock, monotonicity and progress assumptions. Infinite play is not elapsed time. |
| Rung 4: endpoint/tagged commutation vs compliance | Re-derived | `Commutation.swap_separation`: two actual paths with same bag, only one permitted and policy-consistent. |
| Rung 4: universal trace-monoid evaluation | Deferred | Need observed diamonds on all states and a quotient-compatible property; the two-write example does not prove these. |
| Rung 5: monotone prefix bounds | Re-derived | `Dataflow.safe`, `compulsory_of_bound` with a prefixed bound and nonempty coordinate alphabet. |
| Rung 5: convergence versus starvation | Re-derived | `Dataflow.all_plays_assumeGuarantee`, `starving_safe_not_convergent`, `alternating_play_converges`. |
| Rung 5: bounded FIFO deadlock and network realizations | Deferred | Coordinate recomputation is not asynchronous buffered delivery. |
| Rung 6: guarded authority dispatch | Re-derived | `StutterMap.projects`, `Dispatch.revoke_blocks`, `no_stateless_route`; applies to actual state-threaded paths. |
| Rung 6: generation fencing and rediscovery | Deferred | Need explicit version/non-reuse and freshness invariants. |
| Rung 7: replacement transparency | Deferred | Need mixed alphabets and future-observation equivalence of replacements, not merely erased transitions. |
| Rung 8: count/time retention | Deferred | Need evictions, stale names, and a clock or a charged count. |
| Executable source verification | Re-derived | `SourceOracle.check_iff_safe`, `initial_coverage_sound`, `certify_sound`; bounded exact check or unbounded sound certificate check, not unrestricted synthesis. |
| RA0 compilers, schema counts and frozen replay | Dropped | Separate representation/verification project; no inherited statement locks or retirement by implication. |

[Research verdict and limits](../../research/synthesis/core3.md) · [verification](LOG.md)

## Phase 1: finite constructive semantics

**Derived (Lean-checked).** The active project is the primary semantics. Phase 1 does not import the classical comparison or require choice in any local declaration. The Phase 0 rows above record their historical dispositions; the finite obligations below now have checked implementations.

| Obligation | Entry point and scope |
|---|---|
| Finite exact greatest fixed point and extraction | `Synthesis.gfpIter_fix`, `synthesize_some_iff`: canonical nonempty beliefs, length-bounded filtering, executable first-move selection. |
| Inductive certification from uncertain initial state | `SourceOracle.certifyInitial`, `Synthesis.synthesize_sound`, `synthesize_safe`: joint successor closure, readiness and every finite prefix under exact rows. |
| Arbitrary-memory completeness and finite sufficiency | `Synthesis.synthesize_complete`, `finite_memory_sufficient`: any safe Moore controller using the listed commands implies a certified `Fin |reachable|` controller with `|reachable| ≤ |win| ≤ 2^|states|`. Not a memory minimum. |
| Intrinsic closure and downward closure | `Synthesis.mem_win_iff_closed`, `closedFamily_iff_boundary`, `win_downward`: exact finite-family counterpart of `ChoiceBoundary.Closed` on the restricted closed arena. |
| Memory-preserving transport | `Enumeration.arena_corresponds`, `transport_certify`, `Synthesis.synthesize_transport`: dependent reply decoder and finite relational image preserve checker acceptance and safety at the original memory type/index. |
| Separation benchmarks | `Synthesis.Examples`: injective/erased launch, no coarsest sufficient three-world partition, and acceptance of an incomplete enumeration that provably does not correspond to its source. |

[Phase 1 research status, algorithm and adapter limits](../../research/synthesis/core3-synthesis.md) · [Build record](LOG.md)

## Phase 2: disclosure-driven tractability

**Derived (Lean-checked unless marked paper).** [Phase 2 synthesis and complexity record](../../research/synthesis/core3-complexity.md) · [Primary sources](../../research/literature/core3-complexity.md) · [Build record](LOG.md). All safety claims remain relative to exact paired rows and the stated finite closure.

| Obligation | Entry point and scope |
|---|---|
| Finite validity inside an ambient type | `Enumeration.closedArena`, `nat_closed_transport`: exact complete rows, membership validity, numbered safety and transport over ambient `Nat`. |
| C: exact antichain predecessor and fuel | `Antichain.pruneMax_dom`, `cpre_iff`, `winning_iff`, `winning_pairwise`: incremental meets, strict semantic downset descent, and exact agreement with Phase 1. Worst-case exponential, including an explicit paper family with exponentially many maxima. |
| C: certified synthesis without downset expansion | `Antichain.solve_sound`, `solve_complete`: reachable ceiling extraction, accepted certificates, and arbitrary-memory completeness. `AntichainExamples` records revealing/erasing counts at 3, 4, 6, and 8 states. |
| B1/B2: bounded uncertainty | `obsCellBound_iff`, `groupedObsCellBound_iff`, `sizePreserving_iff`, `boundedWin_iff`, `boundedSynthesize_sound`, `cellSynthesize_iff`, `cellSynthesize_sound`: small-list search, state-revealing oversized entrance, and exact finite solutions. The linear scan is for the grouped presentation; the raw-list checker has no such promise. Fixed-width count is XP. |
| B4: independent components | `post_rect_eq`, `word_rect`, `win_rect`, `synthesized_product_safe`: separate local searches, exact rectangular winning, and accepted joint certificate. Correlated starts, coupled observations/permission, and asynchronous choice have separate countermodels. |
| D: minimum initial release | `Disclosure.decideDisclosure_iff`: finite `Fin` codes over maximal winners. For explicit covers, polynomial through row size two and NP-complete from size three (**paper**). NP-hardness persists with revealing later steps. |
| E: memory under the safe-from-start contract | `SafeWithMemory`, `merge_certifies`, `bit_two_memory`, `bit_not_one_memory`: constructive merging with exact reachable-pair certificate; bit launch requires two modes, not three. General minimum memory is NP-hard by a separate **paper** reduction, not a theorem of incomplete-FSM equivalence. |

## Phase 3: truthful stopping and operational correspondence

**Derived / Refuted (Lean-checked).** [Research contract, witnesses, and next cut](../../research/synthesis/core3-phase3.md) · [Build record](LOG.md).

| Obligation | Entry point and scope |
|---|---|
| Truthful stop versus physical continue | `Action`, `TermCorresponds`, `certifyTerminalInitial_sound`: nonempty initial uncertainty, exact paired transitions and report truth, every finite prefix. A stop has no successor, and does not assert downstream progress. |
| Exact terminal synthesis and antichains | `Terminal.win_fix`, `win_contains`, `win_downward`, `synthesize_complete`, `synthesize_nil`; `Terminal.Antichain.winning_iff`, `solve_iff`, `solve_sound`. Empty truth sets are removed before pruning; no diagnostics preserves the Phase 1 explicit result. |
| Crash-cut separation | `Terminal.Examples.ambiguous_forces_unknown`, `crash_antichain_certifies`, `no_empty_or_lossy_report`, `unreliable_escalation_fails`: a common truthful report is necessary at the direct cut but not sufficient if the required physical handoff can fail. |
| DA0 exact finite adapter | `DA0.da0Corresponds`, `da0Closed`, `da0States_nodup`, `pendingSafe_step`, `step_cost`. `da0EnumOmitted_not_corresponds` refutes a branch-dropping adapter even though its certificate accepts. |
| DA3 I/O and Phase 2 applications | `DA0.da3_bisim`, `edge_trace_iff`, `da3_contract` use the full raw command alphabet. `da0_h1_fragment` separates singleton preservation from global revelation; `da0_h1_merge` numbers and recertifies a two-mode controller. `permission_does_not_factor` rejects independent finish permissions on the declared component split. |

## Phase 3.5: finite forced termination

**Derived / Refuted (Lean-checked).** [Progress, benchmarks, and scope](../../research/synthesis/core3-progress.md) · [Build record](LOG.md).

| Obligation | Entry point and scope |
|---|---|
| Deadlock-free bounded report | `ReachesStop`, `reachesStop_terminalSafe`, `certifyRank_sound`, `certifyRankInitial_sound`: exact rows and report truth; each paired successor is certified at a strictly lower memory rank. |
| Exact least fixed point | `Progress.lfpWin_fix`, `lfpWin_least`, `lfpLayer_subset_lfpWin`, `lfpWin_downward`, `lfpWin_nil`: saturation, all finite horizons, nonempty canonical sub-beliefs, no progress without reports on a closed universe. |
| Layered extraction | `Progress.lfpSynthesize_sound`, `lfpSynthesize_complete`; `AntichainProgress.layers_indexed`, `winning_iff`, `solve_iff`, `solve_sound`, `solve_complete`. Extraction tests commands against the preceding layer. Completeness takes an arbitrary memory type and a common finite horizon; no input rank is needed. |
| Separating witnesses | `h1_gfp_accepts_query_forever`, `query_forever_no_rank`, `h1_lfp_chooses_service`, `h2_lfp_accepts`, `crash_progress`: full-menu DA0 and truthful `unknown` at the direct crash cut. |
| Singleton worklist | **Paper only.** Exact reverse incidences and enqueue-time marking give the linear attribution argument; no array refinement or Lean operation-count theorem. |

## Phase 4: optional finite-rational probability

**Derived / Refuted (Lean-checked).** [Semantics, scheduler scope, and witnesses](../../research/synthesis/core3-probability.md) · [Primary sources](../../research/literature/core3-probability.md) · [Build record](LOG.md).

| Obligation | Entry point and scope |
|---|---|
| Choice-free finite laws | `NNQ.reduce_eq`, `Dist.mem_support_pure`, `mem_support_map`, `mem_support_bind`, `expect_eq_one_iff`, `expect_pos_iff`: cross-multiplication and positive membership with duplicate atoms; normalization is explicit. |
| Optional kernel and readiness | `SegalaEnum.mem_successors`, `mem_ofTermEnum`, `ready_iff`: support projection and Dirac embedding of possibilistic rows; no change to the earlier control signature. |
| Bounded progress | `probReachesStop_le_one`, `probReachesStop_mono`, `probReachesStop_eq_one_iff`, `probReachesStopFrom_eq_one_iff`, `probReachesStop_pos_iff`: exact horizon and readiness; worst-case choice is state-visible, including on initial draws. |
| Payoff and erasure boundary | `probReachesPayoff_add_le`, `probReachesPayoff_add_of_single`, `stopWith_not_additive`, `escalation_erasure`, `escalation_threshold`, `escalation_grouping_matters`: separate report minima, erased weights and erased branch partition. |
| DA0 stochastic lift and prediction | `DA0.evidence_positive`, `kernel_projects`, `predict_service`, `da3_predictive_separation`: positive Bayesian evidence; the same raw I/O relation but unequal next-service probabilities. |
| DA0 certified report split | `DA0.progress_launch`, `progress_sure`, `progress_stop_mass`, `progress_report_split`: actual rank-one solver result, probability one of a clean stop, distinct truthful-report masses. |

## Phase 5: finite-history schedulers and coupling transport

**Derived / Refuted (Lean-checked).** [Semantics, witnesses, and scope](../../research/synthesis/core3-coupling.md) · [Primary sources](../../research/literature/core3-coupling.md) · [Build record](LOG.md#phase-5-finite-history-schedulers-and-coupling-transport).

| Obligation | Entry point and scope |
|---|---|
| Exact finite-history worst case | `branchMinIdx_spec`, `probReachesPayoff_le_evalScheduler`, `evalGreedy_initial_eq` and the `From` forms: randomized full-state/history evaluation is bounded below by the recurrence, attained by one time-indexed deterministic Markov rule on state and replayed memory. |
| Choice-free joint laws | `Dist.Same`, `Coupling.refl`, `Coupling.symm`, `Coupling.pure`, `coupling_expect_le`, `Coupling.right_support`: duplicate-safe marginals, ordered expectations, and positive witnesses without `DecidableEq`. |
| Quantitative alternating transport | `ProbGameMap`, `Moore.mapActionLens`, `probGameMap_le`, `probGameMap_from_le`: forward truth/readiness, backward branch coupling, original memory carrier, and coupled initialization. |
| Possibilistic compatibility | `ProbGameMap.toGameMap`, `ProbGameMap.ofGameMap`: support projection and Dirac lift. `dirac_lift_requires_terminal` refutes a bare lift without forward terminal truth, which physical `GameMap` does not carry. Phase 6 adds `ProbGameMap.id` and `ofGameMap_toGameMap`. |
| Positive witnesses | `CouplingExamples.Quotient.splitCoupling`, `quotient_payoff_eq`, `quotient_stop_half`: class-mass splitting and exact all-horizon payoff transport. `escalation_low_high_pointed`, `escalation_low_high_payoff`: identity-interface refinement from `1/10` to `9/10`. |
| Obstructions | `no_escalation_high_low` refutes any reverse map pointed at `committed` despite equal support (strengthened in Phase 6). `DA0.da3_no_probGameMap_AB` / `_BA` refute both identity-interface directions with the designated coupled initial laws despite raw I/O bisimulation. |
| Initial mixtures and weight presentations | `probReachesPayoffFrom_add_le`, `probReachesPayoffFrom_add_of_single`, `Dist.reduce_same`: superadditivity, singleton-row additivity, and explicit law-preserving rational weight reduction. |

## Phase 6: three-bucket contracts

**Derived / Refuted (Lean-checked).** [Named objectives and scope](../../research/synthesis/core3-contracts.md) · [Source provenance](../../research/literature/core3-contracts.md) · [Build record](LOG.md#phase-6-three-bucket-contracts).

| Bucket | Checked entry points |
|---|---|
| B1 — single-request crash and readback | `Crash.corresponds`, `closed` preserve every paired row, permission and report truth. `blind_no_definite_finish` and `no_readback_forces_unknown` separate duplication risk from report ambiguity. `readback_accepted` and `no_readback_accepted` check the synthesized rank-2 and rank-1 controllers. |
| B2 — idempotent retry | `RetryBudget.corresponds`, `closed`, `accepted`, `bounded_progress`, `zero_stops_unknown`: cutoff and rank for every retry budget; `unbounded_no_finite_rank` rules out a finite step bound for confirmation alone under unbounded fallible retries. |
| B2 — generation fence | `Fence.fence_quotient_exact`, `fence_permission_exact`, `fence_truth_exact`, `fenceProj_surjective`: exact quotient on the full monotone domain. `states_complete`, `states_nodup`, `states_length`: $2^h$ elements. `from_empty_unique`, `unfenced_countermodel`, `probes_accepted`, `fence_progress_lifts`: all-prefix holder invariant, rejecting witness, and checked report probes with source transport. |
| B3 — exact lifetime dedup on `Nat` | `pigeonhole`, `ExactDedup.singleton_collision`, `no_finite_exact_dedup`: a shared future identity query separates two histories in every finite-mode deterministic Moore model. |
| B2 — recency **plus lifetime membership** on `Fin m` (historical) | The former Phase 6 retention table kept an additional `m` lifetime bits. Its exact eviction reports and duplicate suppression did not follow from a bounded recent list alone. Phase 7 replaces that interface in place. |

## Phase 7: bounds, composition, and converse

**Derived / Refuted (Lean-checked).** [Contract boundaries and evidence](../../research/synthesis/core3-contracts.md#phase-7-bounds-composition-and-converse--2026-11-22) · [Build record](LOG.md#phase-7-bounds-composition-and-converse).

| Bucket | Checked entry points |
|---|---|
| Phase 6 cleanup | `RetryBudget.table` removes the duplicate pair; `Crash.readback_reachesStop`, `Fence.probe2_reachesStop`, `Fence.probe3_reachesStop` certify the concrete finite horizons. |
| B2 — receipt-only retention | `Retention.corresponds`, `closed`, `submit_stutters`, `zero_capacity_unknown`: bounded recency and a refusal/escalation policy on all misses. `no_second_processing` holds for that receipt-only source with independently fresh receipts, not for the store by itself. `forgotten_collision`, `no_exact_unseen`, `execute_on_unseen_duplicates` separate the stated equal-store preparations. |
| B2 — bounded generation tags | `BoundedTags.decodedAge_eq`, `exact_routing`, `no_stale_classifier`, `no_exact_live_slot`, `threshold`: exact iff `H+D≤M` within the age promise. `corresponds`, `closed`, `check_accepted`: finite residue states and rank-one probe. |
| B2 — idempotent retry with authoritative fallback | `CrashComplete.corresponds`, `closed`, `accepted`, `reachesStop`: `r+1` bound from the ambiguous cut. `no_duplicate_on_path` and `non_idempotent_duplicate`: the explicit bad bit separates the two effect disciplines. |
| B1 — crash ⊗ fence (historical fixed interface) | A single possible replacement before retry and a rank-two retry-first probe. Phase 8b subsumes the bound in `CrashFence.retry_reachesStop`, with replacement also allowed after timeout and early fenced readback enabled. |
| B2 — exponential query-cut lower bound for exact dedup | `subset_collision`, `ExactDedupB3.exact_report`, `no_terminalSafe`, `no_reachesStop`, `no_uniform_memory`: `2^m` distinct record subsets at the query cut. Each fixed `m` has an exact finite table; no fixed mode count suffices uniformly across `m`. Not a B3 result for a single fixed interface, and not end-to-end tightness. |

## Phase 8: source-enforced bounds and retention obstruction

**Derived / Refuted (Lean).** [Contracts and stopping condition](../../research/synthesis/core3-contracts.md#phase-8-source-enforced-bounds-and-the-retention-obstruction) · [Build record](LOG.md#phase-8-source-enforced-bounds-and-retention-obstruction).

| Interface and objective | Bucket | Checked entry points |
|---|---|---|
| Holder-indexed modular tags; exact atomic live admission, stale/spent rejection, and truthful live reports | B2 | `FenceTags.corresponds`, `closed`, `project_row`, `forth`, `back`, `permissions`, `truth`, `fence_progress_lifts` for `0<H`, `H+D≤M`. `valid_step`, `admits_only_live_unused`, `revoked_is_stale`, `outside_is_disabled` and `once_per_generation` cover the guarded source. `undersized_holder_rule`, `tag_blind_double_admission`, `split_commits_stale` quantify over their specified rule classes. |
| Finite identities with take-only bounded retention; exact policy effects and duplicate-free processing | B2 | `Retention.Processing.corresponds`, `closed`, `step_exact` put policy-driven execution in source rows and keep `ever` in the truth monitor only. `safe_execution_on_a_miss` refutes blanket miss refusal. `prepared_tradeoff` characterizes safety at independently prepared fresh-receipt cuts by refusal on full-store misses only. |

## Phase 8b: sharpened source contracts

**Derived / Refuted (Lean).** [Semantics and interface boundaries](../../research/synthesis/core3-contracts.md#phase-8b--completing-the-source-contracts) · [Build record](LOG.md#phase-8b-sharpened-source-contracts).

| Interface and objective | Bucket | Checked entry points |
|---|---|---|
| Count-bounded retention with independent fresh receipts; duplicate-free submit | B2 | `Retention.Processing.underfull_fresh` and `underfull_processes_fresh`: an under-full miss is fresh and executing adds an entry without eviction. `full_processes_duplicate`, `full_miss_dichotomy`, `full_miss_returns_unknown`: refuse full-store misses exactly; `underfull_only_safe` attains the rule. Hits remain truthful by `retained_was_processed`. |
| Quiescent early or exhaustion-only readback; definite duplicate-free report | B2 | `CrashComplete.early_reachesStop`, `early_optimal`, `exhaustion_reachesStop`, `exhaustion_optimal`: horizons `1` and `r+1`. `blind_no_definite`, `retry_breaks_definite`, `retry_duplicate_path`: non-idempotent retry at the ambiguous cut defeats the objective even if a readback command exists. |
| Single readback that may race with late application; truthful final report | B1 | `CrashReadbackRace.corresponds`, `closed`, `negative_forces_unknown`, `quiescent_definite`, `conservative_reachesStop`: common negative snapshot, distinct final facts, arbitrary controller memory. |
| Modular fenced retry/readback with replacement after timeout; truthful definitive or stale report | B2 | `CrashFence.corresponds`, `closed`, `paired_forth`, `paired_back`, `permission_projects`, `truth_projects`, `progress_lifts`; `replacement_crosses_fence`, `stale_forces_unknown`, `definite_after_readback_iff`, `retry_can_force_unknown`; horizons one (`reachesStop`) and at most `r+1` (`retry_reachesStop`). |
| Bounded unindexed scan then exact query; minimal deterministic Moore controller | B2 | `ExactDedupB3.vector_reachesStop`, `vector_terminalSafe`, `numbered_reachesStop`, `exact_positive_lower`, `tight`: `2^m` continuing modes plus two stop modes for `m>0`; one immediate-stop mode at `m=0`. |
| Natural identities, finite branching, exact terminal membership after a participant query | B3 | `ExactDedupNat.corresponds`, `exact_controller_safe`, `no_finite_controller`, `cut_encoding_injective`, `no_finite_closed_presentation`: no finite controller or faithful closed state list covering launch. `no_unconditional_horizon` is a separate participant-deferral fact. |

**Audit scope.**
- `CrashFence` guarantees truthful stopping, possibly `staleOrUnknown`, not a definite decision.
- `CrashComplete`'s `r+1` lower bound needs exhaustion-gated readback; immediate readback has horizon 1.
- The full-miss condition of `full_miss_dichotomy` is vacuous for `m ≤ c`: no full distinct store has a miss.
- Trusted expiry permits a `stale` reply in `CrashFence` but disables `act` in `FenceTags`; eviction tests `age + 1 ≥ H + D`, first reaching `age + 1 = M` only if `H + D = M`.
- `FenceTags.undersized_holder_rule` does not require `0 < H`: at `H = 0`, its first case `H ≤ M` holds automatically. Positive holder windows require `0 < H`.
- `FenceTags.undersized_holder_rule_pos` specializes the obstruction to a positive holder window, retaining `0 < H` on the stale branch. The zero-window theorem remains unchanged.

## Phase 9: shared-state composition and conditional discharge

**Derived / Refuted (Lean).** [Contracts and scope](../../research/synthesis/core3-contracts.md#phase-9-shared-state-composition-and-conditional-discharge) · [Build record](LOG.md#phase-9-shared-state-composition-and-conditional-discharge).

| Obligation | Checked entry points and limits |
|---|---|
| Shared-state interleaving | `sharedCompose_corresponds`, `sharedCompose_termCorresponds`, `sharedCompose_ready_inl` / `_inr`: exact paired rows, permissions, and supplied global report truth. Existing `Source`/`TermSource` and `Sum` tags only. |
| Joint invariant | `sharedCompose_relyGuarantee_step` / `_path` / `_terminalPath`: local preservation plus peer stability on raw edges, from a joint-invariant start. `instability_breaks_joint_invariant` refutes local preservation alone. |
| Conditional discharge | `certifyObligation_iff`, `certifyObligationInitial_iff` and `_sound`: exact test of a supplied rank certificate; rules out a prefix that takes at least rank-many supply edges without discharge, or reaches a stop before discharge. Exact rows and discharge/supply reflection required for source soundness. |
| Separations and integration | `reachesStop_not_obligation`: truthful immediate `unknown` defeats every obligation certificate containing the pending start, regardless of rank or supply. `SharedObligationExamples.obligation_sound` counts release and serve, not deferral, and extracts the two source-level guarantees. Both certificates, joint credit safety, and the actual defer/release/serve path use the same composed model. |

## Phase 10: projected observers and durable crash boundaries

**Derived / Refuted (Lean).** [Contracts and scope](../../research/synthesis/core3-contracts.md#phase-10-projected-observers-and-durable-crash-boundaries) · [Build record](LOG.md#phase-10-projected-observers-and-durable-crash-boundaries).

| Obligation | Checked entry points and limits |
|---|---|
| Projected local observation | `projectedController`, `projectedTermController`, `projected_update_isolates`, `projected_scheduler_blind`: ordinary Moore machines, tagged delivery, one `Unit` tick per reply. `projected_term_update` reuses the same update law for terminal controllers. |
| Centralized versus projected safety | `ObserverSep.global_wins`, `projected_cannot_win`: horizon 1 on both secret starts; common initial memory, arbitrary local and scheduler carriers. |
| Durable reset boundary | `crash_corresponds`, `crash_termCorresponds`, `crash_ready_some`, `crash_ready_none`: exact normal rows, singleton explicit reset, same terminal predicate. |
| Crash survival and loss | `crash_durable_invariant_step` / `_path` / `_terminalPath` lift any normal-edge-preserved durable invariant; `volatile_invariant_lost_on_crash` refutes lifting a normal-edge-preserved volatile invariant. |
| Four-way composition | `ProjectedCrashExamples.durable_exclusion`, `clears_cache_then_stops`, `terminal_certified`, `obligation_certified`, `terminal_safe`, `obligation_sound`: one finite model and certificate. Crash consumes no supply; modeled paths count steps, not time. |

## Phase 11: environment crashes and the FIFO mailbox

**Derived / Refuted (Lean).** [Contracts and scope](../../research/synthesis/core3-contracts.md#phase-11-environment-crashes-and-the-fifo-mailbox) · [Build record](LOG.md#phase-11-environment-crashes-and-the-fifo-mailbox).

| Obligation | Checked entry points and limits |
|---|---|
| Environment-triggered reset | `envCrash_corresponds`, `envCrash_termCorresponds`, `envCrash_durable_invariant_step` / `_path` / `_terminalPath`: reset is an alternative response to every command, not a command or permission escalation. |
| Mode count versus retained state | `durable_states_vs_single_mode`: one `Unit` mode, `n` possible durable values, and exact post-reset readout. |
| Mutable projected gate | `ProjectedCrashExamples.durable_exclusion`, `release_changes_durable`, `unguarded_path`, `clears_cache_then_stops`: real durable acquire/release, concrete guard-removal violation, both initial certificates, and cache reset without loss of the claim. |
| FIFO admission and response | `Mailbox.corresponds`, `termCorresponds`, `reserved_cancel_admitted` and `cancel_refused`: exact shared peer rows and quotas. `Mailbox.Example.inplace_beats_queued_cancel` and `cancel_first_starves_ordinary` separate targeted withdrawal, FIFO receipts, and strict cancel priority. |
| Conditional occurrence discharge | `Mailbox.occRank_pos_iff`, `occRank_append_of_mem`, `occRank_dequeue_lt`, `no_pending_after_B_services`, and the initial certificates and soundness in `Mailbox.ArrivalExample`. Only a service reply to an environment poll counts as supply. |
| Durable mailbox safety and volatile loss | `MailboxCrash.durable_safety`, `at_most_once_processing`, `withdrawn_never_served`, `volatile_queue_lost_on_envCrash`, `accepted_then_lost`, `terminal_certified`, `terminal_safe`. No eventual processing or exactly-once external effect is claimed. |

## Phase 12: durable inbox and restricted delegation

**Derived / Refuted (Lean).** [Contracts and scope](../../research/synthesis/core3-contracts.md#phase-12-durable-inbox-and-restricted-delegation) · [Build record](LOG.md#phase-12-durable-inbox-and-restricted-delegation).

| Obligation | Checked entry points and limits |
|---|---|
| Durable FIFO retention | `MailboxDurable.termCorresponds`, `accepted_work_not_lost_on_envCrash`: exact normal rows; crash preserves the queue and occurrence position while clearing the volatile cache. |
| Durable inbox safety and discharge | `MailboxDurable.durable_safety`, `at_most_once_processing`, `withdrawn_never_served`, `path_capacity`, `no_pending_after_B_services_across_crashes`. `MailboxDurable.Example.terminal_sound`, `obligation_sound` and `accepted_crash_service` use the same `(2,1)` presentation with an ongoing blind-scheduler controller (never `.stop`); its finite certificate does not bound durable terminal storage. |
| Strictly projected one-credit delegation | `Delegation.termCorresponds`, `durable_budget_and_revocation_safety`, `terminal_sound`, `obligation_sound`: local peers, ongoing blind ticks (never `.stop`), and both local launch intents checked. `spawn_complete_join` and `fenced_completion_after_revoke` supply actual parent join replies, not scheduler stops. |
| Delegation boundaries | `Delegation.volatile_revoke_allows_orphan_effect`, `parent_cancel_is_not_child_quiescence`, `blind_child_cannot_respect_hidden_revoke`: losing revoke admits an orphan, issuing revoke does not quiesce the child, and immediate execution at the matching live cut forces the unfenced attempt at the revoked cut for arbitrary projected controllers. No unconditional progress under adversarial crashes. |

**Phase 11–12 precision.** The `ProjectedCrashExamples` stop policy is a **joint stop wrapper** over projected updates, not a strictly projected controller. Its `o.isSome` supply counts non-crash rounds, including its own acquire.

The Phase 12 blind schedulers in `MailboxDurable.Example` and `Delegation` never issue `.stop`: `terminal_sound` certifies ongoing compulsory readiness, and the stop half of `obligation_sound` is vacuous. The `SupplyPath` rank bound is the discharge result. Delegation's `parentBudget p + childBudget p = 1` is a definitional split of one credit. The durable mailbox retains the entire queue; reset of the unread volatile cache bit is a no-op on queue state, not partial-retention redo.

**Phase 12 supply.** `MailboxDurable` counts only environment service replies, not arrivals, deferrals, controller withdrawals or crashes. `Delegation` counts only environment child completion, including fenced completion; parent actions, deferrals and crashes do not count.

**Open / out of scope for this arc:** partial-retention redo, unknown-ID cancel DoS, parametric `(B,R)` cancel-behind-target ordering, the controller-mode lower bound without readback, and further treatment of the `H = 0` case in the original `FenceTags.undersized_holder_rule` (its statement is unchanged).

## Phase 13: public projection and the non-atomic remote effect boundary

**Derived / Refuted (Lean).** [Contracts and scope](../../research/synthesis/core3-contracts.md#phase-13-public-projection-and-the-non-atomic-remote-effect-boundary) · [Build record](LOG.md#phase-13-public-projection-and-the-non-atomic-remote-effect-boundary).

| Obligation | Checked entry points and limits |
|---|---|
| Public observation and stop separation | `publicProjected_blind_eq`, `publicProjected_full_reply`, `public_update_isolates`, `public_scheduler_projection`, `public_stop_requires_separation`, `public_stop_not_terminalSafe`. Full replies are not direct state access. |
| Blind stop versus all-crash prefix | `public_blind_allCrash_stop`, `projected_stop_on_allCrash_path`: identical report at the same tick on a reachable environment-crash prefix, if all previous ticks continue. Durable state is unchanged. |
| Remote effect safety | `RemoteDelegation.termCorresponds`, `fenced_rejects`, `remote_at_most_once_all_keys`: flat shared composition and environment crashes; every natural key, every controller and finite interleaving. Fencing is at the recipient, not the local store. |
| Independent obstructions | `RemoteDelegation.no_fence_allows_orphan`, `no_idemp_allows_duplicate`, `local_only_cannot_justify_stop`: post-fence commit, repeated effect after receipt loss, and two actual matching local-only histories with opposite truthful reports. |
| Non-vacuous terminal and discharge certification | `RemoteDelegation.terminal_certified`, `obligation_certified`, `terminal_sound`, `obligation_sound` at launch key `0`; `stop_reachable_and_truthful` checks both explicit truthful stops for every launch key. Supply counts completion and join replies only; no unconditional progress. |

## Phase 14: public evidence, local certificates, and two-child delegation

**Derived / Refuted (Lean).** [Contracts and scope](../../research/synthesis/core3-contracts.md#phase-14-public-evidence-local-certificates-and-two-child-delegation) · [Build record](LOG.md#phase-14-public-evidence-local-certificates-and-two-child-delegation).

| Obligation | Checked entry points and limits |
|---|---|
| Exact public evidence | `obsPath_to_terminalPath`, `terminalPath_to_obsPath`, `public_terminalSafe_iff_justified`: exact observation lists, policy-relative compatibility, and all-horizon terminal safety iff public stop justification and reachable continue readiness. |
| Durable in-flight transfer | `DurableInFlight.post_crash_remote_commit`, `durableInFlight_at_most_once`, `durableInFlight_stop_reachable_and_truthful`: recipient-owned work survives local reset, fenced deduplication protects all keys, and both reports have explicit stop witnesses. Local-only ambiguity is checked at a matched reachable cut in both models. |
| Local certificate composition | `certifyLocalSafe`, `certifyLocalSafe_sound`, `compositional_cert_step`, `compositional_safety_sound`, `compositional_agrees_with_joint`: local enumeration plus a finite shared rely, without enumerating another peer's private state or mode. |
| Per-peer obligation and starvation | `NonCircularLocalObligation`, `compositional_obligation_sound`, `global_supply_starves_peer2`: safety-only rely, own supplied steps decrease the rank, and global service can fail to supply a pending peer that has an available completion. |
| Two-child delegation | `MultiDelegation.budget_conservation`, `spend_requires_budget`, `first_result_wins_at_most_once`, `loser_fenced`, `fenced_winner_persists`, `local_certificates`, `multi_stop_reachable_and_truthful`: independent persistent credit balances, the inherited recipient guard, and both actual projected winner reports. The terminating policy is certified at key `0`; budget and effect invariants are independent of that check. |

**Scope.** `compositional_agrees_with_joint` checks one finite instance, not a general equivalence with joint certification. Both Phase 14 certificate examples use `Unit` private plant state. `DurableInFlight` only dispatches when `!launched`; it does not exercise retries. `MultiDelegation.childVol` is written and reset but never read. Phase 15 checks nontrivial private state and retries with meaningful volatile loss.

**Supply by model.** `RemoteDelegation` and `DurableInFlight` count only recipient completion and quiescent join replies. `Starvation` counts addressed service for the designated peer (aggregate service is the counterexample). `MultiDelegation`'s local check is a safety check; it certifies no supply bound. Dispatch, credit transfers, fence-only replies, deferrals and crashes are not obligation supply in this phase.

## Phase 15: executable local obligations and split winner atomicity

**Derived / Refuted (Lean).** [Contracts and scope](../../research/synthesis/core3-contracts.md#phase-15-executable-local-obligations-and-split-winner-atomicity) · [Build record](LOG.md#phase-15-executable-local-obligations-and-split-winner-atomicity).

| Obligation | Checked entry points and limits |
|---|---|
| Local executable rank | `certifyLocalObligation_sound`: own supplied rows decrease rank; own unsupplied and shared rely rows do not increase it. `NonUnitCompositional.local_checks`, `joint_safe`, `left_obligation`, `both_complete`: two four-entry certificates over private Boolean plant states and an actual two-completion path. |
| Split effects and credit | `SplitWinnerRefinement.termCorresponds`, `budget_conservation`, `split_idemp_prevents_dup_all_keys`, `fenced_retry_rejected`: exact rows and truth, total two and duplicate-free effects for arbitrary finite controller paths, plus actual recipient rejection after a retry. |
| Split bookkeeping counterexamples | `split_commit_winner_divergence`: the first applier and recorded winner can differ after crash and deduplicated retry. `split_commit_refund_traps_credit` and `refund_idempotent`: conserved credit is not automatic reclaim; the explicit reconciliation is idempotent absent intervening grant. |
| Actual protocol slice | `CompletionSlice.step_iff`, `local_checks`, `left_completion_bound`, `credited_attempt_reachable`, `completion_available`: rank one from a credited left attempt, only its actual environment completion is supplied. Crash is unsupplied; both peers have private completion bits. |
| Public evidence | `pubNoQuery_not_justified`, `pubNoQuery_definite_stop_unsafe` (constant-`none` public view, fixed guessing policy at horizon `6`), `pubQuiescent_justified`, `pubQuiescent_terminalSafe` (all finite horizons), `split_stop_reachable_and_truthful`: opposite compatible outcomes without public recipient status versus both reachable definite stops with public fenced quiescent join. Fencing and key idempotency are held fixed in this comparison. |

**Core3 v1.0 close-out scope.** Both Phase 15 local obligation instances (`NonUnitCompositional` and `CompletionSlice`) use private-state-only rank, so the shared-state rely nonincrease clause holds by constancy (shared-state-dependent local rank is open). Per-model supply definitions (no single generic supply lemma), `Delegation.blind_child_cannot_respect_hidden_revoke`'s direct proof, and the length hypothesis in `public_stop_requires_separation` are accepted as-is for v1.0.
