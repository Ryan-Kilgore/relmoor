# Core3: a formal execution substrate for agent harnesses

## Executive summary

Core3 is a Lean research corpus about **stateful execution under partial observation**. Its immediate subject is not a language model’s reasoning. It is the machinery around an agent or controller:

- what actions are permitted;
- what outcomes the environment may produce;
- what the controller can observe;
- what it can safely infer and report;
- whether work completes or remains an obligation;
- what survives a crash;
- how authority, retries and deduplication interact;
- and how multiple components can safely share state.

Its core abstraction is a transition system in which an action produces a **paired observation and successor state**. A controller chooses actions using its own retained memory and observations rather than directly inspecting the hidden state.

That makes Core3 unusually relevant to real agent harnesses. Many practical failures are not failures of reasoning alone. They arise because a harness reports too little, reports more than it knows, loses an obligation, retries an ambiguous effect, accepts stale authority or allows independently correct workers to interfere through shared state.

**What Core3 currently provides:**

- A general mathematical execution interface.
- Executable finite successor tables, bounded safety checks and finite-certificate checkers.
- Finite safety and bounded-progress synthesis for specified fragments.
- Information, memory and expressiveness limits.
- An optional finite-rational stochastic layer.
- Concrete source contracts and countermodels for crash recovery, fencing, retention, queues, delegation and external effects.
- Early compositional machinery for shared state, projected observers and local certificates.

**What it does not yet provide:**

- A complete agent harness or PostgreSQL implementation.
- A proof that any existing runtime implements these contracts.
- A universal agent model or a proof of globally minimal architecture.
- General decentralized multi-agent synthesis.
- Unconditional fairness, wall-clock progress or arbitrary external exactly-once execution.
- A production-ready test framework or deployed external oracle.

The most important principle for a new reader is:

> A Core3 result is meaningful only together with its source model, observable interface, objective and assumptions. “Checked in Lean” does not mean “already true of a real database or service.”

---

# 1. Size, shape and evidence

## Current corpus size

At the time of this review, I counted the active `formalization/core3/` directory:

| Measure | Size |
|---|---:|
| Lean source modules | **85** |
| Physical Lean source lines | **18,136** |
| Core3 formalization directory | **Approximately 1.1 MiB** |
| Core3 synthesis documents | **8 files; 623 physical lines** |
| Core3-named literature documents | **5 files; 125 physical lines** |
| Latest recorded full audit | **85 modules; 7,277 declaration audits; zero warnings** |

The line counts include comments and blank lines. The declaration-audit count includes generated declarations and helpers; it is **not** a count of 7,277 independent theorems.

The latest recorded audit is in [`formalization/core3/LOG.md`](../formal-agent/formalization/core3/LOG.md#phase-15-executable-local-obligations-and-split-winner-atomicity). It reports Lean 4.35.0, a pinned offline Mathlib revision, no dependence on `Classical.choice`, and only `propext` and `Quot.sound` allowed by the audit. The checker rebuilds modules in fresh temporary output and audits transitive axioms. I inspected the record and checker; **I did not rerun the full audit**.

The older Phase 0 synthesis mentions a 1,037-line active tree. That is a historical checkpoint, not the current corpus size.

## Shape of the corpus

Core3 is a flat Lean module tree with several layers:

```mermaid
flowchart TD
    A[Execution spine: states, commands, observations] --> B[Controllers and source oracles]
    B --> C[Finite safety and progress synthesis]
    B --> D[Crash, fencing and retention contracts]
    B --> E[Shared-state and projected-controller composition]
    C --> F[Executable certificates and examples]
    D --> F
    E --> F
    B --> G[Optional finite-rational probability]
    G --> H[Schedulers, couplings and quantitative transport]
```

The code mixes:

1. **Generic interfaces and proof machinery.**
2. **Executable finite algorithms and certificate checkers.**
3. **Parameterized proofs about restricted model families.**
4. **Concrete finite examples and counterexamples.**
5. **Negative expressiveness and information results.**

The main navigation artifacts are:

- [`LEDGER.md`](../formal-agent/formalization/core3/LEDGER.md): theorem families, phase scope and limitations.
- [`LOG.md`](../formal-agent/formalization/core3/LOG.md): recorded verification and evaluation evidence.
- [`core3.md`](../formal-agent/research/synthesis/core3.md): Phase 0 source-oracle and computability boundary.
- [`core3-synthesis.md`](../formal-agent/research/synthesis/core3-synthesis.md): finite safety synthesis.
- [`core3-complexity.md`](../formal-agent/research/synthesis/core3-complexity.md): bounded uncertainty, antichains, disclosure and memory.
- [`core3-phase3.md`](../formal-agent/research/synthesis/core3-phase3.md): truthful stopping and the DA0 adapter.
- [`core3-progress.md`](../formal-agent/research/synthesis/core3-progress.md): bounded forced stopping.
- [`core3-probability.md`](../formal-agent/research/synthesis/core3-probability.md) and [`core3-coupling.md`](../formal-agent/research/synthesis/core3-coupling.md): stochastic semantics and transport.
- [`core3-contracts.md`](../formal-agent/research/synthesis/core3-contracts.md): crash, fencing, retention, concurrency, mailbox and delegation work through Phase 15.

The research notes distinguish Lean-checked results from paper arguments, source comparisons and proposals. That distinction should be preserved in any downstream summary.

---

# 2. The core mental model

## 2.1 States, commands and observations are different things

At the bottom is a relation of the form:

\[
\operatorname{step}(s,a,o,t)
\]

where:

- \(s\) is the current state;
- \(a\) is a command;
- \(o\) is the observation or reply;
- \(t\) is the successor state.

The observation and successor are **paired**. A command can have multiple possible pairs.

That is important for real harness design. A timeout report might correspond to several successor states:

```text
(timeout, effect not applied)
(timeout, effect applied but acknowledgment lost)
```

The same visible report does not imply the same world state. Equally, it is not sound to enumerate observations and successor states independently and assume every cross-product combination is possible: the pairing can carry important information.

The generic Lean definitions are in [`Spine.lean`](../formal-agent/formalization/core3/Spine.lean) and [`SourceOracle.lean`](../formal-agent/formalization/core3/SourceOracle.lean).

## 2.2 Permission is not the same as physical possibility

A source separately describes:

- which physical transitions are possible; and
- which commands are permitted.

Core3’s `Ready` condition requires **both** permission and at least one successor.

That distinction maps naturally onto a harness:

- A database worker may technically be able to write a row.
- The current principal may not be authorized to request that write.
- An authorized operation may still have no viable modeled continuation.
- A physical system may be able to perform a transition that policy forbids.

A model that simply removes every forbidden physical behavior cannot necessarily answer questions about whether an implementation actually enforces the policy. Core3’s examples often distinguish raw transitions from controller permissions for this reason.

## 2.3 A controller acts from its own memory

A basic controller is a deterministic Moore machine:

```text
move   : memory → command
update : memory × observation → memory
```

The controller does not automatically see the hidden successor state. It chooses using its memory, then updates that memory from the observation it receives.

This is a good fit for many harness components:

- an agent selecting its next tool call;
- a recovery controller deciding whether to inspect, retry or stop;
- a scheduler selecting a worker;
- a subagent acting on a private reply stream.

It also exposes a major modeling hazard: if a synthesized controller can inspect the entire global state while a real agent sees only tool results, the model grants the controller information the implementation does not have.

## 2.4 Beliefs capture uncertainty

A **belief** is a set of possible underlying states compatible with the controller’s observations.

Example:

```text
belief after timeout = {effect applied, effect not applied}
```

A command is safe at that belief only if it is ready in every possible state and every possible reported successor remains within the desired safe region.

This gives a precise version of a practical design question:

> After this tool result, is there a next action that is safe in every state consistent with what the agent has observed?

The answer can be “no,” regardless of how capable the agent is. The interface may simply not expose enough information or enough safe actions.

---

# 3. Source models, executable tables and the trust boundary

## 3.1 A specification is not automatically executable

Core3 separates a relational source specification from an executable enumeration:

```text
Source:
  step      : state → command → observation → successor → Prop
  permitted : state → command → Prop

Enumeration:
  successors : state → command → list (observation, successor)
  permitted  : state → command → Bool
```

The `Corresponds` condition requires:

1. Every enumerated observation/successor pair is a genuine source transition.
2. Every source transition occurs in the enumeration.
3. The Boolean permission test agrees with source permission.

That is a two-way correspondence for the selected source contract, not merely “the table is what the checker ran.”

## 3.2 Why this matters for a test oracle

If a successor is omitted from the table, a controller can be certified safe against the defective table while being unsafe against the source.

Core3 includes an explicit negative witness of exactly this form. An omitted sensing branch makes an always-report-one-way controller look safe on the broken table, but not on the exact source.

This is probably the most important warning for using Core3 as a property-test oracle:

> Agreement between a test driver and a model table does not establish that the table includes every behavior of the implementation.

A model can be internally consistent and still omit a real crash race, delayed request or authorization transition.

## 3.3 Three different executable tasks

Core3 distinguishes:

### Bounded verification of a supplied controller

`SourceOracle.check` explores all enumerated outcomes up to a supplied depth and checks readiness at every prefix, including the final prefix.

Under `Corresponds`, the Lean theorem `check_iff_safe` gives soundness and completeness for that bounded source-safety question.

The ambient state type need not itself be finite. The bounded check needs finite successor rows, a finite horizon and executable callbacks.

### Unbounded safety from a supplied finite certificate

A certificate lists relevant `(state, memory)` pairs. The checker verifies initialization, readiness and closure under successors.

Acceptance proves safety at every finite depth under the stated source correspondence. Rejection means the **certificate failed**; it does not prove the system unsafe.

### Synthesis on a finite closed arena

For certain finite presentations, Core3 computes a winning region and extracts a finite controller and certificate.

This is stronger than checking a supplied controller, but it requires additional conditions: a finite state list, finite command menu, initial coverage, closed successors and executable equality/transition operations.

## 3.4 No unrestricted general oracle

Core3 explicitly records two boundaries:

- A requested unrestricted policy-extraction principle would imply a form of set-indexed choice. The corpus does not treat an arbitrary existential policy as an executable one.
- A separate reduction relates unrestricted all-prefix safety to nontermination for a sufficiently expressive effective machine class. A total, sound-and-complete unrestricted safety decision is therefore not available for every faithful effective encoding of that class.

Those results do not say that useful finite verification is impossible. They explain why the corpus repeatedly asks for explicit finite presentations, bounds, certificates and source correspondence.

---

# 4. Finite safety synthesis and partial information

## 4.1 The Phase 1 algorithm

Given a finite closed arena, Core3:

1. Enumerates nonempty candidate beliefs.
2. Removes beliefs for which no listed command is ready everywhere and preserves the current candidate family under every possible observation.
3. Repeats until reaching a fixed point.
4. Selects a safe command for each retained belief.
5. Retains the beliefs reachable under that selector.
6. Constructs and checks an inductive certificate.

The fixed point is an exact result for the finite presentation, not merely a depth-limited approximation.

The completeness result is notable: if **any** safe Moore controller using the listed commands exists for the covered initial belief, the finite construction finds a winning belief and can produce a finite numbered controller. The competing controller’s memory type need not be finite or enumerated.

That does **not** mean the extracted controller has minimum memory.

## 4.2 A small information-separation example

The bit-launch example has two possible hidden outcomes. When the launch report reveals which one occurred, a safe controller exists. When the report erases the distinction, the checked example rules out every safe Moore controller under the specified command and permission contract.

Real harness analogue:

- A worker might be in two states requiring different safe follow-up actions.
- If the same report is emitted in both states and no safe common action exists, the interface prevents safe continuation.
- Better prompting or a more capable model cannot recover information that the interface does not provide.

This is a model-relative impossibility result, not a universal claim about real agents.

## 4.3 No universal “smallest summary”

Another finite example has three worlds where every pair can share a safe action, but all three cannot. It refutes a simple notion that there must always be one **coarsest safe partition** of information.

Likewise, the reachable-belief controller may use more modes than necessary. Core3 gives a bit-launch witness where three exact beliefs are reachable but a two-mode safe controller exists.

Harness implication:

- “Show the model more” is not a complete design principle.
- “Find the unique smallest safe status schema” may not even be a well-posed general goal.
- The required information depends on the allowed actions, future observations and chosen safety objective.

---

# 5. Tractability, disclosure and memory

## 5.1 Antichains

Phase 2 implements an antichain-based representation of downward-closed winning belief sets. Instead of explicitly retaining every winning subset, it keeps maximal winning beliefs.

For the stated finite contracts, Lean checks that the antichain result agrees with the explicit Phase 1 fixed point, and the solver can extract certified controllers without expanding the represented downset during normal operation.

This can substantially reduce the representation for some examples.

It does **not** remove the worst-case exponential boundary. The research gives a paper construction with exponentially many maximal winners.

## 5.2 Bounded uncertainty

Core3 studies conditions under which observations keep belief sizes small.

Two distinct conditions matter:

- A global observation-cell bound limits the possible successor states associated with a command/report.
- A size-preservation condition limits how a small current belief can grow after an observation.

At width one, these differ:

- A report might not globally reveal the successor.
- Yet a controller that already knows its current state may still know the successor after seeing the report.

This is directly relevant to harness status design. A receipt need not globally identify every internal state if the controller’s retained history already supplies enough context. Conversely, a stateless consumer may need a more informative receipt.

The finite small-belief search is polynomial in the number of states for each fixed width, with the stated qualification that the dependence on the width is not uniformly polynomial. Row scanning, equality and indexing costs remain separate.

## 5.3 Minimum disclosure and minimum memory can be hard

The corpus contains finite algorithms for a specified initial-disclosure problem and paper reductions showing hardness for certain explicit instances.

It also studies a restricted minimum-memory question: whether a safe controller exists with at most a given number of modes.

The results warn against assuming:

- the smallest safe report alphabet is easy to compute;
- the fewest controller modes are given by exact beliefs;
- or the best information boundary is unique.

For a real harness, this suggests first defining a **sufficient and enforceable** interface rather than attempting to optimize every status bit or memory slot before the behavioral contract is settled.

---

# 6. Truthful reporting, safety and progress

Core3 makes several notions separate that agent systems often compress into a single `success` field.

## 6.1 Compulsory safety

A controller remains ready—permitted and with at least one successor—at every compatible finite prefix.

This is an ongoing safety condition. It does not imply the controller ever finishes.

## 6.2 Truthful terminal reporting

A controller may choose:

```text
continue command
stop report
```

A stop does not execute a synthetic plant step. The terminal report must be true at the current state.

In a checked crash example, the same observation can mean either committed or not run. If both are possible and no other action can disambiguate them, a truthful `unknown` report is necessary.

Harness implication:

- An error response can be correct even if it is inconclusive.
- Reporting `failed` may be false when the effect could have happened.
- Reporting `success` may be false when the request could have failed before application.

## 6.3 Safety does not imply progress

A controller may satisfy terminal safety by continually querying and never stopping.

Phase 3.5 adds a separate bounded-progress objective and ranking certificates:

- truthful stop at rank zero;
- every continuing transition decreases rank;
- readiness and source correspondence hold.

For a certified starting point, the controller reaches a truthful stop within the initial rank’s number of modeled physical steps.

That is **not** a wall-clock guarantee. One modeled step could take unbounded real time unless the implementation supplies additional timing and availability assumptions.

## 6.4 Truthful stopping does not imply obligation discharge

Phase 9 adds a further distinction.

A controller can truthfully report `unknown` while a system obligation—such as reconciliation or cleanup—remains unresolved.

The obligation checker uses a rank on state/memory pairs:

- supplied edges decrease rank;
- other edges do not increase it before discharge;
- before discharge the controller cannot simply stop;
- enough supplied edges cannot occur while the obligation remains pending at every cut.

The checker does not promise that supply occurs.

Harness implications:

- The agent-facing request may finish while the system retains a durable reconciliation obligation.
- “We returned an honest error” is not necessarily “all work is complete.”
- A pending obligation needs an owner and a progress assumption or mechanism.

The Phase 12 blind-scheduler examples require care: their controllers never issue `stop`. Their terminal-safety certificates therefore establish ongoing readiness; the stop portion of the obligation theorem is vacuous. The supply-path bound carries the substantive discharge claim. Later examples explicitly exhibit actual stops.

---

# 7. Public evidence and who may conclude what

Phase 10 introduces projected controllers: tagged observations update only the addressed local controller. A particular blind scheduler receives only an indistinguishable tick.

The checked `ObserverSep` example separates:

- a global controller that sees a secret and can choose the matching action;
- projected controllers where one peer privately sees the secret but another must act, with no signaling channel.

The projected controllers cannot solve the specified task from both initial states, even with arbitrary memory carriers.

This is a direct warning for multi-agent harness models:

> A global verifier may know the whole world. A real subagent cannot act on facts that exist only in another subagent’s private context.

Phase 13 generalizes the scheduler’s public projection. Phase 14 proves a precise public-evidence condition:

A projected controller is terminal-safe across finite histories iff:

1. every report it chooses at a public history is true in every reachable state compatible with that public history; and
2. every reachable decision to continue is ready.

The compatibility relation is relative to the specified source, controller and initial configuration. The theorem does not claim that public evidence can always be computed efficiently or that the source has captured every real behavior.

### Harness uses

This machinery could help specify:

- which child replies a parent or scheduler must receive;
- whether a public `done` or `notDone` report is justified;
- which private observations can remain private without preventing safe continuation;
- how diagnostic redaction affects the decisions a controller can make.

It does not yet establish a general confidentiality or information-flow security theorem for a deployed multi-tenant harness.

---

# 8. Crash, retry and readback

## 8.1 Ambiguous outcomes

The crash models distinguish:

- failure before an effect;
- failure after an effect but before acknowledgment;
- confirmed completion;
- and uncertainty where both effect states remain possible.

For a non-idempotent operation, blind retry can duplicate an effect. If no additional evidence is available, a controller cannot necessarily give a definite truthful report and avoid duplication.

## 8.2 Retry authority is different from readback authority

Phase 8b sharpens an earlier bounded-retry result.

If authoritative readback is available immediately at a **quiescent** cut, the modeled controller can read once and issue a definite answer without retrying. The optimum is one modeled command in that interface.

In a separate interface where readback becomes available only after exhausting `r` retry credits, the checked retry-first bound is `r + 1` commands.

The distinction is architectural:

- **Readback** gathers evidence.
- **Retry** may cause an effect.

The presence of a read operation does not make an earlier non-idempotent retry safe.

## 8.3 Negative snapshots can race late effects

`CrashReadbackRace` tracks whether a write is still in flight. A negative snapshot while the request remains in flight can lead to either:

- no eventual application; or
- a late application after the snapshot.

If both yield the same observation and no further command is available in the modeled contract, a truthful final report must remain unknown.

Harness implication:

> “The service currently says absent” is not the same as “the request can never take effect.”

A definite negative requires some exclusion or quiescence mechanism appropriate to the real recipient.

---

# 9. Fencing, authority and tag reuse

## 9.1 The effect boundary is decisive

The formal fencing models distinguish:

- local knowledge that a worker has been replaced;
- a generation or holder identity;
- and the check performed at the actual effect boundary.

The split-check counterexample shows that:

```text
check current authority
→ another holder acquires
→ old holder commits
```

can permit a stale effect if checking and committing are separate transitions.

A local database can prevent stale **database settlement** while an old worker still sends a remote request. A remote effect is protected only if the recipient—or another mechanism at the relevant sink—enforces the needed contract.

## 9.2 Holder slots and one-shot effects

`FenceTags.lean` checks a specific holder-indexed interface:

- acquisition updates an authoritative logical generation;
- a live unused slot can admit and consume one effect;
- stale or spent slots do not admit that effect;
- slot age is bounded under the source’s rules.

The model excludes arbitrary external token copies and bypasses of the atomic sink. Those are not incidental details: a deployment must enforce or separately model them.

## 9.3 Modular tags require a real age bound

For the specified bounded-tag router, exact routing exists iff:

\[
H + D \le M
\]

where the model’s parameters describe the live window, extra admissible stale window and number of tag values.

If tags wrap while arbitrarily old requests remain admissible, old and current requests can have the same tag.

This is a logical generation-age result—not a generic theorem that a lease timeout prevents stale requests. Real elapsed time, clocks, request lifetime and delayed token copies need their own contracts.

---

# 10. Deduplication, retention and information limits

## 10.1 A missing recent key is not always fresh

A bounded recency list can forget an identity that was previously processed. Once full, the same visible retained list can correspond to:

- a history where a missing identity is genuinely new; or
- a history where it was processed earlier and evicted.

Under the Phase 8b take-only model’s assumptions—including no resets or independent removals and independently supplied fresh receipt histories—duplicate freedom requires returning `unknown` on full-store misses. Under-full misses can be fresh in that specific model because the retained list still covers the relevant preparation history.

This is not a universal rule for arbitrary caches. If a real store can delete records independently, “under-full” may no longer imply complete history.

## 10.2 Exact lifetime membership has a cost

Core3 proves lower bounds for specified exact deduplication interfaces.

For one bounded scan/query interface over `m` identities, a deterministic Moore controller requires:

\[
2^m + 2
\]

modes for `m > 0`: `2^m` continuing modes distinguish subsets and two additional modes represent distinct Boolean stops.

For a separate natural-identity interface, the corpus proves no fixed finite controller and no faithful finite closed presentation of the stated exact behavior.

The scope matters:

- These are not claims that all deduplication is impossible.
- A conservative reject/unknown policy can be safe with less information.
- A system can use an external durable store.
- Weaker or time-bounded semantics change the problem.
- The state and operations of an external store still count in the combined system.

## 10.3 Harness use

A durable backend must specify:

- operation-key namespace and scope;
- how long deduplication is authoritative;
- whether keys can be reused;
- what deletion, backup restore or archival means;
- what a miss permits the system to conclude;
- and whether the admission path can actually query historical evidence.

Retention is therefore not merely a storage optimization. It can alter the set of safe future actions.

---

# 11. Optional probability and adversarial scheduling

## 11.1 Probability is not mandatory in the execution core

Core3’s general source and controller interfaces are possibilistic. Phase 4 adds finite-rational probability separately:

```text
state × command → finite menu of distributions over (observation, successor)
```

This separates:

- **nondeterministic branch selection**; and
- **random sampling within the selected branch**.

That distinction is appropriate for a harness where some behavior is a policy or adversarial scheduling choice and some may be modeled statistically.

## 11.2 Support-level certainty versus quantitative probability

For the specified finite horizon and source correspondence, Core3 proves that probability one of a truthful stop agrees exactly with the corresponding support-based forced-stop property.

But equal possible outcomes do not determine quantitative reliability. The escalation example has identical support in two kernels while one reaches the relevant stop with probability `9/10` and the other `1/10`.

Further, two different scheduler branches are not equivalent to one probability distribution with the same union of outcomes. Branch grouping affects worst-case behavior.

## 11.3 Same I/O, different predictions

The DA0/DA3 example has two states that are equivalent under the checked raw I/O relation but yield different next-service predictions:

- `401/850` in one case;
- `359/670` in the other.

The corresponding controller still has a sure truthful stop in both cases.

Harness implication:

> A state abstraction adequate for safety may be inadequate for prediction, scheduling or risk estimation.

## 11.4 Scheduler scope

Phase 5 formalizes explicit finite-history randomized schedulers for its quantitative analysis. The scheduler can see the modeled state/history and the realized initial state; it chooses a branch before the next random draw.

The checked recurrence gives the exact worst payoff for that scheduler class and finite horizon, attained by a horizon-indexed deterministic Markov rule on state and controller memory.

This is **not automatically a model of real LLM behavior**, a fair operating-system scheduler, or an information-restricted multi-agent scheduler.

## 11.5 Coupling and quantitative transport

A probabilistic map uses couplings to relate distributions while preserving appropriate observations and successor relations. The checked result transports a one-way lower payoff guarantee under its stated readiness, truth, branch-matching and coupling conditions.

That is useful for comparing implementations or abstractions that do not use identical internal state. It is not a general theorem that all coupling maps compose or that support-equivalent systems have the same probabilities.

---

# 12. Concurrency and shared-state composition

## 12.1 Phase 2: independent synchronous products

The Phase 2 product theorem applies under strong assumptions:

- product initial beliefs;
- synchronous product commands;
- Cartesian successor structure;
- disclosure of both reports;
- permissions that factor by conjunction.

Under those conditions, joint and local winning behavior factor in the stated way.

The corpus also checks counterexamples showing why real systems may violate these assumptions:

- correlated initial states;
- observations coupling the components;
- joint permission guards;
- asynchronous scheduling;
- hidden scheduler choices.

## 12.2 Phase 9: shared-state interleaving

`SharedCompose.lean` composes two components over:

```text
shared state × left local state × right local state
```

Each tagged action selects one component. That component updates the shared state and its own local state; the other local state is framed.

Exact component row correspondence lifts to exact composed paired rows and permissions. A supplied global terminal truth test can also be related to the composed source.

The rely-guarantee invariant result requires more than each component preserving its own local invariant. Each component’s shared-state update must also preserve the other component’s invariant under the joint assumptions.

A checked counterexample shows local preservation alone is insufficient.

### Harness analogue

Two workers can each obey their local budget rule while jointly violating a global budget if they both act on stale shared credit.

The formal lesson is not that every operation must be serialized. It is that the chosen interleavings, shared invariants and effect boundaries must be explicit.

## 12.3 Equal endpoints do not establish safe commutation

`Commutation.swap_separation` provides two paths with the same endpoint and the same bag of tagged replies, but only one order is permitted and follows the chosen policy.

A harness therefore cannot establish safe parallelism merely by observing that two executions ended with the same files or rows. Intermediate permissions, observations and effects can matter.

---

# 13. Local certificates and compositional verification

Phase 14 introduces `CompositionalCert.lean`.

A local certificate is checked against:

- one peer’s own state and controller mode;
- its own successor rows;
- a finite shared-state rely row describing changes allowed from the other peer.

The checker does not enumerate the other peer’s private state or controller mode. Given:

- exact local rows;
- coverage of the abstract rely;
- proof that own transitions satisfy the advertised guarantee;
- and matching stability conditions;

local certificates lift to joint safety for the specified composition and public scheduler.

This is one of Core3’s most promising results for harness design. It suggests that some worker or subagent components can be checked locally rather than constructing a complete private-state product.

The limitations are important:

- The shared-state rely can still be large.
- Coverage and guarantee proofs are substantive obligations.
- This is not a general polynomial-complexity result.
- It does not automatically cover dynamically created peers or arbitrary asynchronous communication.
- Local safety alone does not prove terminal truth, fairness or end-to-end task completion.

## Per-peer progress

`NonCircularLocalObligation` separates one peer’s own progress supply from the other peer’s safety guarantee. The other peer must not increase the local rank, but need not itself satisfy a progress obligation.

A checked witness shows that arbitrarily many supplied steps for peer 1 can occur while peer 2 remains pending, even though peer 2 has an available completion.

Harness implication:

> Aggregate throughput is not evidence that every pending child or operation is progressing.

Per-operation scheduling and obligation accounting may be needed if the intended contract includes per-child progress.

## Executable local obligation checking

Phase 15 adds [`certifyLocalObligation`](../formal-agent/formalization/core3/CompositionalCert.lean), an executable check for a supplied local rank certificate. For every listed undischarged configuration, it checks that the rank is positive, decreases on the peer's own supplied transitions, and does not increase on its unsupplied transitions or the shared-state rely transitions. **Readiness and certificate closure are separate checks**, not consequences of this rank check alone.

Its source-soundness theorem assumes exact local correspondence, Boolean tests that reflect discharge and supply, and a finite rely row covering the other peer's actual shared-state guarantee. Under those assumptions it establishes the local obligation used by the compositional argument. The guarantee itself and rely coverage remain proof obligations.

The `NonUnitCompositional` witness uses one durable Boolean gate and a private Boolean completion state for each peer. It checks two four-entry local lists rather than enumerating the sixteen joint state/mode configurations in that example, including scheduler modes. Both composition soundness theorems apply and an actual path reaches both completions. Only the addressed environment completion counts toward that peer's bound.

This is a checked example of local obligation verification with nontrivial private state, **not** a general complexity bound or a guarantee that supply eventually occurs.

---

# 14. Crash boundaries and durable state

## 14.1 Durable versus volatile coordinates

`CrashBoundary.lean` separates state into durable and volatile components. A modeled crash resets volatile state to a chosen default while leaving durable state unchanged.

Under its source rules, invariants of durable state that are preserved by normal transitions survive every finite path containing modeled crashes. A counterexample shows that a volatile invariant need not survive.

This formal separation is useful, but it is a **modeling assumption**: calling a coordinate durable does not make a real database, disk or service durable. An implementation must establish that its actual crash/recovery behavior refines that source contract.

Controller memory is also separate from durable protocol state. The crash lift does not automatically prove that controller memory is persisted, reconstructed or erased.

## 14.2 Controller modes are not total system memory

Phase 11 gives a family with a one-mode controller but arbitrarily many possible durable values that can be distinguished after reset.

Therefore:

- a small controller does not imply a small total system state;
- storage hidden behind a database or service remains part of the overall computational and informational system;
- memory claims need to state which carrier is being counted.

---

# 15. FIFO mailboxes and durable inboxes

## 15.1 Phase 11: volatile pending queue

The mailbox model has:

- FIFO work and cancellation items;
- capacity `B`;
- reserved cancellation quota `R`, under `R ≤ B`;
- explicit admission/refusal;
- service, deferral and targeted in-place withdrawal;
- durable processed/withdrawn status lists.

The service-bound result uses occurrence position as a rank. From an initially bounded queue, the same occurrence cannot remain pending at every cut through `B` actual service replies.

It is a bound in **service replies**, not:

- elapsed time;
- number of polls;
- number of crashes;
- or a guarantee that service will occur.

The model also has two relevant scheduling counterexamples:

- A FIFO cancellation behind its target can be too late.
- Strict cancellation-first scheduling can starve ordinary work.

## 15.2 Safe terminal records do not preserve pending work

In `MailboxCrash`, processed and withdrawn decisions are durable but the pending FIFO is volatile. A checked trace shows:

```text
accept work → crash clears queue → empty service
```

The work is neither processed nor withdrawn.

The model can therefore preserve local at-most-once terminal decisions while failing to preserve an accepted pending obligation.

This is an especially useful harness lesson: **at-most-once is a safety property, not an eventual-processing guarantee.**

## 15.3 Phase 12: durable inbox

`MailboxDurable` changes the modeled boundary: the whole mailbox store, including the FIFO, is durable; only an unread cache bit resets.

The source proves preservation of the queue, pending status and occurrence rank through modeled crashes. The service-count bound survives those crashes.

Important limits:

- The model retains the **entire queue**; it is not a proof of partial-retention recovery.
- The reset cache is not a model of a complex worker restart.
- Service is not guaranteed to occur.
- Local processing is not exactly-once external delivery.
- Queue capacity does not bound the terminal-history store.

For a real harness, durable acceptance would require a transaction and recovery protocol that actually realizes this source contract.

---

# 16. Delegation and subagents

## 16.1 One-credit parent/child delegation

Phase 12’s `Delegation.lean` contains a bounded parent/child protocol with:

- separate local Moore controllers;
- addressed replies;
- a blind alternating scheduler;
- a durable channel;
- one credit split between parent and child;
- spawn, revoke and reclaim/join;
- child deferral and completion;
- modeled crashes.

The durable phase determines whether credit is with the parent or child. The equality

\[
\text{parent budget} + \text{child allocation} = 1
\]

is a **definitional split of one credit**, not an independently derived conservation law for arbitrary accounting systems.

The protocol distinguishes:

1. parent revocation;
2. child completion or quiescence;
3. parent reclaim/join.

Reclaim before quiescence returns `waiting`. A successful reclaim reports the result and returns credit.

## 16.2 Revocation is not quiescence

The model checks that moving revocation into volatile state can permit an orphan effect after a crash.

A further information-separation result considers two cuts:

- one where revoke succeeded;
- one where a crash interrupted revoke.

If the child and scheduler cannot distinguish the cuts, then requiring the child to attempt work at the live cut forces the same attempt at the revoked cut. Without the modeled fence, the environment can execute the orphan effect.

The result depends on the specified interface and availability premise. A policy that refuses to work in both states avoids that particular failure but gives up the required attempt.

## 16.3 Two-child first-result protocol

Phase 14’s `MultiDelegation.lean` models:

- a parent and two projected children;
- three independently updated durable credit balances;
- grants and refunds;
- two children attempting the same key at one recipient;
- a first successful result that installs a recipient fence.

The checked finite-path invariants include budget conservation and rejection of the later attempt under the inherited recipient guard. Concrete projected paths reach truthful stops for either winner.

This is a meaningful subagent example, but not a general subagent framework. It is fixed to the named two-child, one-recipient protocol.

### Phase 15: split effects, winner attribution and credit reclaim

[`SplitWinnerRefinement.lean`](../formal-agent/formalization/core3/SplitWinnerRefinement.lean) separates dispatch, recipient commit, fence installation, winner recording, refund and quiescent join. Two children have private durable completion bits and credits; a single volatile `(child, key)` slot can be erased by an environment crash. A dispatch requires a held reservation and a free wire before join, but does not use a permanent launch lock. A first application and a deduplicated acknowledgment have distinct replies.

From the empty start, the modeled recipient's fencing and deduplication ensure that, for every controller, finite path and natural key, the effect log contains the key at most once and the duplicate/orphan flags remain false. A retry after fencing can reach the recipient but is rejected, including for a fresh key. This is a property of the modeled recipient guard, not a guarantee about an arbitrary external service.

The checked `split_commit_winner_divergence` path separates that effect property from first-applier attribution:

1. Both children receive credit.
2. Child 1 dispatches and first applies key `0`.
3. A crash erases the volatile wire before bookkeeping.
4. Child 2 retries the key and receives a deduplicated acknowledgment.
5. Child 2 records itself as the winner.

The effect log still contains the key only once, but the recorded winner is not the first applier. This refutes the **modeled split recording rule** as a first-applier attribution mechanism; it does not rule out a split design with durable authoritative attribution. A product contract must distinguish first effect, first usable response and recorded winner if those are meant to differ.

`split_commit_refund_traps_credit` gives a separate commit/crash path where total credit remains two but a child still holds a credit after the wire is lost. An explicit refund reclaims it, and `refund_idempotent` shows that repeating the refund without a new grant does not transfer credit again. **Conservation does not imply automatic or eventual reclaim.**

The fixed-key completion slice checks local safety and obligation certificates for both private Boolean carriers. The left obligation has rank one at a credited left in-flight start and ignores right replies: only its addressed environment application or deduplicated completion supplies it. Crash, deferral, rejection, dispatch, grants, refunds, fencing, winner recording and join do not count as that supply. The finite certificates do not establish unconditional completion or a wall-clock bound.

## 16.4 Relevance to RLMs

A bounded RLM-like harness could be modeled using:

- parent/child or peer controllers;
- explicit request and response identities;
- bounded recursive slots;
- resource reservations;
- projected observations;
- mailbox and crash contracts;
- and modeled external model calls.

Core3 does not yet provide a general theorem for unbounded recursive model calls, arbitrary generated programs, dynamically growing process trees or independently scheduled children with general communication.

The abstract spine can use infinite state types. The finite synthesis algorithms require finite, executable presentations or justified abstractions.

---

# 17. Non-atomic remote effects

## 17.1 The remote-delegation model

Phase 13’s `RemoteDelegation.lean` separates:

- durable local authority and receipt state;
- durable recipient effect log and fence;
- a volatile request/receipt channel.

Dispatch, remote commit, local receipt delivery, local revoke and recipient fencing are different transitions. A crash can erase the volatile request or receipt while preserving the durable records.

This is much closer to a distributed harness than an atomic “call tool and get result” model.

## 17.2 Three independent failure mechanisms

The corpus checks separate counterexamples:

1. **Without recipient fencing:** in-flight work can commit after revocation.
2. **Without recipient deduplication:** commit, crash and retry can apply the same key twice.
3. **Without sufficient public quiescent acknowledgment:** two actual histories can look the same to the scheduler but require opposite truthful reports.

These mechanisms solve different problems. A local revoke is not a recipient fence; a fence is not deduplication; deduplication is not evidence that the effect happened.

## 17.3 Positive result and scope

With the modeled recipient fence and deduplication enabled, an all-key finite-path invariant proves at-most-once membership in the recipient’s effect log from the empty state, for arbitrary controllers in the modeled source.

A separate finite certificate at launch key `0` checks terminal safety and conditional obligation discharge. Concrete paths reach both truthful reports.

The modeled quiescent join is strong: it can determine that no request remains pending, install a recipient fence and report membership in the recipient’s effect log. An arbitrary external API may not offer an equivalent operation.

## 17.4 Phase 14: durable in-flight work

`PublicEvidence.lean` also studies a variant where the recipient retains a durable dispatched-key slot across a local reset. The recipient can commit after the local volatile copy is erased.

This models a key real-world possibility:

```text
local process crashes ≠ remote request disappears
```

The result is still relative to the specified recipient and crash source, not a proof about real networks or services.

## 17.5 Phase 15: split bookkeeping and public status

The split-winner source retains the recipient fence and idempotency guard while exposing first application, deduplicated acknowledgment and subsequent bookkeeping as separate transitions. From the empty start its all-key finite-path invariant proves at-most-once modeled effects, independently of the fixed-key completion certificates. It does **not** establish first-applier attribution or automatic credit reclaim; the counterexamples in §16.3 show why those need separate contracts.

With no public recipient status, the model's apply-before-crash and defer-before-crash histories remain publicly indistinguishable, including through hidden fenced joins with opposite truthful outcomes. At that cut, `JustifiesStop` rejects either definite report. The specified two-report interface has no `unknown` alternative, so a safe projected controller must continue rather than guess. With a public, fenced quiescent join, the exact report is justified and concrete projected paths reach both `committed` and `notCommitted` stops.

The evidence comparison holds physical fencing and idempotency fixed while changing the public observation. Its join and crash behavior remain modeled participant contracts, not guarantees of real services. In this split model the local `peer` source relation is defined from the executable row list, so its checked row correspondence is not an independent correspondence proof to an external implementation.

---

# 18. Where Core3 converges with harness design

The following are **applications and design interpretations**, not claims that Core3 already implements the corresponding runtime feature.

| Harness concern | Relevant Core3 structure | Potential use |
|---|---|---|
| **Tool invocation** | Commands, permissions, paired observations/successors | Specify what calls can do and what their replies mean. |
| **Agent context** | Controller memory, observations, beliefs | Analyze which decisions can be made from the information actually exposed. |
| **Error reporting** | Terminal truth predicates, public evidence | Prevent definite reports that are false in a compatible state. |
| **Retries** | Crash cuts, idempotence and readback | Separate safe redispatch from inspection and unknown outcomes. |
| **Operation identity** | Deduplication models and exact-history bounds | Define key scope, replay and retention semantics. |
| **Authorization** | Permission predicates, fencing, dispatch models | Specify where stale authority must be rejected. |
| **Workers and jobs** | Crash boundaries, obligations, progress ranks | Distinguish accepted work, completion, cleanup and unresolved duties. |
| **Queues** | FIFO mailbox, reservation, withdrawal, service bounds | Analyze admission, cancellation races, loss and starvation. |
| **Subagents** | Shared composition, projected controllers, delegation | Model local observations, shared budgets and parent/child protocols. |
| **Speculative parallel work** | Two-child first-result and split-winner models | Separate duplicate-effect prevention, winner attribution and losing-child behavior. |
| **Resource accounting** | Shared-state invariants, credits, relies and refund witnesses | Prove selected conservation properties and separately test reclaim after failure. |
| **Stochastic outcomes** | Finite laws, schedulers, couplings | Analyze bounded quantitative properties under an explicit probability model. |
| **Test oracles** | Executable tables, checkers, certificates | Generate and check traces for modeled contracts. |
| **Implementation refinement** | `Corresponds`, `GameMap`, coupling transport | State the proof obligations connecting source, abstraction and implementation. |

---

# 19. Where it could be useful immediately

## 19.1 As a vocabulary for backend contracts

Before implementation, use Core3’s distinctions to write contracts for:

- admission versus dispatch;
- local commit versus remote effect;
- effect identity versus delivery identity;
- authorization versus physical ability;
- acknowledged versus completed;
- timeout versus quiescence;
- truthful unknown versus resolved obligation;
- durable versus volatile state.

This does not require embedding Lean into the runtime.

## 19.2 As a source of negative controls

Many Core3 countermodels are natural targets for tests against a future harness:

1. **Omitted branch:** a table or adapter ignores a real successor.
2. **Blind retry:** an effect happened, acknowledgment was lost and retry duplicates it.
3. **Readback race:** negative snapshot precedes late application.
4. **Split fence:** authority changes between check and effect.
5. **Retention collision:** missing key may be fresh or evicted.
6. **Local-invariant failure:** one peer changes shared state and invalidates another’s assumption.
7. **Volatile inbox loss:** accepted work disappears after a crash.
8. **Queued cancellation too late:** cancellation reaches the head only after the target is processed.
9. **Priority starvation:** cancellation traffic prevents ordinary work from being served.
10. **Hidden private observation:** a controller is expected to act on information it never received.
11. **Remote receipt loss:** the remote effect exists but the local record does not.
12. **Aggregate-progress mistake:** one child’s activity is counted as progress for another.
13. **Winner attribution after retry:** child 1 applies, a crash loses bookkeeping, and child 2 receives a deduplicated acknowledgment. A first-applier contract must not credit child 2.
14. **Stranded credit:** an effect commits and a crash occurs before refund. Conservation must not be mistaken for successful reclaim; repeat refund must obey the specified idempotency contract.

An implementation may intentionally choose a different contract. In that case, the test should reflect the chosen contract rather than assuming every Core3 model is normative.

## 19.3 As an oracle for bounded property tests

The executable definitions and checkers can support stateful property testing:

- generate commands and controlled fault events;
- update a set of model-compatible states;
- exercise the product through its public boundary;
- compare observations and independently measured effects against the permitted model outcomes.

After an ambiguous timeout, the test oracle should generally retain multiple possible states rather than inventing a definite outcome.

The test harness would still need an explicit executable interface to the relevant Lean model or a separately justified translation. The repository’s checked Lean functions are not, merely by existing, a finished external test-runner API.

## 19.4 As a guide to model-checking

TLA+/TLC could investigate questions not discharged by the current finite-prefix results, such as:

- infinite schedules;
- explicit fairness;
- eventual service under specified assumptions;
- repeated crash/recovery;
- liveness of obligation discharge.

Alloy could explore bounded structural and relational counterexamples involving identities, ownership, shared budgets and delegation.

The models should share a written contract with Core3. A passing bounded model-checker run and a Lean theorem about a differently scoped source do not automatically establish a common property.

---

# 20. Major gaps and possible oversights

The following are areas that need more work before treating Core3 as a formal specification of a production agent harness. Some are explicit open boundaries in the corpus; others are integration risks inferred from its current shape.

## 20.1 Implementation correspondence is not yet established

The largest gap is connecting a formal source to:

- actual PostgreSQL transaction behavior;
- worker code;
- process supervision;
- network transports;
- external recipients;
- provider adapters;
- and crash/restart behavior.

A source/table correspondence proves the table matches its formal source. It does not prove that either one includes every behavior of a deployed implementation.

A useful first target is one logical operation with explicit admission, dispatch, effect, acknowledgment and recovery transitions.

## 20.2 External recipient contracts are strong and heterogeneous

Some positive examples assume a recipient can:

- deduplicate keys durably;
- enforce a fence at the effect boundary;
- preserve in-flight work;
- expose authoritative effect membership;
- or provide a quiescent join.

Real services differ. Some may expose only a timeout and no reliable query. The harness needs contract classes for weaker recipients, including unresolved outcomes.

No local PostgreSQL transaction can automatically grant a remote service those properties.

## 20.3 Atomicity and transaction isolation are not implementation proofs

Formal source edges are atomic at the level chosen by the model. A real implementation may need multiple SQL statements, locks, transaction retries and remote calls.

The research does not, by itself, establish:

- which PostgreSQL isolation level is sufficient for a given invariant;
- whether a worker claim and an external effect are atomic;
- behavior under failover or ambiguous commit acknowledgment;
- or correctness of a particular schema and query set.

Those require a concrete database protocol and environment assumptions.

## 20.4 Unsolicited events and internal interruption

The environment-crash lift offers a crash as an alternative outcome to a modeled continue command. That is useful, but it is not a full semantics for every possible interruption point inside a long-running program, database transaction, process tree or network send.

A real agent runtime may also receive events while it is not actively polling. Encoding those events through queues or interleavings is possible, but the relevant source semantics and correspondence must be supplied.

## 20.5 General subagent lifecycle is still open

The corpus now has separate observations, shared-state composition and one-/two-child examples. It does not yet establish a general framework for:

- unbounded dynamic spawning;
- recursive delegation;
- arbitrary parent-child trees;
- independently scheduled peers;
- general message delivery;
- authority transfer across nested agents;
- or cancellation and join of an entire dynamic subtree.

The present examples are valuable building blocks and counterexamples, not a universal multi-agent theorem.

## 20.6 Fairness, time and availability are limited

Most later results quantify over finite paths. Conditional discharge is indexed by supplied events, not elapsed time.

The corpus does not generally establish:

- that a worker is eventually scheduled;
- that a recipient eventually replies;
- that crashes eventually stop;
- that a timeout implies quiescence;
- or that an obligation completes within a wall-clock deadline.

Adding fairness can make liveness true only if the fairness assumption is appropriate for the deployed system.

## 20.7 Complexity can dominate

The finite algorithms are computable, but many are exponential in the number of states or beliefs. Antichains and local certificates can improve representation under useful conditions; neither removes the worst case for arbitrary interfaces.

Potential hidden costs include:

- generating complete state and transition tables;
- equality tests over observations and states;
- constructing shared rely rows;
- checking guarantee coverage;
- storing certificates;
- and representing operation identities or historical evidence.

A practical verifier may need bounded domains, carefully selected abstractions, incremental checks or offline analysis. Each optimization must preserve the relevant property.

## 20.8 Security and confidentiality need separate contracts

Permission is modeled, and local observation is explicitly separated. That does not yet amount to a full security model for:

- authenticated principals and credentials;
- capability leakage or forgery;
- tenant isolation;
- timing and error-message side channels;
- malicious tool outputs or prompt injection;
- or a compromised worker bypassing the broker.

Those concerns can be expressed as additional state, observations and invariants, but they are not automatically solved by the existing permission predicate.

## 20.9 LLM and task semantics are largely outside the current proofs

Core3 can model an LLM response as an observation or a probabilistic outcome under a specified law. It does not establish:

- whether the model understood a user’s request;
- whether a generated program is semantically correct;
- whether a retrieved source is truthful;
- whether a delegated answer is useful;
- or whether the user’s broader task was achieved.

A safe, truthful execution report can coexist with a poor or incorrect agent decision. Those require additional task-specific contracts and empirical evaluation.

## 20.10 Public evidence is model-relative

The Phase 14 public-evidence theorem is precise, but its compatible states depend on:

- the source transitions;
- the chosen controller;
- the initial configuration;
- and the observation projection.

If a real recipient can produce an outcome omitted from the source, the model’s evidence criterion can wrongly certify a report as justified. The theorem is not a substitute for source adequacy.

## 20.11 Probabilities require justified models

The finite-rational layer proves properties of specified distributions and scheduler classes. It does not infer a probability distribution for a deployed LLM, network or service.

The worst-case scheduler’s visibility is a substantive assumption. Different scheduler information or branch-selection rules can produce different quantitative conclusions.

## 20.12 Oracle and test-suite integration is still a project

Core3 has executable Lean definitions and checked certificates. A production property-testing setup would still need:

- a stable external invocation or extraction interface;
- trace serialization;
- state/identity mapping;
- controlled fault injection;
- a model of ambiguous outcomes;
- test generation and shrinking;
- and negative controls showing that tests reject plausible defects.

The oracle can confirm properties relative to the modeled contract. It cannot independently prove that the contract captures the whole real system.

## 20.13 Some claims are intentionally narrower than their names suggest

A future reader should check the ledger rather than infer scope from theorem names:

- Phase 12’s blind schedulers do not issue terminal stops; their stop-related obligations are vacuous.
- A model’s durable state is preserved by the defined crash transition; that is not a proof of PostgreSQL durability.
- A `B3` result is tied to a named interface and objective, not a blanket classification of every system with the same storage label.
- A local certificate avoids enumerating another peer’s private state under stated rely/guarantee conditions; it is not a general scalability guarantee.
- “At most once” in the mailbox concerns modeled local processing, not arbitrary external delivery.
- Phase 15's split-winner counterexample refutes the modeled recording rule, not every possible non-atomic winner protocol. Its finite key-`0` certificates are distinct from the arbitrary-key finite-path effect invariant.
- Phase 15's local obligation rank checker does not itself establish readiness, closure, rely coverage or eventual supply; those are separate checks and assumptions.

---

# 21. A practical bridge from Core3 to a real harness

A conservative first end-to-end target would be **one logical operation, two workers and one controlled recipient**.

## Contract

Specify:

- operation and delivery identities;
- durable admission;
- worker claim and generation;
- exact permitted dispatch transitions;
- recipient effect and deduplication contract;
- receipt delivery and loss;
- cancellation/revocation;
- readback and quiescence;
- terminal reports and pending obligations;
- winner-attribution and resource-reclaim semantics after retries and crashes;
- retention and key-reuse rules.

## Formal model

Use Core3 to state:

- paired outcomes for each command;
- what each participant observes;
- the source’s safety and report-truth predicates;
- shared-state invariants;
- conditional discharge and supply;
- and the finite or bounded assumptions needed by the executable checker.

## Independent exploration

Use TLA+/TLC or Alloy where they answer distinct questions:

- enumerate bounded interleavings and structural counterexamples;
- explore fairness assumptions;
- compare the resulting traces with Core3’s source contract.

A trace found by one tool is not automatically a theorem or an implementation failure.

## Test driver

Build stateful tests against a controlled effect participant:

- dispatch can be delayed;
- effect can happen before acknowledgment is lost;
- readback can race an in-flight request;
- recipient fencing and deduplication can be enabled or removed;
- crashes and worker replacement can be inserted at specified boundaries.

Test the model, the driver and deliberately defective controls before testing the product.

## Implementation

Implement the selected PostgreSQL protocol and show how its transactions and effect-participant behavior relate to the source model. Fault injection and property testing provide evidence and counterexamples; a general refinement claim requires a stronger argument.

---

# 22. Overall assessment

Core3’s most valuable contribution is a disciplined separation of concepts that real agent harnesses routinely collapse:

- **possible state** versus **observed report**;
- **permission** versus **physical capability**;
- **truthful stopping** versus **progress**;
- **request completion** versus **obligation discharge**;
- **local authority** versus **recipient-enforced authority**;
- **deduplication evidence** versus **freshness**;
- **controller memory** versus **total durable state**;
- **individual safety** versus **compositional safety**;
- **at-most-once effect** versus **correct winner attribution** and **credit reclaim**;
- **possible outcomes** versus **probability distributions**;
- and **a correct finite model** versus **a correct implementation of it**.

The convergence with agent harness design is therefore substantial. Core3 is not merely an abstract analogy: it contains executable checkers, formal source contracts and counterexamples for many of the actual failure boundaries a transactional agent runtime must confront.

The remaining gap is the hard one: **choose real operational boundaries, expose the actual participant guarantees, and connect the implementation to the model without omitting behavior.** The corpus is a strong foundation for doing that work; it is not yet the finished bridge.
