# Bounded TLA+ crossover scenarios

These are finite abstractions, not runtime tests or refinement proofs. See the [executed receipt](../../evidence/reports/phase-2.md) for exact commands, results and graph exports. `obs` is an audit label paired with each successor, not scheduler input. Use ordinary breadth-first TLC, not simulation or `-dfid`. All configurations disable deadlock checking because terminal states and stuttering are allowed.

| Module | Fair pass | Matched unfair counterexample | Reachability queries (intentionally false invariants) |
|---|---|---|---|
| `Mailbox` | `MailboxFair`, `EventuallyResolved` | `Mailbox`, same property, no service fairness | `MailboxWitness`: `NeverWorkFirst` |
| `Recovery` | `RecoveryFair`, `EventuallySettled` | `RecoveryUnfair`, same property, no timeout/reclaim/dispatch/receive/settle fairness | `RecoveryWitness`: `WitnessSplit`; `RecoveryFence`: `NeverRecipientFenced`; `RecoveryNoFence`: `NeverOldEffectWithoutFence` |
| `Supply` | `SupplyFair`, `BothEventually` and `LeftEventually` | `SupplyUnfair` and `SupplyLeftUnfair`, respectively | — |

A parser error, incomplete transition, deadlock or unrelated invariant violation is not a counterexample to a named property.

## Mailbox

Capacity is 2, reserve 1; the offer alphabet is work 0, cancel 0, defer and service, plus direct withdraw 0. Admission, direct withdrawal and service of the FIFO head each atomically update the store and observation. `accepted` is a durable ghost set by successful work admission; it is not a Lean store field. Every normal operation fills the cache; crash clears the cache and retains the store. `Capacity`, `DurableAcceptance` and `Exclusive` check the stated bounded constraints. `MailboxFair` assumes weak fairness of `Service`; after acceptance and until resolution, service remains enabled. Removing just this assumption permits pending work to remain indefinitely.

A reproducible corner is `Arrive(Work)` / `workAccepted`, `Arrive(Cancel)` / `cancelAccepted`: the queue is `<<Work, Cancel>>`, so intentionally false `NeverWorkFirst` fails. Continuing `Service` gives `processed`, followed by `Service` / `tooLate`; the cancel cannot jump the work. Alternatively, after the first arrival `Withdraw` gives `withdrawTrue` and atomically removes work. A work arrival while the work slot is occupied gives `workRefused`; a cancel then fits the reserved slot. The crash following an accepted arrival preserves the work.

The `mailbox-durable` oracle uses capacity 2, reserve 1, one command identity and all four offers above. Normal outcomes map to an `environment` event/result or a `withdraw` Boolean; a crash is possible for either command. The projection drops the `accepted` ghost and audit label from state, retains queue order, and maps singleton history sets to ordered lists. The exported graph is compared to every Lean row at every reachable projected state in this configuration.

## Worker recovery and recipient

One durable operation begins accepted, with A holding generation 1. Two workers with at most one dispatch each and two generations bound the model. `Timeout` changes local authority only; `Reclaim` assigns it to B. Separately, `InstallFence` advances the recipient's generation threshold. `Dispatch` records durable pending work. `Receive` checks that separate threshold, then rejects, applies or deduplicates. A single pre-timeout crash drops volatile receipts but not pending work or the durable first applier. `Settle` records a winner from the current owner's matching receipt; unauthorized requests are rejected without changing durable state.

`RecoveryNoFence` demonstrates A's delayed work applying after timeout before installation of the recipient fence. `RecoveryFence` shows the same dispatch/timeout prefix followed by actual fence installation and rejection. `RecoveryWitness` shows A applies, a crash discards A's receipt, then B reclaims, deduplicates and settles: `first = A`, `winner = B`, exactly one application. The model assumes idempotence, not an arbitrary retry count or external runtime guarantee. `NoPrematureStop` only guards its winner bookkeeping, not a public terminal report; it does not prove quiescence or a general public-compatibility theorem.

Timeout/reclaim, generation tags and their stale authority checks are explicit runtime-oriented extensions, not Lean transitions. Compare rather than equate the delayed queue/crash to `durable-in-flight` and the applied/lost-receipt/deduplicated-winner divergence to `split-winner`; those frozen states and commands have different wire, budget, and authority structure. This model records attribution on application, whereas frozen split bookkeeping may record a different winner. Its immutable `first` deliberately preserves that distinction.

Weak fairness applies separately to `Timeout`, `Reclaim`, and each worker's `Dispatch`, `Receive` and `Settle`. Crash, fence installation and rejection are not fair actions. Timeout remains enabled until settlement in generation 1; B's receipt cannot be lost under the single pre-timeout crash bound. The matched unfair config changes only fairness. Its counterexample applies under B and then stutters without settling.

## Addressed two-child supply

The shared state starts at `(gate,leftDone,rightDone) = (false,false,false)`, matching the frozen `compositional-cert` initial state. `LeftSupply` changes it to `(true,true,false)` and `RightSupply` then to `(false,true,true)`; `leftSupplied` and `rightSupplied` are addressed observations. `LeftDefer` and `RightDefer` do not supply either child. Project away `tick` and `obs` to compare these normal edges with `NonUnitCompositional` through the oracle; a source scheduler sees `unit`, not the addressed audit observation. The state-changing `RightTick` is explicitly runtime-only peer activity, not a frozen supply edge and not left supply. With `RightTick` alternating forever from the initial state, the right peer actively takes edges while left remains pending; aggregate activity is not addressed progress. This does not pretend that frozen right supply is enabled while its gate is false.

All supply configs assume weak fairness of `RightTick`; the fair one adds weak fairness of each addressed supply. Removing those two clauses (same states and actions) admits active peer behavior that starves the other child. `SupplyLeftUnfair` exhibits the right peer ticking while left stays pending; `SupplyUnfair` exhibits the right peer failing to supply its own pending obligation after left completes. The full reachable graph agrees with the Lean rows after removing `RightTick` and the checker stutter edges, not after identifying activity as addressed supply.
