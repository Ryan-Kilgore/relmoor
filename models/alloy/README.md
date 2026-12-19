# Bounded Alloy identity crossover

`Crossover.als` is an explicit relational before/after model, not a temporal
Alloy model. It has no global safety facts: command premises are local, so the
negative controls remain reachable. Every command fixes all identity scopes
and uses signed 4-bit integers (range -8 through 7); the largest set counted
has four operations, so the capacity comparisons cannot overflow. `Before`
and `After` are exactly one snapshot each. Unmentioned snapshot fields are
unconstrained; each transition only claims the update it specifies.

## Run and interpret

From the checkout root, after `scripts/setup-model-toolchain.sh` has provisioned
the pinned Alloy 6.2.0 distribution, run:

```sh
java --enable-native-access=ALL-UNNAMED -jar "$PWD/.local/model-tools/alloy.jar" \
  exec -q -s sat4j -c '*' -t json -o "$PWD/.local/model-tools/alloy-crossover-results" \
  "$PWD/models/alloy/Crossover.als"
```

Use a fresh output directory on each run. Inspect the per-command JSON
solutions and the command receipt, not just the process exit status: an Alloy
`check` searches for a counterexample, whereas a `run` searches for an
instance. Expected results:

| Command | Expected | Intended instance or counterexample |
| --- | --- | --- |
| `AuthorizedAdmission` | SAT | owner and current generation authorize an attempt |
| `AdmittedHasAuthority` | UNSAT | no newly admitted attempt lacks either guard |
| `WrongOwnerAdmission` | SAT | dropping only owner guard admits a different actor |
| `StaleGenerationAdmission` | SAT | dropping only generation guard admits a stale token |
| `AdmittedTargetsOwnRecipient` | UNSAT | an admission adds no attempt targeting the wrong recipient |
| `MixedRecipientAdmissions` | SAT | two operations add attempts for distinct recipients |
| `WrongRecipientAdmission` | SAT | dropping only the recipient guard admits a misaddressed attempt |
| `PhysicalFirst` | SAT | first applier differs from selected winner and dedup acknowledgement |
| `RecordedFirstIsPhysical` | UNSAT | recording from an existing physical effect preserves backing |
| `AcknowledgementIsNotFirst` | SAT | selecting the deduplicated retry as first lacks physical backing |
| `NestedGrant` | SAT | a child and sibling have distinct parent-linked identities and reservations |
| `GrantPreservesCapacity` | UNSAT | a guarded grant preserves the per-parent bound |
| `RefundPreservesOtherGenerations` | UNSAT | an old refund does not remove a different current generation |
| `DelayedRefundAfterRegrant` | SAT | old grant, refund, fresh re-grant, then delayed old refund leaves fresh credit |
| `UnguardedOldRefund` | SAT | removing by child instead of child and generation destroys fresh credit |
| `GrantWithoutCapacity` | SAT | adding a third child without the capacity guard exceeds two |

All commands use exactly two generations, two attempts, one effect and two
singleton snapshots. Routing commands use two recipients; the others use one.
Admission and attribution use two owners and two operations. Reservation
commands use three owners and three operations, except `GrantWithoutCapacity`,
which uses four operations. These are bounded results, not arbitrary-size
theorems.

## Interpretation and correspondence

An operation fixes owner, optional parent, and recipient. Attempts carry their
operation, acting delegator, generation token and actual target. Admission
atomically adds an attempt only if actor, token and recipient match the
operation's owner, current generation and recipient. A physical effect records
its applying attempt; acknowledgement and winner are deliberately independent.
`recordPhysical` fills an empty first-applier slot from an existing correctly
addressed effect, not the winner or acknowledgement. This simplified model regards the sole
modeled effect as the relevant first effect; it does not establish event order
or recipient idempotence for a multi-effect history. Its assertion is about
physical backing, not a general chronological-first theorem.

A grant atomically adds one child/generation pair if the child is unreserved
and its parent's direct-child occupancy is below two. Refund atomically removes
only the supplied child/generation pair. The delayed-refund witness reconstructs
an earlier old reservation, its removal, a fresh re-grant, and then applies the
old refund to the explicit before/after snapshots; it is a finite relational
scenario, not a temporal reachability or fairness check. Generation atoms are
distinct, not a model of wrapping counters or unbounded token uniqueness.
Nested ownership separation is an explicit witness assumption, not a global
constraint; capacity is per immediate parent and does not model arbitrary
resource amounts or scheduler supply.

The corresponding frozen Lean interfaces exposed by `oracle/lean/RemoteModels.lean`
are `RemoteDelegation.enumeration` (`remote-delegation`, with independent
`fenced` and `idempotent` settings) for recipient capabilities and
`SplitWinnerRefinement.enumeration` (`split-winner`) for separate commit,
deduplicated retry, recorded winner, grant, and refund. The lost-receipt/retry
scenario is analogous to `split_commit_winner_divergence`: the Lean recorded
winner can differ from the physical first applier; this model adds an explicitly
physical witness rather than identifying the two. The generation-bound re-grant
case is a **runtime-only addition**: the Lean `refund_idempotent` result does
not cover an intervening grant. `split_commit_refund_traps_credit` concerns
stranded credit; conservation is not a reclamation guarantee, and the Alloy
capacity check does not prove eventual reclamation. A generation-tagged
admission/refund is an additional runtime requirement, not a claim that the Lean
source has this state. These are scenario correspondences, not equivalences or
implementation-refinement proofs. Public belief, physical observation/outcome
pairs, crashes, independent durable acceptance, quiescence, addressed supply,
and fairness are outside this static identity model and must not be inferred
from its results.
