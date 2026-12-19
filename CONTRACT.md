# Core3 harness contract

The deliverable is a SQL-first execution substrate in a C++ PostgreSQL server extension, installed with `CREATE EXTENSION harness`. PostgreSQL is the sole authority for execution, coordination, scheduling and durable obligations. SQL/data define agent behaviors; the native kernel supplies only shared primitives that need native code. It is not a standalone harness daemon or a C++ workflow engine with a database attached.

## Frozen model and limits

The [Core3 v1.0 ledger](reference/core3-v1/formalization/core3/LEDGER.md) describes what the source checks. The [synthesis report](reference/core3-v1/core3-harness-report.md) explains examples and design implications, not additional theorems. [Assumptions](docs/assumptions.md) states premises; the obligations below say what the implementation must achieve.

| Source | Checked idea and what it does not establish |
| --- | --- |
| [SourceOracle](reference/core3-v1/formalization/core3/SourceOracle.lean), [Terminal](reference/core3-v1/formalization/core3/Terminal.lean) | Source/table correspondence preserves paired observations and successors. It does not cover runtime outcomes by itself. Permission and physical steps are separate; readiness requires a permitted command with a continuation. |
| [ProjectedController](reference/core3-v1/formalization/core3/ProjectedController.lean), [PublicEvidence](reference/core3-v1/formalization/core3/PublicEvidence.lean) | `JustifiesStop` tests truth over histories compatible with a controller's public evidence; a local timeout need not distinguish opposite outcomes. This is neither a complete security proof nor a guarantee of decisive evidence. |
| [Obligation](reference/core3-v1/formalization/core3/Obligation.lean), [Mailbox](reference/core3-v1/formalization/core3/Mailbox.lean), [MailboxDurable](reference/core3-v1/formalization/core3/MailboxDurable.lean) | Truthful stopping, discharge, and supplied progress are separate. A `Dur` coordinate does not prove PostgreSQL isolation, persistence or crash recovery. |
| [RemoteDelegation](reference/core3-v1/formalization/core3/RemoteDelegation.lean), [`DurableInFlight` in PublicEvidence](reference/core3-v1/formalization/core3/PublicEvidence.lean) | Recipient fencing, key idempotency and public quiescence are distinct. Local revocation and a receipt alone do not establish a recipient-side fence or drain. |
| [SplitWinnerRefinement](reference/core3-v1/formalization/core3/SplitWinnerRefinement.lean) | A deduplicated retry can differ from the first applier; conserved credit can be stranded. The refund idempotency result does not cover an intervening re-grant. |
| [Retention](reference/core3-v1/formalization/core3/Retention.lean), [FenceTags](reference/core3-v1/formalization/core3/FenceTags.lean) | An evicted key can be ambiguous; bounded tag routing requires the source's age and capacity premises. |
| [SharedCompose](reference/core3-v1/formalization/core3/SharedCompose.lean), [CompositionalCert](reference/core3-v1/formalization/core3/CompositionalCert.lean) | Local safety composes under matching rely/guarantee conditions; per-child progress needs non-circular, addressed supply. Aggregate throughput is not sufficient. |

## Runtime obligations

### State, commands and authority

Preserve every modeled `(observation, successor)` pair in the supported envelope. A concrete outcome of a permitted command must have a corresponding source transition. Update the belief set from observations and retained controller memory, not from a secretly chosen true state. Check permissions at the relevant transition/effect boundary; do not model security by excluding feasible unauthorized effects. Controllers and schedulers consume only their prescribed projections. Use `unknown` when neither definite result is justified; timeout, negative readback and local acknowledgment do not imply certainty without the recipient contract.

PostgreSQL owns admissions, capabilities, execution identities, definition revisions, controller state, observations, dependencies, scheduling/claims, evidence, reservations, obligations and history. A logical transition commits its relevant state, queue, resource, evidence and obligation updates together, or none; another session cannot see partial success. Multiple workers can compete without exclusive ownership of the database. Claims establish generation-bound authority; database-side guards reject wrong principals and stale generations even when a worker bypasses client checks. In-memory caches and transient computation are disposable, not a second authority.

### Durability, external effects and composition

Durable acceptance implies that accepted work and its obligations survive restart independently of terminal history. Reconstruct from durable state; distinguish unadmitted, accepted, queued, claimed, dispatched with an unknown outcome, confirmed, canceled/revoked and reconciling work. A terminal report can coexist with an outstanding obligation. Each obligation has durable identity and a defined discharge, cancellation or explicitly unresolved path. No unconditional completion claim.

Represent tool/effect work durably and distinguish logical operation, delivery attempt, recipient effect, evidence/receipt and authorization generation. Retrying an effect does not create another logical operation. Commit intent and dispatch authority before starting external work. Do not hold a database transaction open while waiting for an external tool or recipient; settle later transactionally under current authority and actual evidence. Do not infer success or failure from a missing volatile receipt. Model fencing, idempotency, authoritative readback, quiescence and cancellation as independent recipient guarantees; a weak recipient can leave a permanent `unknown`. Define identity scope, reuse and retention; a cache miss is not proof of freshness. A local fence prevents stale settlement, not an already possible effect at an unfenced recipient.

Supply common parent/child/peer primitives for delegation, explicit authority transfer and revocation, continuations, addressed results, join, bounded reservations and reclaim. Respect private projections and shared-state rely/guarantee premises. Count only addressed service as per-child progress where required. Distinguish the first physical effect, first usable result, recorded completion and selected winner; claim first-applier attribution only with durable authoritative evidence. Reclaim stranded credit explicitly; a refund is idempotent within its reservation generation, and an old refund cannot release a newer grant. Cancellation, revocation, quiescence and discharge are distinct.

### Definitions, history and replay

Use one general reference mechanism for immutable definition revisions. New publication must not reinterpret existing executions. Keep logically append-only, queryable history: initial state or checkpoint, active revisions, commands and addressed observations, material scheduling and nondeterministic outcomes, authority and resource changes, and external evidence. Make the permission, actor, revision, observation, obligation, reservation and effect behind a transition structurally auditable. Replay recorded behavior without dispatching historical effects again; live re-execution is a different operation.

### Scope and integrity

Demonstrate coding/ReAct-style, durable/resumable and recursive/delegating behavior as SQL compositions over the same native module, not specialized C++ branches. The internal SQL interface, test-only JSONL driver and controlled recipient are in scope. No public wire API, UI/chat, real LLM/provider/MCP integration, embedded scripting/Scheme/REPL, full filesystem/FUSE, prompt/context product, plugin marketplace, ORM, production sandbox or multi-tenant infrastructure, Kubernetes, or distributed deployment tooling. Do not infer exactly-once remote execution, general unbounded synthesis/recursion, authentication, confidentiality or hostile-code isolation from Core3.

On discrepancy, preserve a concrete counterexample, the missing guarantee or capability, and the decision. Never weaken the contract or change frozen checks to fit an implementation; follow [the amendment process](docs/decisions.md).
