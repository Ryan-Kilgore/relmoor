# Core3 Lean oracle, v1

```sh
just setup-core3
just freeze
bash oracle/lean/oracle.sh build
python3 -I -B oracle/lean/check.py
bash oracle/lean/oracle.sh run
```

The runner reads one UTF-8 JSON object per line on stdin and writes one compact JSON response per line on stdout. It uses the checkout-local pinned Lean interpreter. The build compiles the frozen import closure into `.local/`; it does not install a solver or execute external effects. Run the freeze gate and check trusted Git pins before using the oracle as verification evidence.

Every request includes `protocol: "core3-oracle/v1"`, `model` from the table below, `config` (an object), and `op`. A response includes `protocol` and either `ok: true, result: …` or `ok: false, error: …` (invalid request). A well-formed but impossible trace or unjustified report is a successful query with a negative verdict.

| `op` | Additional request fields | `result` |
|---|---|---|
| `info` | none | `model`, `config`, `initial`, bounded `commands`, model-specific `facts` |
| `permitted` | `state` | `commands` for which the frozen permission test holds, even if no continuation exists |
| `successors` | `state`, `command` | `permitted`, `ready`, `pairs: [{observation, successor, publicObservation}, …]`; physical pairs are not filtered by permission |
| `trace` | `steps: [{command, observation, successor}, …]` | `valid`, `physical`, `ready`, `endpoint` on a physical trace, otherwise `at`: first nonphysical step (zero-based) |
| `belief` | `steps: [{command, publicObservation}, …]` | `compatible`, `ready`, `belief`: unique compatible endpoints |
| `stop` | `steps` as in `belief`, `report` | Same as `belief`, plus `justified`: nonempty belief and every endpoint passes the terminal test |

`ready` requires both permission and a successor (over all checked steps for a trace and over every possible pre-state for a belief). `trace`, `belief`, and `stop` start at the model's initial state. The belief path enumerates the supplied **fixed command sequence**, filters on public observations and keeps all resulting states with that projection. It does not certify a controller, infer hidden commands, or validate that a scheduler selected the commands using only its inputs. `stop` rejects inconclusive or incompatible histories rather than treating the empty belief as a proof; readiness remains separate from terminal evidence. Belief and exact state output are test-side diagnostics that must not be routed to a live controller.

## Models

An `id` in a command is a zero-based index in its configured menu; Nat state coordinates are nonnegative. Command objects can always be obtained from `info`. Except where specified, `publicObservation` is the exact observation.

| `model` | Required config | Frozen interface | Report |
|---|---|---|---|
| `fence-tags` | `holders`, `horizon`, `delay`, `modulus` (`horizon + delay <= modulus`) | `FenceTags.table` (modular, one outstanding slot per holder, no raw token copies) | `{id, live}` |
| `retention` | `identities`, `capacity`, `allow` (list of IDs whose miss policy may process) | `Retention.Processing.table` | `{id, status: "retained" \| "unknown"}`; `unknown` is not freshness |
| `mailbox` | `capacity`, `reserve`, `commandIds`, `offers` | `Mailbox.termEnum` | store (as returned in a successor) |
| `mailbox-durable` | as `mailbox` | `MailboxDurable.enumeration` | `store` inside a successor; cache is not part of the diagnosis |
| `remote-delegation` | `keys`, `query`, `fenced`, `idempotent`, `publicAck` | `RemoteDelegation.enumeration`, `pubRecipient` over `RemotePublicEvidence.route` | `"committed"` or `"notCommitted"` |
| `durable-in-flight` | `keys`, `query`, `publicAck` | `PublicEvidence.lean`: `DurableInFlight.enumeration` and `pub` over `route` (fenced/idempotent in source) | as `remote-delegation` |
| `split-winner` | `keys`, `query` | `SplitWinnerRefinement.enumeration`; public field is an exact addressed **audit view**, not a scheduler input | as `remote-delegation` |
| `compositional-cert` | `{}` | shared composition of `NonUnitCompositional.enumeration`, with `certifyLocalSafe` and `certifyLocalObligation` facts | `"leftDone"`, `"rightDone"`, `"bothDone"`: adapter-defined endpoint bit predicates, not source diagnoses or liveness claims |

Mailbox offers are `{tag: "arrive", item: {tag: "work" | "cancel", id}}`, `{tag: "defer"}` or `{tag: "service"}`. The environment command enumerates every configured offer, including distinct observations with identical stores. An empty offer list is allowed. The durable variant adds a paired crash outcome clearing only the cache.

For remote models `keys > 0` bounds dispatch keys; `query` is the Nat key whose effect a join reports. A remote recipient observation is addressed (`role: "recipient"` with `reply`); a join carries `{tag: "joined", report}`. The public observation hides recipient detail as `"quiet"` unless the configured acknowledgment permits exposing a join. `durable-in-flight` keeps the recipient queue through local crash; `remote-delegation` models an entirely volatile wire. Split-winner tracks completion bits, reserved credit, shared wire, recipient keys and the recorded winner independently. The source refund law is not a generation-bound runtime refund guarantee.

For compositional-cert, `"left"` and `"right"` are addressed steps, `supplied: true` is progress only for its addressed child, and the scheduler projects each outcome to `"unit"`. The facts include positive local certificates and rejection of a certificate that counts deferral as supply. No research solver is exposed. These enumerations and certificate results are not evidence about SQL permissions, PostgreSQL durability, real recipient guarantees, unbounded liveness or implementation refinement.
