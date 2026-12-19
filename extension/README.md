# Base extension verification

Use these commands to reproduce the historical `1.0` acceptance suite. The
[current server guide](../application/README.md) covers the RELMOOR application.

```sh
just setup-postgres
just build
python3 -I -B tests/run.py integration
```

`cmake --install build` installs `harness.so`, `harness.control`, and `harness--1.0.sql` into the matching PostgreSQL 19 tree. `DESTDIR` stages those same paths. Install with `CREATE EXTENSION harness` as a superuser; the installation schema is `harness`. The [internal SQL interface and fixture](../tests/protocol/SQL.md) are not a public service. There is no daemon, network sender, standalone execution state or database client in the module.

- **Execution.** Definitions compile to immutable revision/edge rows. Each admission pins a revision. `step` uses one projected snapshot to resolve a named edge; ambiguous or unavailable commands change nothing. The same `move`, `effect`, `fork`, `join` and `finish` rows are used for all compositions. `join` examines addressed direct children, not global service. Parent credits and released reservation generations remain inspectable; reclaim is explicit.
- **Authority.** Private tables and helpers are not granted to clients. `access` registers a database login and one capability. API checks identify the original login, not a worker field or `current_user` inside a definer. Worker claim/dispatch/evidence settlement uses operation-row locks, generation-bound authority and one attempt per generation. `revoke` retires current local authority and makes work claimable; it does not fence the recipient. In addition to the frozen protocol's revoke/claim cut, controller `harness.transfer(jsonb)` accepts `{operation,worker}` to assign an open, currently owned claim to a different registered worker in one atomic transition. It increments generation, returns `{operation,generation,worker}` and appends an event with target login OID.
- **Reservations.** An addressed child needs held parent credit for a new graph step, claim or dispatch. Claims record its reservation generation; re-grant does not revive an old claim. Refund is generation-bound and retires future use of that grant, but does not fence in-flight recipient work or prevent settlement of its actual evidence. Credits are independent per direct delegation edge, not an implicit recursive cancellation or global subtree budget.
- **External effects.** `dispatch` records intent and returns a descriptor. Execute it only after successful commit; offer/deliver and wait outside the transaction. The recipient role is the trusted ingress for evidence; it may record evidence for a retired attempt but cannot settle. A later current claim must present evidence for its own attempt. Positive authoritative evidence can publish commitment while the obligation is still open. Definitive joined evidence requires the configured independent fence and quiescence guarantees plus observed fence and drainage. Missing, rejected or negative readback evidence is not nonapplication. Recipient cancellation is independent of both local revoke and quiescent join. No exactly-once guarantee is inferred.
- **Locks and history.** Worker transitions lock the operation, then the owning run for the append chain. Graph transitions and reservations serialize on their own run; new operations do not lock existing work. Mailbox mutations use a per-mailbox row and indexed FIFO/membership lookups. Append-only history links actor, command, revision, edges, operation/attempt, reservation and evidence. A database uniqueness constraint rejects a fixed-snapshot append that would fork the chain. Caller-created multi-operation transactions can contend or deadlock under PostgreSQL's ordinary rules; handle rollback rather than assuming exclusive database ownership.
- **Auditing.** Guarded steps and joins lock only their addressed direct child rows for the public snapshot, then record the immutable child event coordinates that justified the decision. Unconditional non-join steps do not build a guard context. Audit `inspect` also accepts `{mailbox}` to return the current store and each committed `mail` command and observation, including refusals, deferrals, and other outcomes that leave the queue unchanged.
- **Identity and replay.** Definitions, run/operation identities, attempt/receipt rows, reservations and history are retained. Keys are unique per recipient for their lifetime; auto keys use a reserved namespace. Identity sequences and bigint arithmetic fail at exhaustion rather than wrapping. `inspect` is an auditor-only structural view. `replay` reads the recorded observation sequence and most recent recorded value; it neither evaluates live edges nor returns dispatch work. No issue of new revisions can reinterpret those events.

The native code is confined to validation at publication and an original-login/generation guard. It uses PostgreSQL's binary JSONB representation and C ABI, C++ POD across error exits, and no exception unwinding through PostgreSQL.

## Evidence and hardening

[Lean foundations](review/lean-foundations.md) and [runtime contract mapping](review/lean-runtime.md) account for the full frozen source inventory. The full kernel audit, bounded state comparisons, and direct PostgreSQL checks are distinct evidence. The product executes declarative graphs, not Lean research solvers.

```sh
python3 -I -B extension/tools/check_hardening.py
python3 -I -B extension/tools/contract_cuts.py
python3 -I -B extension/tools/consumer_coverage.py
python3 -I -B extension/tools/profile.py
extension/tools/sanitize.sh asan && extension/tools/check_sanitized.sh asan
extension/tools/sanitize.sh tsan && extension/tools/check_sanitized.sh tsan
just app-sanitize msan
```

The ASan+UBSan and TSan kits use independent PostgreSQL 19 source builds and matching instrumented modules under `.local/sanitize/`. ASan+UBSan uses GCC's full `address,undefined` modes with leak checking disabled for upstream CLI exit allocations. TSan uses Clang 22. The Python driver uses stock client libpq. See the [Phase 6 receipt](../evidence/reports/phase-6.md) for flags, prior upstream diagnostics, and limits.

The application server and release profiles also run the Clang 22 MSan allocator test. It builds the production buddy resource with a standalone backing slab and checks that a read from an unwritten block is diagnosed, including after debug scribbling is enabled. Full server MSan coverage requires an instrumented PostgreSQL and native dependency stack.
