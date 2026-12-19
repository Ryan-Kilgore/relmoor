# Server architecture

RELMOOR runs directly inside PostgreSQL 19. When you load the `harness`
extension, PostgreSQL starts background workers that serve the QUIC listener,
talk to your model provider over HTTPS, and commit every turn and tool call to
the database. Clients and tool runners connect over the
[wire protocol](../proto/HARNESS-LANES.md).

## Follow a turn

Here is what happens from the moment a client connects to when a tool-backed
turn finishes:

1. **Authenticate and pair.** A client signs a pairing proof with its Ed25519
   key. PostgreSQL checks the stored binding before granting a `CLIENT` or
   `RUNNER` role.
2. **Admit the prompt.** The client opens a session and submits a prompt.
   PostgreSQL commits the admission first, and the worker builds the inference
   request from stored session history.
3. **Stream the model response.** As the model provider streams tokens over
   HTTPS, the worker sends live previews to attached clients. Committed events
   are numbered in sequence so a client can disconnect and replay from its saved
   cursor.
4. **Dispatch tools.** If the model requests a tool, PostgreSQL records the
   operation and its grant before offering work to a runner. The runner checks
   its local approval policy, runs the tool, and returns signed evidence for
   that attempt.
5. **Settle and continue.** PostgreSQL commits the tool evidence before
   scheduling the next model request. If a runner disconnects mid-tool, recovery
   replays committed outcomes and reconciles open work. Silence alone never
   proves a tool did not run, so the server refuses to guess.

## Find the implementation

| Path | Responsibility |
| --- | --- |
| [Worker runtime](../extension/src/runtime/) | Event loop, admission, provider turns, and session delivery |
| [PostgreSQL bindings](../extension/src/pg/) | Transaction boundaries, typed SPI, and worker lifecycle |
| [Extension SQL](../extension/sql/) | Identities, credentials, execution records, and installation |
| [Provider integration](../extension/src/provider/) | HTTPS, responses, and inference context |
| [QUIC transport](../transport/) | TLS, wire messages, and stream scheduling |
| [SDKs](../sdk/) | Client and runner interfaces |

## Workers and storage

By default, RELMOOR splits network I/O from database transactions: one I/O
worker communicates over bounded queues with one database worker. That keeps
QUIC pings and active streams responsive even when SQL work is busy.

- **Scale database workers:** Set `harness.db_workers` between `1` and `8`.
  Each database worker owns its own transactions, and row locks keep
  conflicting workspace writes serialized.
- **Run a single combined worker:** Set `harness.split_workers = off` to run
  network I/O and transactions in one process.
- **Parallel tool settlement:** Independent tools can finish in any order, and
  the server still feeds their results back to the model in the original call
  order.

See [worker registration](../extension/src/pg/pg.c) for the process layout and
the [recovery guide](../docs/durability.md) for the WAL flush boundary and
disconnect semantics.

## Scope of the guarantees

RELMOOR pairs a small formal model in Lean with live PostgreSQL integration
tests. They check different things, and neither replaces the other.

Take out-of-order tool completion as an example. Suppose the model calls tool A
and tool B in that order, and B finishes first. Because A is still open, the
turn must wait. Once A finishes, the next model request must receive both
results in call order: A, then B.

- **What the Lean model checks:** [`partial_settle_cannot_resume`](tests/server-formal/AgentTurn.lean#L163)
  proves the turn state machine cannot resume while another tool call is still
  open. It checks the model logic, not the C/SQL server or storage ordering.
- **What the live server test checks:** [`run_parallel`](tests/m4_live_test.cpp#L448)
  waits for both dispatches and returns signed results in reverse order (B, then
  A). At each checkpoint, [`snapshot`](tests/agent_turn_live.py#L35) reads the
  turn phase, obligations, joined evidence, and tool context in one PostgreSQL
  snapshot, and [`observe`](tests/agent_turn_live.py#L55) verifies that the
  turn pauses after B and resumes with results in A, B order.

See [verification profiles](VERIFICATION.md#verification-profiles) for what
`just check` covers compared to full server integration. The
[application contract](CONTRACT.md) and [adopted amendments](../docs/decisions.md)
define the full set of guarantees.
