# Acceptance test-driver protocol v1

One JSON object per line on stdin and stdout. Requests have `protocol: "harness-test/v1"`, `id` (unique caller integer), and `op`. Responses echo `protocol` and `id`. Success has `ok: true, result`; failure has `ok: false, error` with `kind: "sql"` and `sqlstate` for a PostgreSQL error, or `kind: "protocol"` for malformed/unsupported requests. Infrastructure errors terminate the driver with nonzero exit and are not expected semantic rejections. The driver is only a test bridge. It does not implement or patch the extension's decisions.

| `op` | Additional request fields | Operation / result |
| --- | --- | --- |
| `connect` | `session`, `role` | Open a real DB session as this login; return `{pid}` of the backend. Names are local driver handles. |
| `disconnect` | `session` | Close that connection; server rolls back an open transaction. |
| `begin`, `commit`, `rollback` | `session` | Real per-session transaction command. Returns `{tag}`. Outside an explicit transaction, a statement commits before the response. |
| `status` | `session` | `{transaction: "idle" \| "active" \| "inTransaction" \| "failed" \| "unknown"}` from libpq. |
| `call` | `session`, `method`, `args` | Parameterized `SELECT harness.<method>($1::jsonb)`; result is the SQL JSON value. See [SQL contract](SQL.md). |
| `sql` | `session`, `statement` | Execute fixture SQL using that session's privileges, returning `{columns, rows, tag}`; rows are text values or null. Rules do not depend on client routing. |
| `queue` | `job`, `session`, `method`, `args` | Start a parameterized database call without blocking; one pending job per session; returns `{job}`. Allows the test to race separate backends. |
| `collect` | `job` | Return completion of that call, including any actual SQLSTATE. Separate sessions can continue while a job blocks. |

Each control command is explicit; there is no automatic external dispatch, implicit retry, or worker fencing in the driver. A SQL failure is never converted into a successful semantic answer. Drivers used for the matrix run test-owned socket-only clusters, not external DB hosts. `admin` and the five authorized client roles are fresh fixture-only logins; `outsider` has no `harness` access. Test clients cannot change another worker's session authority except the fixture administrator terminating a backend to simulate a crash.

## Controlled recipient

The simulator is a separate stdlib process with its own durable SQLite database in the test scratch directory. Its transaction is **not** a PostgreSQL transaction. It models a harmless externally visible counter increment and payload echo; there is no real tool execution. The test talks to it independently of the driver. SQLite is an external-recipient fixture only, not a mock of the extension or verification of Postgres durability.

The fixture protocol is the same request/response envelope (`harness-test/v1`); use these operations on the recipient process:

| `op` | Input | Result / simulated capability |
| --- | --- | --- |
| `offer` | `dispatch` (result of SQL dispatch), `capabilities` (per SQL definition) | Accept an addressed, durable pending attempt. No effect yet. Returns `{pending: true}`. |
| `deliver` | `attempt`, optional `loseReceipt: true` | Drain this pending attempt. Compare its generation with the explicitly installed fence when fencing is enabled; idempotency compares the recipient/key. Returns `{lost, evidence}`; a lost receipt is null but actual effect remains. |
| `fence` | `recipient`, `key`, `generation` | Explicit recipient fence install; monotonically excludes lower generations only when fencing enabled. Returns `{installed}`. |
| `readback` | `recipient`, `key` | Independent authoritative readback or disabled response. Does not drain the pending queue. Returns `{evidence}`. |
| `join` | `recipient`, `key`, `generation` | Definitive evidence only when quiescence is supported, the fence excludes the specified generation and prior generations, and no pending attempt for that key remains. Returns `{evidence}` or null evidence. |
| `cancel` | `attempt` | Removes a pending attempt only when supported. Returns `{canceled}`; no inference about prior effects. |
| `inspect` | none | Fixture audit-only `{calls,effects,pending}`; calls count external operations including offers/fence/deliver/readback/join/cancel, not inspections. Each physical effect row `{operation,attempt,recipient,key}`. |

Evidence shape is in [SQL.md](SQL.md). A simulator reply becomes PostgreSQL evidence only via a separate `record_evidence` call on the recipient login, using the operation and its attempt, then `settle` under a current worker claim in a later transaction. Use nominally separate roles, durable intents and separate process boundaries even when both backends run on one host. Direct SQL, process-level fault injection, and database/recipient inspections are test controls, not product APIs.
