# Core3 Application v1 contract

> **Reading guide for 0.0.1** (informative). The adopted clauses below use
> their original names. Apply the [recorded amendments](../docs/decisions.md)
> to transport, recipient identity, credentials, and concurrent obligations.
> The live schema is [proto/harness.proto](../proto/harness.proto) with
> [lane rules](../proto/HARNESS-LANES.md). The implementation includes
> [transport](../transport/) and [both SDKs](../sdk/). Interactive frontends
> ship separately. Server qualification and interactive acceptance have
> [separate procedures](VERIFICATION.md).

Core3 Application v1 supersedes the [initial Core3 contract](../CONTRACT.md) as the governing contract for ongoing development and maintenance. It is not a numbered phase. Phase 6 stays complete. The frozen reference, oracle, acceptance suite, manifests, initial contract, phase plan, tracker, and prior receipts remain unchanged. Those receipts establish substrate completion, not application acceptance.

This contract incorporates the initial contract's frozen-model limits and runtime obligations for state, commands, authority, durability, external effects, composition, definitions, history, and replay. The frozen reference remains authoritative for modeled semantics. Where the initial contract's product-scope exclusions conflict with the application scope below, this contract governs. An existing passing test is not permission to change either contract's guarantees.

## Ownership and SQL boundary

Deliver one SQL-first C++ extension, installed with `CREATE EXTENSION harness` on the pinned PostgreSQL 19 server, and an interactive client. PostgreSQL owns admission, scheduling, controller state, conversation and model context, tool authority, execution history, durable obligations, and the provider connection. Reuse the substrate's common primitives and SQL/data-defined behavior; the native application controller runs inside PostgreSQL-managed workers, not in a second workflow engine.

The client implementation, UI toolkit, and application C++ libraries are replaceable. Pin each build's actual dependencies and verify the same contracts at the SQL, transport, runner, and provider boundaries. This application scope amendment supersedes the original Pi client requirement; it does not change the frozen substrate pins, the application interfaces, or the status of any previous receipt.

All runtime SQL executes inside the PostgreSQL process through SPI or another native internal execution interface. Neither the extension nor the client may use libpq, a socket, or a separate service to execute runtime SQL. The client needs no PostgreSQL credentials. The protocol carries only typed application operations, never arbitrary SQL execution or internal database manipulation. SQL source in task content is allowed. Administrative installation and migrations are separate from runtime.

The client presents the conversation, streaming output, session management and tool approvals. Its local runner performs real workspace-bounded reads, searches, writes, patches, shell commands, builds and tests; it streams observations and honors cancellation. It enforces local workspace and process limits and user approvals at the effect boundary. It is not an authoritative controller. Do not infer hostile-code isolation from Core3. The test-only JSONL driver and controlled recipient remain verification interfaces, not product transport.

## Controller, transactions and recovery

A user task submitted over the application protocol starts or resumes a durable execution. The extension constructs model context, consumes real streamed inference, parses tool requests, authorizes and records each operation, dispatches to the addressed client, and transactionally settles observations before resuming inference. It continues autonomously until a terminal result is justified. No manual SQL advancement or single-call demonstration substitutes for the loop.

Commit intent and dispatch authority before external work. No transaction remains open while waiting for provider inference, a QUIC peer, or a client-local operation. Keep logical operation, delivery attempt, recipient effect, evidence, and generation distinct. Reject stale or misaddressed authority at the transition boundary. Durable recovery distinguishes accepted but undispatched work, dispatched but unacknowledged work, confirmed outcomes, ambiguous outcomes, revoked or canceled work, and reconciliation. Accepted work survives disconnect and restart. Replay resumes observation from recorded history without redispatching historical effects. Do not retry blindly after a lost acknowledgment, infer absence of an effect from cancellation, or claim definitive completion without evidence.

## Transport

Use genuine multiplexed QUIC over TLS 1.3, with documented stream ownership, bounded flow control, cancellation, and stream termination. Encode every application message using bindings generated from the same version-controlled Protobuf schema under `proto/core3/v1/`. Define typed control messages for version and capability negotiation, authentication, session creation and resumption, user messages, model and status events, tool invocations and receipts, output chunks and completion/errors, cancellation, OAuth initiation and results, durable cursor acknowledgment, and connection status where needed. Use typed variants for mutually exclusive messages; reserve opaque bytes for content, not control semantics. Include request correlation, authenticated client or runner identity, session/execution and operation identity, authority generation, event cursor, and classified outcome wherever applicable. Maintain backward-compatible schema evolution.

## Codex inference

The extension makes direct, real provider HTTPS requests using a supported, authorized ChatGPT OAuth integration for Codex. Consult official Codex documentation; third-party code alone is not evidence that an integration is authorized. Support interactive browser or device sign-in where available, secure delivery of the authorization result, server-side credential storage and refresh, model selection, streaming, tool-call parsing and continuation, usage accounting when available, rate limits, deadlines, cancellation, and provider error reporting. The client may initiate sign-in and relay its result but neither makes inference requests nor owns the provider authentication lifecycle. Never expose access or refresh tokens to local runners or model-visible tool context.

Do not substitute API keys, spawn the Codex CLI, use Pi's agent runtime, proxy inference through a separate service, or use simulated provider responses for live acceptance. If an authorized direct OAuth route cannot be established, provider acceptance is not met.

## Ongoing write scope

| Path | Authorized work |
| --- | --- |
| `application/` | Contract, interactive client, client-local runner, application tests and benchmark inputs, and operator instructions |
| `proto/core3/v1/` | Versioned schema for generating client and server bindings |
| `extension/src/`, `extension/include/`, `extension/sql/`, `extension/CMakeLists.txt`, `extension/harness.control` | PostgreSQL worker, provider adapter, substrate and application interfaces, migrations, and build integration |
| `scripts/application/`, `toolchain/application/`, `Justfile`, `.gitignore` | Pinned checkout-local provisioning, build and launch commands, and ignored generated state |
| `evidence/application-v1/` | Executed application verification and independent benchmark evidence |

These paths remain authorized for maintenance, not only the first application release. No neighboring checkout or personal installation path is required. Work outside these paths or changes to the governing contract require explicit authorization under the [amendment process](../docs/decisions.md#defect-amendment). The application does not authorize a separate harness daemon, arbitrary SQL or generic public database API, MCP integration, embedded scripting, FUSE, a general plugin or prompt platform, an ORM, production multi-tenant infrastructure, Kubernetes, or distributed deployment tooling.

## Acceptance and evidence

1. Run the freeze gate and verify the trusted Git pins. Replay affected substrate gates for runtime changes; preserve the original receipts and record the new results separately.
2. Launch the actual interactive client under test and authenticate interactively. Submit a coding task through the real QUIC/Protobuf connection. Record multiple autonomous live inference/tool cycles, verified changes in the local workspace, and a truthful terminal result. Prove that the client uses no SQL credentials and that inference originates inside PostgreSQL.
3. Exercise multiplexed sessions and streams, backpressure, cancellation, disconnect and cursor-based resume, lost acknowledgment, and PostgreSQL restart. Verify both continuation and unresolved outcomes without unsafe replay.
4. Run a coding benchmark through that same application with success criteria fixed before the run. An independent evaluator must check the resulting workspace and record its verdict. Keep commands, inputs, evaluator results, and credential-redacted traces under `evidence/application-v1/`. No mock run or historical substrate receipt counts as application acceptance.
