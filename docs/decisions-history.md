# Application adoption records

These records use the names, paths, statuses, and commit IDs from the
development archive. Historical source commits and superseded protocol
drafts are outside the publication checkout. Start with the
[current decisions](decisions.md) for the rules that apply to 0.0.1.

## Adopted baseline: Core3 Application v1

The owner explicitly approved [Core3 Application v1](../application/CONTRACT.md) as the governing contract for all future development and maintenance. The commit introducing that file is the baseline adoption. Phase 6 is complete and remains closed; this is a product scope change, not a defect in the Phase 6 evidence or a new numbered phase.

The substrate gates establish the SQL-first execution substrate, not a working coding-agent application. The new contract authorizes a Pi TUI, typed QUIC/Protobuf transport, an autonomous controller and direct Codex inference inside the extension, and client-local execution. PostgreSQL remains the sole execution authority and all runtime SQL stays inside the server. The new contract defines ongoing write paths and independent application acceptance.

The initial contract, frozen artifacts and pins, phase plan and tracker, and previous receipts are retained unchanged. No frozen pins are superseded. The adoption changes no runtime behavior; application implementation must replay affected substrate gates and record those results separately from the original receipts.

## Adopted amendment: Core3 Application recipient-aware wire v2

**Status: the owner explicitly adopted the Core3 Application recipient-aware wire v2 amendment (M3).** The approving checkout's base commit is `6104129517263d81e528f4d1de55157404cf6d15`; the approval also covers the uncommitted v2 proposal in that working tree, not just the committed draft. The governing delta is Core3/2 SPEC (`proto/core3/v2/SPEC.md`), with its schema (`proto/core3/v2/harness.proto`) and independent vectors (`proto/core3/v2/vectors.json`). Application v1 remains authoritative where this amendment does not supersede it and for the v1 qualification of M3.1. No v1 pin or historical receipt is superseded.

M3.0 freezes the following v2 artifact bytes. Existing freeze manifests are unchanged. `python3 application/tests/check_wire_v2_draft.py` generated C++ bindings and passed the independent protobuf, framing, Ed25519, argument-profile and display vectors; it exercised no server or SDK.

| Artifact | SHA-256 |
| --- | --- |
| `proto/core3/v2/SPEC.md` | `632c0852863ffd2989fe9239c7ade57420bda2dce7c48b3d5f74ffe8a0bfa6cc` |
| `proto/core3/v2/harness.proto` | `94ec79279e86f1c2aa4e7234072443a3939248fd66867cfbbbfae8043c9ebf64` |
| `proto/core3/v2/vectors.json` | `46256955a395aadd8e69b6a90e389e6726a3e5a95a65eace43fe77ca0a8a36fb` |

**Why amend:** `core3/1` uses one authenticated association for the configured client/workspace and binds tool delivery to that association. On the qualified `0.0.8` fixture, a first peer opened a session and answered Ping; a second peer with the same binding retired the first, resumed the same durable session, and answered Ping. That is correct v1 behavior, not a substrate defect. It cannot express independently authorized observing and executing peers. A resumable partial model transcript is also a v1 guarantee: switching partial text to expendable previews would change replay rather than merely optimize it.

**Proposed change:** authorize an incompatible ALPN `core3/2` with generated typed bindings, separate CLIENT/RUNNER registration and attempt addressing (with GUC-configurable association/attachment limits and `Welcome` capability/limit negotiation), `credential_id`-keyed PG credentials (supporting standalone OAuth and OpenAI-compatible `(base_url, api_key)` profiles for direct BYOK or optional Potion LAN proxying), attachment-scoped event replay and detach (`CURSOR_EXPIRED` with `min_retained_sequence` + archive hint), `ListSessions`, `WatchSessions` (`0x04` summary stream), `ServerStatus`, headless `Prompt` with session `labels` and optional `trace_id`, `routing_class` (`external_runner` | `in_db` seam), and isolated tool exchanges (`0x02` with batched/larger chunks). V2 `Preview` is ephemeral (carrying `assistant_text_delta` or `tool_call_delta` for 60 FPS clients); accepted final assistant display text is synchronous, durable and frameable before commit (`display_text text`, `STORAGE EXTERNAL` hot tier ready for bi-weekly ZSTD Parquet offload). `CursorAck` is amended to windowed/coalesced consumer bookkeeping with `synchronous_commit = off` (authoritative ledger transitions remain strictly `synchronous_commit = on`). Replace Glaze with pinned `yyjson` (with bounded pools, `YYJSON_READ_NUMBER_AS_RAW`, and strict duplicate-key validation), and ship a UI-agnostic in-repo Backend SDK (external client repos consume the SDK). Keep PostgreSQL as sole execution authority, preserve the serial turn model, emit truthful durable usage facts without duplicating external policy engines, and require independently verified same-attempt evidence before settling. Keep existing v1 data, schema, signatures, frozen pins, and receipts. Drain unresolved historical v1 grants under their original protocol or retain them visibly parked; do not rewrite or redispatch them.

**Approval does not authorize** deletion of the v1 schema or historical evidence, a client port, runtime SQL over a socket, a new execution service, in-DB transactional recipient implementations, remote pools, `1..N` DB workers, parallel obligations, or managed swarms. It does authorize retiring the Pi TypeScript client and obsolete client glue in M3.3, after qualification and after checking that no frozen verification path depends on them. Qualify a v1-preserving transport and JSON extraction first, then v2 with the C++20 Backend SDK and the specified cutover gates (`proto/core3/v2/SPEC.md#cutover-and-acceptance`). Treat replaced v1 stock interop as out of scope only for the new v2 baseline, never as a v2 pass or an invalidation of historic v1 evidence. Approval is not runtime or live-client acceptance.

The owner subsequently directed removal of Pi and its legacy glue while M3.3 qualification was still open. This changes retirement timing only: all `core3/2` acceptance criteria and historical evidence remain unchanged. Native v1 wire comparators remain available in fixture builds; the product build no longer builds the v1 pipe bridge.

## Adopted amendment: M4.0 Concurrency (`1..N` DB Workers) & M4.1 Parallel Batched Tool Obligations

**Status: adopted by explicit owner direction.** The owner explicitly authorized implementing M4.0 (`1..N` concurrent DB workers with canonical workspace-domain locking) and M4.1 (updated formal model + parallel non-conflicting multi-tool obligations per agent turn with batched dispatch/settlement and long-running tool keepalive/liveness), without preserving legacy single-tool-only dispatch compatibility. No frozen substrate or `core3-oracle/v1.1` pin is modified.

- **M4.0 (`1..N` DB workers + workspace-domain locking):** `core3.db_workers` (1..8, default 1) registers `N` concurrent `core3 database` background workers under `core3.split_workers = on`, each with its own bounded SPSC shared-memory channel to the I/O worker. Schema upgrades fence exclusively on the upgrade advisory lock (`4859972357858807`); concurrent DB workers acquire `pg_advisory_xact_lock_shared(4859972357858807)` and serialize workspace residual check-then-insert via a canonical `(owner, workspace)` advisory transaction lock (`_app_v2_workspace_lock`), unlocking PostgreSQL WAL group commit and multi-core scaling across sessions/workspaces.
- **M4.1 (Parallel batched tools + formal model):** [AgentTurn.lean](../application/tests/server-formal/AgentTurn.lean) replaces single-obligation `pending : Bool` with `openCalls : List Nat` and proves that settling tool B cannot resume, fail, or finish canceling a turn while tool A remains open, and that operator cancellation retains all open obligations until each joins. Non-conflicting tools in an epoch are offered in a single batched transaction (respecting write residual barriers), settled independently in any completion order, and appended to `app_context_item` in strict call `ordinal` order only once the epoch's tools are all settled.
- **Long-running tools:** Both client and server QUIC endpoints enable keepalive (`max_idle_timeout / 3`, configurable via `core3.quic_idle_timeout_ms`) so silent tools running for seconds or minutes do not hit idle expiry, do not hold DB transactions or block sibling tools/sessions, and reconcile cleanly across disconnect/reconnect or mid-flight operator cancellation.

## Adopted amendment: one wire generation

**Status: adopted by explicit owner direction.** This is an alpha. The product has one wire generation. Backwards compatibility with `core3/1`, a second ALPN, filename suffixes, and a second protobuf package are superseded. The M3 sentence that forbids deleting the v1 schema from the product is superseded here.

Application verification depends on the pinned **Core3 v1.1 research import**. The [inventory](../toolchain/application/core3-oracle-v1.1.sha256) covers the [research archive](../toolchain/application/core3-v1.1.tar.gz) and [application oracle](../application/tests/oracle-v11/). Those pins are unchanged. `reference/core3-v1/` stays byte-frozen because the substrate pin gate checks it. It is not a product protocol and it is not a reason to keep the `core3` name in the server. See the [source inventory](source-index.md) for provenance.

The live schema becomes [`proto/harness.proto`](../proto/harness.proto), package `relmoor.wire`, ALPN `harness`. The M3 hashes of `proto/core3/v2/SPEC.md`, `proto/core3/v2/harness.proto`, and `proto/core3/v2/vectors.json` are historical. Root [`CONTRACT.md`](../CONTRACT.md) is not edited. [`application/CONTRACT.md`](../application/CONTRACT.md) remains the application contract where this amendment does not supersede it. PostgreSQL remains the sole execution authority. Pairing and join statements stay outside protobuf.

## Adopted amendment: HARNESS-LANES

**Status: the owner approved the HARNESS-LANES amendment for implementation; runtime qualification is separate.** This supersedes the [application transport clause](../application/CONTRACT.md#transport) where the [canonical lane and codec specification](../proto/HARNESS-LANES.md) differs. It retains one product ALPN `harness`, one protobuf package `relmoor.wire`, and one server/SDK generation; obsolete negotiation fails closed.

The clean checkout at execution start was `373a02914e4b87ff0919e95af7cf438432f7b9e7`. Its `proto/harness.proto` SHA-256 was `eb9aaba85d5d5af4a93e71a70b8cf2bb673a095d7b994bd51ba59212dace94ea`; `proto/vectors.json` was `46256955a395aadd8e69b6a90e389e6726a3e5a95a65eace43fe77ca0a8a36fb`. Those bytes and their receipts remain available in history; a historical diagnostic profile is not the runtime comparator.

The baseline multiplexed mutation and management requests on Control and shared the reliable Session stream between preview and replay. It also replaced an authenticated peer by binding alone. The amendment separates reliable lanes, makes Preview explicitly expendable, binds CLIENT-only eviction to a signed instance, and permits duplex Tool delivery with raw chunk bodies. It does not authorize early data, arbitrary SQL, artifact transfer, or remote tool approval/stdin.

No frozen path, oracle pin, historical receipt, substrate semantics, schema migration, key, or receipt namespace changes. PostgreSQL remains the sole execution authority; parallel-attempt semantics and pairing exporter/join/chunk-ledger fences are unchanged. Qualification uses the cuts in the lane specification, not the removed v2 draft.

| Adopted live artifact | SHA-256 |
| --- | --- |
| `proto/HARNESS-LANES.md` | `37f62fc0fb353b33f1480826778c9cc2c424d1c297c785668f9e916725b9f355` |
| `proto/harness.proto` | `015ddea0ebc82fe01ecdf2c4e405747ece25ddcb66779489ec3dcb924044ac6b` |
| `proto/vectors.json` | `9bad768cdf7d8d58ca7401bb356b1b712cd6f89c515c74a097776cbb3bf5bd65` |

## Adopted amendment: Go SDK transport

The owner approved stock quic-go for the Go SDK. The [Go transport clause](../proto/HARNESS-LANES.md#go-sdk-transport) defines its DATAGRAM advertisement, packet scheduling, and stream retirement. Both SDKs use the adopted `harness` protocol with the same record grammar, roles, authority, evidence, and settlement rules. The HARNESS-LANES hashes above identify the earlier adoption.

The amended lane specification has SHA-256
`5a3f1724b5aa24a73057f16aa034e9978a9d833ecca327731c1b0cd69e2907ca`.
