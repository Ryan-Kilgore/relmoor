# RELMOOR wire protocol, version 1

RELMOOR 0.0.1 uses protocol version 1. The final byte in the Control preface
records the framing version. The ALPN is `harness` (QUIC v1, TLS 1.3), and the sole live protobuf package is `relmoor.wire` ([schema](harness.proto), [independent vectors](vectors.json)). No tickets, early data, or legacy listener. PostgreSQL remains the execution authority; neither transport acceptance nor FIN is a durable acknowledgment.

## Stream grammar

| Lane | Opener and preface (hex) | Lifetime |
| --- | --- | --- |
| Control | Client bidi stream 0: `00 48 4c 01` | Association; Hello is the first request and occurs once |
| Session | Client bidi: `01` | Bound attachment; first request attaches or opens with attachment |
| Tool | Server bidi: `02` + mode + attempt coordinates | One addressed dispatch or reconciliation |
| RPC | Client bidi: `04` | One request then FIN; a Watch continues on the response half |

There is no responder preface and no product uni stream. `03` is unassigned. Client-opened bidi credit is 48 including Control; server-opened bidi credit is 16. Session and Watch share a cap of 39, further bounded by negotiated attachment/watch limits; the SDK reserves eight slots for transient RPC. Closing slots count until native retirement. Valid long-lived admissions that cannot reserve capacity receive retryable `UNAVAILABLE`.

On Tool the 66-byte preface contains a one-byte kind, a one-byte mode (dispatch or reconcile), 16-byte session ID, four BE64 execution/operation/attempt/generation coordinates, and 16-byte nonce. The complete coordinates are authoritative only after validation against the addressed grant. There is no start permission from the preface alone.

Reject wrong initiator, direction, or pre-auth non-Control traffic. Obsolete or malformed Control negotiation closes the association before authorization. After authorization a malformed non-Control lane terminates only that lane, except an observed misaddressed dispatch threatening durable authority fails closed at association scope.

## Reliable records

`[BE32 n][n body bytes]`, with `1 <= n <= 1048576`. Length includes opcode and correlation, excludes the four-byte prefix. Control bodies are at most 8192 bytes. Admit space at the header before copying body. Reject wrong lane, role, phase, opcode, correlation, or truncated/trailing record. Typed command/reply bodies are `[u8 opcode][16-byte nonzero request_id][encoded selected protobuf child]`; the SDK wrappers are not wire envelopes. Parse the child once with protobuf-lite, recursion limit 32, exact extent, and typed validation. Nested protobuf evolution is not evidence about authority. A Control failure may truncate detail to at most 1024 bytes at a UTF-8 boundary, never trim authority fields.

| Lane | Request opcodes | Matched reply opcodes |
| --- | --- | --- |
| Control | Hello 2, Interrupt 8, ServerStatus 17 | Welcome 2, Acknowledged 13, ServerStatus 16 |
| Session | attached Open 3, Attach 4, Detach 5, CursorAck 7 | Session 3, Detached 4, Acknowledged 13 |
| RPC | headless Open 3, Prompt 6, LoginStart 9, LoginResult 10, Account 11, Model 12, ListSessions 14, WatchSessions 15 | Session 3, Admitted 5, LoginChallenge 7, Account 8, ModelList 9, SessionList 14, WatchStarted 15 |

Failure is opcode 6 in reply direction on the request lane. Completion-correlated Failure and ToolSettled (11) are on Control, even after native Tool retirement. Reliable Ping/Pong use a fixed nine-byte body, opcode 13/10 respectively followed by one nonzero BE64 nonce; neither carries a request ID. ServerStatus and Ping are I/O-local; Interrupt outcome can wait for commit.

An RPC is admitted only after client FIN exactly at its first-record boundary, within the five-second negotiation budget. The server sends a correlated reply then FIN, except a successful Watch sends `WatchStarted` followed by `[80][SessionSummaryDelta]` records. Request FIN does not stop a Watch; STOP_SENDING on its receive half does. Reset or STOP on ordinary RPC abandons delivery, not work already admitted.

A Session's first verified reply precedes its events (`[80][DurableEvent]`). A failure or a headless replay of Open finishes without events. Clean Detach sends Detached then FIN and admits no further events; the client closes its write half. Reset/disconnect retires only routes owned by the affected stream/association. An exact initial request retry on the incumbent stream preserves the attachment and cursor. Changed parameters conflict. An exact live Attach retry on another stream conflicts; an exact Open retry there, or after disconnect, returns the original session headless. To follow a headless replay, use a fresh Attach if not already following.

Replies use `(peer generation, request_id, stream_id)`; an abandoned in-flight correlation is not transferable. Completed durable retries use the original command semantics and receipt namespace. CursorAck is validated against binding/association generation, exact stream/attachment and contiguous sent sequence, then against worker incarnation and durable latest. The database watermark is not another client's resume cursor. The SDK resumes from its own cursor, honors `CURSOR_EXPIRED`, and can advance on an unknown durable *detail* only when its header/sequence is valid.

## Pairing and instances

Hello field 7 and Welcome field 13 are the same nonzero 16-byte `instance_id`. The caller can persist an ID; otherwise the SDK securely generates it once per Backend and reuses it on reconnect. No registry entry is created. The signed statement is NUL-terminated ASCII `harness-lanes-pair/1`, then `exporter[32] || binding[16] || BE64(binding_version) || BE32(roles) || instance_id[16] || BE64(capabilities) || BE16(primitive_count) || canonical primitive entries`. The exporter derivation, join statement, and chunk-hash input are unchanged. Welcome echoes the verified instance. Effective CLIENT-only may replace only the same binding and instance in the CLIENT-only namespace. Effective RUNNER (including combined roles) replaces only the prior effective RUNNER on the binding, regardless of instance. No unrelated eviction at capacity. Retire old routes before authorizing the replacement; revocation retires every affected association. All existing binding stamp, generation and SQL fences remain.

## DATAGRAM

RFC 9221 is optional: advertise 1200 as `max_datagram_frame_size` when enabled. Signed capability bit 0 is echoed only when both QUIC peers allow a 1024-byte application datagram. Before verified authorization, on suspension/revocation, or on 0-RTT, discard input and do not reflect it. Unknown kinds, malformed or oversized bodies, and unavailable paths drop without a reliable retry. Without negotiated DATAGRAM, use reliable Ping and disable Preview.

Ping (kind `01`, client to server) and Pong (`02`, server to client) are exactly `[kind][seven zero bytes][BE64 nonzero nonce]`. At most eight outstanding SDK probes across both paths, using distinct nonces during one connection; IDs stay local. Expired/duplicate nonce does not close the connection or match later work. Server Ping bucket: 512 per second with burst 32, at most eight queued Pongs, expiring after 17 ms. Explicit reliable probes are valid even when DATAGRAM is available.

Preview (`03`, server to CLIENT) has a 44-byte header:

```
kind:u8 form:u8 reserved_zero:u16 stream:BE64 execution:BE64 epoch:BE32
preview_sequence:BE64 as_of_durable_sequence:BE64 call_len:BE16 action_len:BE16
call_id[call_len] action[action_len] delta[remaining]
```

Total at most 1024 bytes; nonempty delta; execution, epoch, preview sequence and client-opened Session stream ID are nonzero. Form 0 is text and has zero metadata lengths; form 1 requires nonempty UTF-8 call ID and action (action bounded by the tool action limit). No NUL or invalid UTF-8. Split only on code point boundaries; repeat metadata in every fragment, or drop when metadata leaves no space for one code point. Each attachment has one replaceable bounded 4 KiB unsent group, expiring at 17 ms. Preview only for confirmed active attachments at the current durable frontier; a later durable enqueue/retirement/suspension discards pending preview. Sequence increases across executions; replacement can cause gaps. No reassembly or recovery. SDK delivers only on the matching active stream at `as_of == delivered`, with strictly greater preview sequence; gaps (including first sequence greater than one) are indicated. Final/durable progress supersedes stale previews. Callback views are borrowed only for the callback, on the owner pump, never inside an ngtcp2 callback.

## Tool duplex

Server to runner: `[01][ToolDispatch]` or `[02]` (reconcile ready) as the first record, then optional `[03][ToolCancel]` matched to the complete attempt. Validate exact dispatch argument hash and preface scope. Runner input is admitted only once the addressed opener has been submitted. Cancel is a fence/drain request, not a disposition.

Runner to server: `[01]` receipt, `[02][BE32 sequence][u8 channel][raw output]` chunks, `[03][ToolCompletion]` terminal. Channels 1/2 denote stdout/stderr. Each chunk is nonempty, within negotiated chunk limit, and total output is at most 131072 bytes; payload may contain arbitrary bytes. DB still checks count, channels, exact retry prefixes, canonical hash, proof and attempt/generation. The runner normally sends FIN with its last record; FIN alone never changes the ledger. The server keeps its send half live until DB outcome, then clean FIN on accepted completion or failure/reset as appropriate. Only a correctly scoped post-commit Control receipt confirms settlement. Association loss after commit leaves a journal unconfirmed if no receipt arrived; no synthetic ACK, redispatch of settled work, or new discovery RPC. Still-open attempts can reconcile from an exact journal. No compression, artifact transfer, stdin or remote approval.

## Scheduling and cutover acceptance

Credit and priority are separate. Reliable Control and probes are critical; Tool and live Session are live; RPC and Watch are rpc; initial durable backfill through the Session reply's `latest_sequence` is replay. The first Session reply uses live priority and bulk credit. Preserve FIFO and choose by first unsent frame. Weighted per-peer service is 8:4:2:1, skipping empty or blocked classes; keep the native connection and reactor control reserve. Preview is below reliable live traffic and gets at most one rpc-tier opportunity per peer per rotation. No guarantees override shared congestion or pacing.

Integrate only one buildable server/SDK/fixture generation. Require independent vectors and native guards; single/split lane isolation and stopped Watches; same-binding CLIENT instance isolation and exclusive RUNNER fencing; unknown detail/expired cursor and exact mutation retry; bounded DATAGRAM loss, stale Preview and reliable fallback; duplex cancel, exact raw-byte/hash limits and post-commit receipt; no premature replies across held locks or primary flush; restart, pressure and steady-state allocation cuts. Run the repository pin gate and `just app-verify server`. Record matched performance separately; historical wire and profiling receipts are not qualification of this generation.

## Go SDK transport

The Go SDK uses stock quic-go. It may advertise a DATAGRAM transport parameter
above 1200 bytes. It applies the 1024-byte application cap and enables Preview
only after the authorized peer negotiates DATAGRAM support.

The Go SDK assigns urgency by lane to the QUIC scheduler. The native packet
scheduler and its reactor reserve apply to the native transport. The Go SDK
counts closing streams through application cleanup and relies on QUIC credit
for peer retirement. It retains the shared long-lived stream budget and the
eight transient RPC slots. Qualification exercises reliable Control while other
lanes are busy.
