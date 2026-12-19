# Following a RELMOOR connection

The server and both SDKs use ALPN `harness` over QUIC v1 and TLS 1.3.
Load the profile's CA certificate and the binding's Ed25519 key. The client
signs a pairing statement tied to the connection. The server checks the
binding version, roles, and workspace before granting access in `Welcome`.

| Stream | Opened by | Lifetime and purpose |
| --- | --- | --- |
| Control | Client | One per connection. Hello, status, reliable probes, and settlement replies. |
| Session | Client | One per attachment. Carries durable events in sequence. |
| Tool | Server | One dispatch or reconciliation. Carries attempt coordinates, evidence, and output chunks. |
| RPC | Client | One request. A watch keeps the response side open for updates. |

The optional datagram path carries previews and probes. A missing preview
can leave a gap in the display. Rebuild the conversation from durable
events. Each SDK handles ping nonces locally. A lost datagram can expire
without a response.

For exact bytes, use [the lane specification](../proto/HARNESS-LANES.md),
[protobuf messages](../proto/harness.proto), and [wire vectors](../proto/vectors.json).
[Native lane definitions](../transport/src/wire/lanes.hpp) supply opcodes
to the [Go generator](../scripts/application/generate-go-opcodes.py).
The earlier `core3/1` and `core3/2` drafts appear in the
[decision history](decisions-history.md). They have no separate listener.

See [recovery](durability.md) for request retries and cursor handling.
