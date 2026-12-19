# C++23 Backend SDK

The C++23 SDK connects clients and tool runners to RELMOOR over the same QUIC
[wire protocol](../docs/protocol.md) as the [Go SDK](go/README.md). It builds
directly from a RELMOOR source checkout without needing PostgreSQL headers.

## Build and link

Install the [native toolchain](../docs/toolchain.md#build-and-local-launch) and
OpenSSL 3, then build from the repository root:

```sh
scripts/application/setup-native.sh
cmake -S sdk -B .local/application/sdk-build -G Ninja
cmake --build .local/application/sdk-build --target relmoor_sdk
```

To embed the SDK in your own CMake project, call
`add_subdirectory(path/to/relmoor/sdk relmoor-sdk)` and link `relmoor::sdk`.
Keep the sibling `transport/` and `proto/` directories alongside `sdk/` and run
`setup-native.sh` first. See the
[example CMake consumer](../application/tests/sdk-consumer/CMakeLists.txt) for a
complete working setup.

## Drive a connection

Start by [pairing a client](../application/README.md#pair-a-client) so you have
a CA file, binding ID, binding version, and Ed25519 pairing key (`EVP_PKEY`,
which the backend retains a reference to).

The example below wires `relmoor::Backend` to an application `Journal` whose
`commit` persists each event payload and cursor together. Event views passed to
your callback are borrowed and stay valid only until the callback returns.

```cpp
#include <relmoor/backend.hpp>

void on_notice(void *context, const relmoor::Notice &notice) {
    if (const auto *event = std::get_if<relmoor::events::Durable>(&notice)) {
        auto &journal = *static_cast<Journal *>(context);
        journal.commit(event->session, event->attachment, event->durable);
    }
}

relmoor::Backend connect(relmoor::Config config, EVP_PKEY &key, Journal &journal) {
    return relmoor::Backend(config, key, on_notice, &journal);
}
```

A few rules for driving the event loop (see
[backend.hpp](include/relmoor/backend.hpp)):

- **Run on one owner thread.** Poll `event_fd()` until `deadline()`, then call
  `pump()` on readiness or timeout. Note that DNS resolution can block during
  dial.
- **Wait for `events::Ready` before sending commands.** Callbacks may enqueue
  new work, but keep `pump()` and backend destruction outside callbacks.
- **Choose an instance ID.** Leave `Config::instance_id` zero for a fresh
  ephemeral identity that survives reconnects, or persist a nonzero per-device
  ID to replace an old client instance after a process restart. A `CLIENT`-only
  connection can replace the same instance on a binding; `RUNNER` authority is
  always exclusive.

## Handle replies

Generate a fresh nonzero 16-byte request ID for each new command, and persist
durable mutations with their parameters before sending them.

| Signal | What to do |
| --- | --- |
| `Submit::queued` | Request was accepted locally. Wait for the matching reply. |
| `events::Receipt` | Inspect the server reply, including any typed errors. |
| `events::RequestLost` | Request did not get an answer. Decide whether to retry an unanswered read. |
| `events::UnknownReceipt` | For durable mutations, retry with the exact same request ID and parameters. An RPC may still finish after its stream closes. |
| `events::Pong` or `events::PingTimeout` | Match the local request ID and check the datagram flag. |

Keep unresolved Control request IDs reserved until the reply arrives or the
connection closes. OAuth commands do not have durable exact-retry receipts.

If you want reliable Ping while keeping streaming previews on datagrams, set
`Config::datagram_ping = false`. Set `Config::datagrams = false` to disable
both datagram features. The SDK never retries a lost datagram over a reliable
stream.

## Resume delivery

You can open a session already attached, or call `AttachSession` with your
last saved cursor. A retried `Open` can return an existing session without
attaching, so attach explicitly if needed.

- **Reconnection:** Active attachments and watches resume automatically when
  the connection comes back. Stream IDs belong only to the current connection.
  Call `Backend::unwatch` with `Watching.stream` to stop a watch, and
  `DetachSession` to detach from a session.
- **Acknowledgments:** With automatic acknowledgments enabled, finish writing
  the event to local storage before returning from the durable callback.
  `CursorAck` batches up to 16 events or 16 ms. Handle `CURSOR_EXPIRED`
  explicitly if the server has aged out old history.
- **Previews:** Streaming previews carry tentative text, optional tool
  coordinates, a sequence number, and a gap flag. Keep previews out of your
  durable cursor and replace them with the committed final event.

## Run a tool

1. **Set up [`relmoor::Runner`](include/relmoor/runner.hpp)** with a separate
   Ed25519 observer key, a durable local journal, and an approval policy. Wait
   for a verified `ToolRecord` (new dispatch) or `ToolReady` (reconciliation);
   `ToolOpen` provides stream metadata.
2. **Journal before executing.** Only run a newly approved, journaled intent
   returned by `begin`. On `ToolCancel`, fence the named attempt and drain its
   output. Call `complete` only once the attempt is fenced and drained, and
   keep the recorded bytes immutable.
3. **Send output in journal order.** For each journal index, send chunks with
   `RunnerReply::chunk` and `send_tool_chunk`, or send records with
   `make_record` and `send_tool`. Advance only after `Submit::queued`, and send
   `FIN` on completion.
4. **Confirm settlement.** During reconciliation, match evidence to the exact
   attempt. Wait for `ToolSettled` before marking an attempt settled in your
   journal, even if the tool stream has already closed. See
   [recovery after a disconnect](../docs/durability.md) for the full recovery
   model.
