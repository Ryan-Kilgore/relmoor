#pragma once

#include "harness.pb.h"
#include "relmoor/types.hpp"
#include <openssl/types.h>

#include <chrono>
#include <memory>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace relmoor {
namespace v2 = relmoor::wire;
using StreamId = std::int64_t;
using Clock = std::chrono::steady_clock;

struct RunnerChunk;

struct Config {
    std::string host, ca_file;
    std::uint16_t port = 0;
    Id binding{};
    std::uint64_t binding_version = 0;
    std::uint32_t roles = 1; // CLIENT=1, RUNNER=2; these roles remain independent.
    std::vector<v2::Primitive> primitives{};
    std::chrono::milliseconds request_timeout{5000};
    bool automatic_cursor_ack = true;
    bool reconnect = true;
    Id instance_id{}; // Zero generates a fresh instance once, reused on reconnect.
    bool datagrams = true;
    bool datagram_ping = true;
};

enum class Submit { queued, not_ready, invalid, pressure };

// References and text are borrowed until the callback returns. Finishing the
// Durable callback is the delivery boundary for automatic cursor ACK.
namespace events {
struct Ready { const v2::Welcome &welcome; };
struct Offline { std::string_view detail; };
struct ProtocolError { std::string_view detail; };
struct Receipt { Id request; const v2::ControlReply &reply; };
struct UnknownReceipt { Id request; std::string_view detail; };
struct RequestLost { Id request; std::string_view detail; };
struct Pong { Id request; bool datagram; };
struct PingTimeout { Id request; bool datagram; };
// Synthesized from a verified first reply, not a responder wire preface.
struct SubscriptionPreface {
    StreamKind kind;
    Id session{}, attachment_or_watch{};
    std::uint64_t after_sequence = 0;
};
struct SessionBound { Id session, attachment; StreamId stream; const SubscriptionPreface &preface; };
struct Watching { Id request, watch; StreamId stream; const SubscriptionPreface &preface; };
struct Replaying { Id session; std::string_view detail; };
struct Durable { Id session, attachment; StreamId stream; const v2::DurableEvent &durable; };
struct Preview { Id session, attachment; StreamId stream; PreviewView preview; };
struct Summary { Id request, watch; StreamId stream; const v2::SessionSummaryDelta &summary; };
// Verified opener metadata only; wait for ToolRecord or ToolReady to send.
struct ToolOpen { StreamId stream; const Preface &preface; };
struct ToolRecord { StreamId stream; const Preface &preface; const v2::ServerToolRecord &tool; };
struct ToolReady { StreamId stream; const Preface &preface; };
struct ToolLost { StreamId stream; const Preface &preface; std::string_view detail; };
struct ToolCancel { Attempt attempt; StreamId stream; };
struct ToolSettled { Id request; Attempt attempt; std::optional<StreamId> stream; };
} // namespace events

using Notice = std::variant<events::Ready, events::Offline, events::ProtocolError, events::Receipt,
    events::UnknownReceipt, events::RequestLost, events::Pong, events::PingTimeout,
    events::SessionBound, events::Watching, events::Replaying, events::Durable,
    events::Preview, events::Summary, events::ToolOpen, events::ToolRecord, events::ToolReady,
    events::ToolLost, events::ToolCancel, events::ToolSettled>;
using Callback = void (*)(void *, const Notice &);

// One owner thread. Do not call pump or destroy from a callback. Submission
// and stream operations may be called from a callback. References to Welcome
// are valid until disconnect. The client retains an OpenSSL reference to pairing_key.
class Backend {
public:
    Backend(Config, EVP_PKEY &pairing_key, Callback, void *context = nullptr);
    ~Backend();
    Backend(const Backend &) = delete;
    Backend &operator=(const Backend &) = delete;

    int event_fd() const noexcept;
    std::optional<Clock::time_point> deadline() const noexcept;
    const v2::Welcome *welcome() const noexcept;
    void pump();

    // All request IDs are caller-owned opaque nonzero 16-byte values. Successful
    // Attach and Watch are reissued after reconnect. A gap detaches and resumes
    // from the last delivered cursor, never from the server's advertised latest.
    // Ping uses the caller ID locally and emits Pong or PingTimeout, not Receipt.
    Submit submit(const v2::ControlRequest &);
    // Cancel a current Watch stream once. Does not affect other watches.
    bool unwatch(StreamId);
    Submit send_tool(StreamId, const v2::RunnerToolRecord &, bool fin = false);
    Submit send_tool_chunk(StreamId, const RunnerChunk &);
    bool park_tool(StreamId);

private:
    struct State;
    std::unique_ptr<State> state_;
};
} // namespace relmoor
