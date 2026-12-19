#pragma once

#include "quic/transport.hpp"
#include "wire/lanes.hpp"
#include "harness.pb.h"

#include <memory>
#include <variant>

namespace harness {

// Owner-thread transport only. Nothing delivered here is a durable acknowledgment,
// an attachment binding, or permission to execute an external effect.
class QuicSession final {
public:
    using Peer = quic_transport::PeerId;
    using StreamId = std::int64_t;
    enum Role : unsigned { client = 1, runner = 2 };
    struct ControlLease {
        void *slot = nullptr;
        void (*retire)(void *) noexcept = nullptr;
        template<class T> void operator()(const T *) const noexcept { retire(slot); }
    };
    using ParsedControl = std::unique_ptr<const relmoor::wire::ControlRequest, ControlLease>;
    using ParsedCompletion = std::unique_ptr<const relmoor::wire::ToolCompletion, ControlLease>;
    struct ServerIngress {
        std::pmr::string body;
        relmoor::wire::ControlRequest::BodyCase control = relmoor::wire::ControlRequest::BODY_NOT_SET;
        std::optional<wire::Id> settlement{};
        ParsedControl request{nullptr, ControlLease{}};
        ParsedCompletion completion{nullptr, ControlLease{}};
    };
    struct Probe { std::uint64_t nonce; bool datagram; };
    // Preview only; the bytes remain owned by this session until the next pump.
    struct Datagram { Peer peer; std::span<const char> bytes; };
    using Record = std::variant<std::monostate, relmoor::wire::ControlRequest, relmoor::wire::ControlReply,
                                relmoor::wire::DurableEvent, relmoor::wire::ServerToolRecord, relmoor::wire::RunnerToolRecord,
                                relmoor::wire::ToolCancel, relmoor::wire::SessionSummaryDelta, Probe, ServerIngress>;
    enum class Kind { connected, disconnected, tool_ready, record, fin, reset, stopped, closed };
    struct Notice {
        Kind kind;
        Peer peer;
        StreamId stream = -1;
        std::optional<wire::Preface> preface{};
        std::optional<std::uint64_t> code{};
        Record record{};
        const char *reason = nullptr; // Static diagnostic, not trusted peer text.
    };
    struct ServerParser {
        void *context = nullptr;
        ParsedControl (*control)(void *, std::string_view) = nullptr;
        ParsedCompletion (*completion)(void *, std::string_view) = nullptr;
    };
    struct Config {
        static constexpr unsigned automatic = std::numeric_limits<unsigned>::max();
        unsigned active_associations = 8, draining_associations = 8;
        // Defaults depend on the endpoint; setters may lower data-stream ceilings.
        unsigned peer_bidi = automatic, peer_uni = automatic;
        unsigned local_bidi = automatic, local_uni = automatic;
        std::pmr::memory_resource *memory = std::pmr::new_delete_resource();
        ServerParser parser{};
        bool datagrams = true;
    };
    struct Opened { StreamId stream; std::uint64_t preface_end; };
    struct Sent { StreamId stream; std::uint64_t end; };
    struct Tx {
        std::size_t stream_bytes, association_bytes, stream_records, association_records;
        std::uint64_t stream_flow, connection_flow; // Remaining after unsent reservations.
    };
    using Permit = bool (*)(void *, const Notice &);

    QuicSession(Reactor &, bool server);
    QuicSession(Reactor &, bool server, Config);
    ~QuicSession();

    void complete(const Reactor::Completion &c) { transport_.complete(c); }
    bool connect(const char *host, std::uint16_t port, const char *ca, std::string &error)
    { return transport_.connect(host, port, ca, error); }
    bool listen(std::string_view address, std::uint16_t port, const char *cert, const char *key, std::string &error)
    { return transport_.listen(address, port, cert, key, error); }
    std::uint16_t port() const noexcept { return transport_.port(); }
    bool take_writable(Peer peer) noexcept { return transport_.take_writable(peer); }
    bool writing() const noexcept { return transport_.writing(); }
    void pump(MonoTime);
    std::optional<MonoTime> expiry() const noexcept;

    std::optional<Notice> take() { return take_if(nullptr, nullptr); }
    // Pings, other associations and other streams can bypass a parked record.
    // Clean FIN follows queued records; abort notices bypass the predicate.
    // The predicate may inspect a notice but must not reenter the adapter.
    std::optional<Notice> take_if(Permit, void * = nullptr);
    std::optional<Datagram> take_datagram() noexcept;
    bool exporter(Peer, const wire::Id &binding, wire::Digest &) noexcept;
    // Server: caller checked the proof and current verifier. Dial: caller checked
    // the matching Welcome. Neither call trusts values from an unrelated record.
    std::optional<std::uint64_t> authorize(Peer, const relmoor::wire::ControlReply &welcome);
    bool authorize(Peer, const relmoor::wire::Welcome &welcome);
    void suspend(Peer, bool suspended = true) noexcept;
    void close(Peer, wire::Code = wire::Code::no_error);

    std::optional<Sent> send(Peer, const relmoor::wire::ControlRequest &, std::optional<StreamId> = {});
    std::optional<std::uint64_t> send(Peer, StreamId, const relmoor::wire::ControlReply &, bool fin = false);
    bool datagrams(Peer) noexcept; // Native negotiation, including before the signed Hello.
    bool datagram_authorized(Peer) noexcept; // Signed capability and live authorization.
    bool send_probe(Peer, std::uint64_t nonce, bool datagram);
    unsigned bidi_credit(Peer) noexcept; // Server RUNNER exchanges; closing slots still count.
    bool control_room(Peer, std::size_t framed_bytes) noexcept;

    // The dispatch record is mandatory in dispatch mode and forbidden in reconcile mode.
    std::optional<Opened> open_tool(Peer, const wire::Preface &, const relmoor::wire::ToolDispatch * = nullptr);
    bool send_tool_cancel(Peer, StreamId, const relmoor::wire::ToolCancel &);
    bool send_preview(Peer, StreamId, std::uint64_t execution, std::uint32_t epoch, std::uint64_t as_of, wire::PreviewFields);
    std::optional<std::uint64_t> send_session(Peer, StreamId, const relmoor::wire::DurableEvent &, bool fin = false);
    // Writers fill only the validated protobuf child, without the framing opcode.
    using SessionBodyWriter = bool (*)(const void *, std::span<char>) noexcept;
    std::optional<std::uint64_t> send_session_body(Peer, StreamId, std::uint64_t sequence,
                                                  std::size_t body_bytes, SessionBodyWriter, const void *, bool fin = false);
    std::optional<std::uint64_t> send_watch(Peer, StreamId, const relmoor::wire::SessionSummaryDelta &, bool fin = false);
    // The DB producer validates the watch record before publishing it to IPC.
    std::optional<std::uint64_t> send_watch_body(Peer, StreamId, std::size_t, SessionBodyWriter, const void *,
                                                bool fin = false);
    enum class RunnerSend { invalid, pressure, queued };
    [[nodiscard]] RunnerSend send_runner(Peer, StreamId, const relmoor::wire::RunnerToolRecord &,
                                         bool fin = false, bool settlement_room = true);
    [[nodiscard]] RunnerSend send_runner_chunk(Peer, StreamId, const wire::RawToolChunk &);
    bool finish(Peer, StreamId); // Clean send FIN; does not finish the receive half.
    bool stop(Peer, StreamId, wire::Code); // STOP_SENDING on receive half only.
    bool reset(Peer, StreamId, wire::Code); // RESET_STREAM on send half only.
    bool park(Peer, StreamId, wire::Code = wire::Code::stream_aborted);
    std::optional<Tx> tx(Peer, StreamId) noexcept;
    std::optional<std::uint64_t> acknowledged(Peer, StreamId) noexcept; // Live slot only.

#ifdef HARNESS_TRANSPORT_METRICS
    const auto &request_probes() const noexcept { return request_probes_; }
#endif

private:
    struct PeerState;
    quic_transport::Config transport_config(bool, Config);
    static const quic_transport::Callbacks callbacks_;
    const bool server_;
    const ServerParser parser_;
    std::pmr::deque<Notice> lifecycle_;
#ifdef HARNESS_TRANSPORT_METRICS
    std::array<std::uint64_t, 65> request_probes_{};
#endif
    std::size_t notice_cursor_ = 0, datagram_cursor_ = 0;
    // take_if() can queue an internal refusal without returning an app notice.
    bool refusal_ready_ = false;

    quic_transport::Transport transport_;

    PeerState *live(Peer) noexcept;
};

} // namespace harness
