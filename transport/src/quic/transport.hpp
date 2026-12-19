#pragma once

#include "quic/tls.hpp"
#include "reactor.hpp"

#include <array>
#include <deque>
#include <limits>
#include <memory>
#include <memory_resource>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace harness {
void quic_set_idle_timeout_ms(unsigned ms) noexcept;
}

namespace harness::quic_transport {

using PeerId = std::uint64_t;
inline constexpr auto never = std::numeric_limits<MonoTime>::max();
inline constexpr unsigned max_active = 4;
inline constexpr unsigned max_draining = 8;
inline constexpr unsigned max_peer_uni = 20;
inline constexpr unsigned max_local_uni = 16;
inline constexpr unsigned max_bidi = 8; // Per initiator.
inline constexpr unsigned stream_slots = 64;
inline constexpr unsigned association_limit = 64; // Hard allocation bound per pool.
inline constexpr std::array<std::size_t, 2> bytes_limit{512 * 1024, 2 * 1024 * 1024};
inline constexpr std::array<std::size_t, 2> records_limit{64, 256};
inline constexpr std::size_t mtu = 1452;
inline constexpr std::size_t datagram_capacity = 1024;
enum class Priority : unsigned { critical, live, rpc, replay };
inline constexpr unsigned priority_bit(Priority p) noexcept { return 1U << unsigned(p); }

struct Credit {
    std::size_t bytes = 0, records = 0;
    bool room(unsigned band, std::size_t size) const noexcept {
        return bytes + size <= bytes_limit[band] && records < records_limit[band];
    }
    std::size_t budget(unsigned band) const noexcept {
        return records < records_limit[band] ? bytes_limit[band] - bytes : 0;
    }
    void add(std::size_t size) noexcept { bytes += size; ++records; }
    void remove(std::size_t size) noexcept { bytes -= size; --records; }
};

struct StreamAddress {
    std::int64_t id;
    unsigned index, band;
};
struct Frame { std::pmr::string bytes; std::uint64_t end; Priority priority; };
struct Stream {
    std::int64_t id;
    unsigned index, band;
    Priority write_priority;
    std::pmr::string retained;
    std::size_t retained_head = 0;
    std::uint64_t received = 0, pending_credit = 0;
    std::optional<std::pmr::deque<Frame>> output;
    std::uint64_t end = 0;
    std::size_t sending = 0, next_frame = 0, frame_offset = 0;
    std::uint64_t acked = 0;
    std::size_t tx_pending = 0; // Queued bytes not yet submitted to ngtcp2.
    std::optional<std::uint64_t> stop_pending, reset_pending;
    std::uint64_t uncredited = 0, queued_credit = 0;
    std::uint64_t write_blocked_generation = 0;
    bool local, received_fin = false, fin_delivered = false, receive_aborted = false;
    bool closed = false, finishing = false, fin_sent = false, send_aborted = false;

    Stream(std::int64_t sid, unsigned slot, bool initiated, unsigned priority, std::pmr::memory_resource &memory) noexcept
        : id(sid), index(slot), band(priority), write_priority(band ? Priority::live : Priority::critical),
          retained(&memory), local(initiated) {}

    bool bidi() const noexcept { return !(id & 2); }
    bool can_receive() const noexcept { return bidi() || !local; }
    bool can_send() const noexcept { return bidi() || local; }

    std::size_t retained_size() const noexcept { return retained.size() - retained_head; }
    std::span<const char> retained_suffix() const noexcept {
        return std::span<const char>(retained).subspan(retained_head);
    }
    void retain(std::span<const char>);
    void consume_retained(std::size_t) noexcept;
    void release_retained() noexcept;

    StreamAddress address() const noexcept { return {id, index, band}; }
    std::size_t frame_count() const noexcept { return output ? output->size() : 0; }
    bool has_output() const noexcept {
        return can_send() && !send_aborted && (next_frame < frame_count() || (finishing && !fin_sent));
    }
    std::size_t vectors(std::span<ngtcp2_vec>) noexcept;
    void submitted(std::size_t count, bool fin) noexcept;
    void ack(Credit &, std::uint64_t offset, std::uint64_t size) noexcept;
    void abort_send(Credit &, std::size_t &connection_pending) noexcept;
};

struct PacketScheduler {
    static constexpr std::array<unsigned, 4> weight{8, 4, 2, 1};
    std::array<std::uint64_t, 4> send_ready{};
    std::array<unsigned, 4> send_cursor{};
    unsigned service_class = 0, service_left = weight[0];
    unsigned datagram_ready = 0; // Priority mask maintained by protocol callbacks.
    bool probe_turn = false, preview_attempted = false, datagram_deferred = false;

    void advance_priority() noexcept {
        service_class = (service_class + 1) % weight.size();
        service_left = weight[service_class];
    }
    void on_served(Priority priority, bool is_datagram, bool out_of_turn) noexcept {
        if (priority == Priority::critical) probe_turn = !is_datagram;
        if (!out_of_turn && !--service_left) advance_priority();
    }
};

class Transport;
struct Connection {
    Transport &owner;
    void *protocol = nullptr; // Optional owner-thread state, valid until peer destruction.
    PeerId id;
    QuicTlsSession tls;
    ngtcp2_conn *conn = nullptr;
    std::array<ngtcp2_cid, 16> aliases{};
    std::array<std::optional<Stream>, stream_slots> streams;
    std::array<Credit, 2> input{}, output{};
    std::array<bool, 2> resume{};
    std::uint64_t pending_credit = 0;
    std::size_t retained_bytes = 0;
    std::size_t tx_pending = 0;
    std::uint64_t rx_generation = 1;
    PacketScheduler scheduler{};
    bool datagram_authorized = false;
    bool connected = false, down = false, close_pending = false;
    bool writable = false;
    MonoTime started = 0, retire = never, resend_close = 0;
    const char *protocol_error = nullptr;
    std::optional<std::uint64_t> application_error;
    std::uint64_t bulk_flow_reserve = 0;
    ngtcp2_ccerr close_error{};
    UdpPath close_path;
    std::array<std::uint8_t, mtu> close_bytes;
    std::size_t close_size = 0;

    // All of these run on the transport owner thread. Ingress bytes are borrowed;
    // leave the unconsumed suffix in the span. Never reenter ngtcp2 from one.
    struct Read {
        std::size_t credit;
        const char *error;
        std::size_t queued_credit = 0;
    };
    struct End { bool finish_send; const char *error; };

    Connection(Transport &transport, PeerId peer) : owner(transport), id(peer) {}
    Stream *find(std::int64_t sid) noexcept;
    Stream *add(std::int64_t sid, bool local);
    void credit(Stream &, std::size_t size) noexcept;
    void mark_send(Stream &) noexcept;
    int invalid(const char *message, std::optional<std::uint64_t> code = {}) noexcept;
    void on_connected();
    void on_disconnected(const char *reason);
    static unsigned band_of(std::int64_t sid) noexcept;
    Read on_read(StreamAddress, std::span<const char> &, Credit &);
    bool waiting(unsigned slot) const noexcept;
    bool idle(unsigned slot) const noexcept;
    End on_finish(StreamAddress) noexcept;
    const char *on_reset(StreamAddress, std::uint64_t app_error) noexcept;
    const char *on_closed(StreamAddress, std::optional<std::uint64_t> app_error) noexcept;
    const char *on_write_stopped(StreamAddress) noexcept;
    void on_discard(StreamAddress, Credit &) noexcept;
    void on_retire(unsigned slot) noexcept;
};

struct PeerDeleter { void operator()(Connection *) const noexcept; };
using OwnedPeer = std::unique_ptr<Connection, PeerDeleter>;
// Installed once on the owner thread. A peer and its protocol state have a
// common lifetime. read borrows ingress only for the call and advances the
// span to leave any unconsumed suffix with the transport.
struct Callbacks {
    bool (*room)(void *);
    OwnedPeer (*create)(void *, Transport &, PeerId);
    void (*destroy)(Connection &) noexcept;
    void (*connected)(Connection &);
    void (*disconnected)(Connection &, const char *);
    Connection::Read (*read)(Connection &, StreamAddress, std::span<const char> &, Credit &);
    bool (*waiting)(const Connection &, unsigned) noexcept;
    bool (*idle)(const Connection &, unsigned) noexcept;
    Connection::End (*finish)(Connection &, StreamAddress) noexcept;
    const char *(*reset)(Connection &, StreamAddress, std::uint64_t) noexcept;
    const char *(*closed)(Connection &, StreamAddress, std::optional<std::uint64_t>) noexcept;
    const char *(*write_stopped)(Connection &, StreamAddress) noexcept;
    void (*discard)(Connection &, StreamAddress, Credit &) noexcept;
    void (*retire)(Connection &, unsigned) noexcept;
    // Borrow only during the callback or one native packet write. No application
    // code or database work runs in a transport callback.
    void (*read_datagram)(Connection &, std::span<const char>) noexcept = nullptr;
    std::span<const char> (*peek_datagram)(Connection &, Priority, MonoTime) noexcept = nullptr;
    void (*consume_datagram)(Connection &, Priority) noexcept = nullptr;
};

struct ReceiveWindows {
    std::size_t initial_bidi = 64 * 1024, initial_uni = 32 * 1024, initial_connection = 2 * 1024 * 1024;
    std::size_t stream_ceiling = 0, connection_ceiling = 0; // Zero disables native autotuning.

    std::size_t initial_stream(bool bidi) const noexcept { return bidi ? initial_bidi : initial_uni; }
    std::size_t retained_limit() const noexcept { return connection_ceiling ? connection_ceiling : initial_connection; }
};

struct Config {
    std::string_view alpn;
    unsigned peer_bidi;
    bool replenish_peer_bidi;
    unsigned peer_uni = max_peer_uni;
    unsigned local_bidi = max_bidi;
    unsigned local_uni = max_local_uni;
    unsigned active = max_active;
    unsigned draining = max_draining;
    std::uint64_t protocol_error = 0x100;
    bool strict_draining = false;
    std::uint64_t control_flow_reserve = 0;
    const Callbacks *callbacks = nullptr;
    void *context = nullptr;
    std::pmr::memory_resource *memory = std::pmr::new_delete_resource();
    ReceiveWindows receive_windows{};
    bool datagrams = false;
};

class Transport {
public:
    ~Transport();
    Transport(const Transport &) = delete;
    Transport &operator=(const Transport &) = delete;

    bool listen(std::string_view, std::uint16_t, const char *, const char *, std::string &);
    bool connect(const char *, std::uint16_t, const char *, std::string &);
    void complete(const Reactor::Completion &);
    void pump(MonoTime);
    std::optional<MonoTime> expiry() const noexcept;
    bool take_writable(PeerId) noexcept;
    void close(PeerId);
    bool writing() const noexcept;
    std::uint16_t port() const noexcept;

#ifdef HARNESS_TRANSPORT_METRICS
    struct Metrics {
        std::uint64_t rx_appended = 0, rx_compacted = 0;
        std::uint64_t datagrams_received = 0;
        std::uint64_t stream_blocked = 0, connection_blocked = 0;
        std::array<std::uint64_t, 32 * association_limit + 1> cid_probes{};
        std::array<std::uint64_t, stream_slots + 1> stream_probes{}, eligible_probes{};
    };
    const Metrics &metrics() const noexcept { return metrics_; }
#endif
    std::uint64_t receive_drops() const noexcept { return rx_drops_; }

    Transport(Reactor &, bool server, Config);
    Connection *peer(PeerId) noexcept;
    std::pmr::memory_resource &memory() const noexcept { return *config_.memory; }
    const auto &associations() const noexcept { return peers_; }
    bool datagrams(const Connection &) const noexcept;
    enum class Direction { bidi, uni };
    unsigned credit(const Connection &, Direction) const noexcept;
    Stream *open(Connection &, Direction);
    // Scope errors to one half of one known stream. Call outside callbacks.
    bool reset_write(Connection &, Stream &, std::uint64_t app_error);
    bool stop_read(Connection &, Stream &, std::uint64_t app_error);
    void close(PeerId, std::uint64_t app_error);
    void retire_record(PeerId, unsigned band, std::int64_t sid, std::size_t payload, std::size_t flow) noexcept;

    static bool band_room(const Connection &p, unsigned band, std::size_t size) noexcept {
        return p.output[band].room(band, size);
    }
    static bool stream_room(const Stream &, std::size_t) noexcept;
    static void queue(Connection &, Stream &, std::pmr::string &&, bool fin,
                      std::optional<Priority> = {});

private:
    friend struct Connection;
#ifdef HARNESS_TRANSPORT_METRICS
    Metrics metrics_;
#endif
    friend struct PeerDeleter;
    const bool server_;
    const Config config_;
    Reactor &reactor_;
    QuicTlsContext tls_;
    UdpAddress local_;
    int fd_ = -1;
    IoToken rx_ = 0, write_poll_ = 0;
    std::uint64_t rx_drops_ = 0;
    std::array<IoToken, Reactor::send_limit> sends_{};
    MonoTime rx_retry_ = 0, tx_retry_ = 0;
    PeerId next_peer_ = 0;
    std::size_t peer_cursor_ = 0;
    std::pmr::vector<OwnedPeer> peers_;

    Connection *route(const std::uint8_t *, std::size_t) noexcept;
    bool alias(Connection &, const ngtcp2_cid &) noexcept;
    unsigned live() const noexcept;
    bool can_admit() const noexcept;
    Connection *admit(UdpPath, const ngtcp2_cid &, const ngtcp2_cid &, const ngtcp2_cid *, const char *, std::string &);
    static ngtcp2_callbacks make_callbacks(bool server) noexcept;
    static bool receive_bytes(Connection &, Stream &, std::span<const char> &);
    static int checked_fin(Connection &, Stream &) noexcept;
    static void abort_receive(Connection &, Stream &) noexcept;
    int receive(Connection &, Stream &, std::uint32_t flags, std::uint64_t offset, std::span<const char>);
    bool apply_receive_credit(Connection &);
    void down(Connection &, MonoTime, const char *, int, std::optional<std::uint64_t> app_error = {});
    void fail(Connection &, MonoTime, int);
    void queue_packet(Reactor::SendLease, const UdpPath &, std::size_t);
    void version_negotiation(const Reactor::Completion &, const ngtcp2_version_cid &);
    Connection *route_reset(const Reactor::Completion &) noexcept;
    void read_packet(const Reactor::Completion &, MonoTime);
    static bool send_credit(Connection &, const Stream &) noexcept;
    static Stream *choose_stream(Connection &, Priority, std::size_t &probes) noexcept;
    static bool copy_path(UdpPath &, const ngtcp2_path &) noexcept;
    std::size_t write_packet(Connection &, MonoTime);
    static bool socket_loss(int) noexcept;
};

} // namespace harness::quic_transport
