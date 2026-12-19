#pragma once

#include "quic/session.hpp"
#include "wire/validation.hpp"

#include <google/protobuf/io/coded_stream.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <optional>
#include <utility>
#include <variant>

namespace harness::session_detail {
namespace qt = quic_transport;
namespace w = wire;
using namespace wire::validation;
using Request = relmoor::wire::ControlRequest;
using Reply = relmoor::wire::ControlReply;
using Kind = QuicSession::Kind;
using Code = w::Code;
using StreamKind = w::StreamKind;
using Priority = qt::Priority;
using RunnerRecord = relmoor::wire::RunnerToolRecord;
using Completion = relmoor::wire::ToolCompletion;
using StreamId = QuicSession::StreamId;

inline constexpr auto negotiation = 5 * NGTCP2_SECONDS;
inline constexpr auto ephemeral_ttl = 17 * NGTCP2_MILLISECONDS;
inline constexpr std::size_t control_bytes = 512 * 1024, control_records = 64;
inline constexpr std::size_t stream_bytes = w::max_frame + w::max_preview;
inline constexpr std::size_t bulk_bytes = 4 * stream_bytes, bulk_records = 256, stream_records = 32;
inline constexpr std::size_t flow_reserve = 16384, typed_header = 17, preview_header = 44;
inline constexpr unsigned client_slots = 48, runner_slots = 16, long_lived_slots = client_slots - 1 - 8;
inline constexpr std::size_t mutation_bytes = w::max_body, mutation_records = 48;
inline constexpr std::array<std::size_t, 2> rx_bytes{2 * w::max_body, bulk_bytes};
inline constexpr std::array<std::size_t, 2> rx_records{control_records, bulk_records};
inline constexpr unsigned max_correlations = 64, control_correlations = 8, max_pings = 8;
inline constexpr std::size_t lifecycle_limit = 4 * qt::association_limit;

inline std::uint64_t code(Code c) noexcept { return static_cast<std::uint64_t>(c); }

inline std::size_t framed_size(std::size_t n) noexcept {
    std::array<char, 4> prefix;
    const auto len = w::write_length(n, prefix);
    return len ? n + len : 0;
}

template<class Write>
std::optional<std::pmr::string> frame_body(std::pmr::memory_resource &memory, std::size_t body,
                                           Write write, std::string_view preface = {}) {
    std::array<char, 4> prefix;
    const auto n = w::write_length(body, prefix);
    if (!n) return {};
    std::pmr::string result(&memory);
    const auto length = preface.size() + n + body;
    result.resize_and_overwrite(length, [&](char *out, std::size_t) noexcept {
        if (!preface.empty()) std::memcpy(out, preface.data(), preface.size());
        std::memcpy(out + preface.size(), prefix.data(), n);
        return write(std::span(out + preface.size() + n, body)) ? length : 0;
    });
    if (result.empty()) return {};
    return result;
}

inline bool serialize(const google::protobuf::MessageLite &m, std::span<char> out) noexcept {
    auto *bytes = reinterpret_cast<std::uint8_t *>(out.data());
    return m.SerializeWithCachedSizesToArray(bytes) == bytes + out.size();
}

inline std::string_view preface_view(const w::Preface &preface, std::array<char, w::max_preface> &bytes) noexcept {
    return {bytes.data(), w::write_preface(preface, bytes)};
}

inline std::size_t remaining(std::size_t limit, std::size_t used) noexcept { return used < limit ? limit - used : 0; }

inline std::size_t utf8_prefix(std::string_view value, std::size_t size) noexcept {
    if (size >= value.size()) return value.size();
    while (size && (static_cast<unsigned char>(value[size]) & 0xc0) == 0x80) --size;
    return size;
}

struct PingBucket {
    static constexpr MonoTime one_token = NGTCP2_SECONDS, rate = 512, capacity = 32 * one_token;
    MonoTime last_refill = 0, tokens = capacity;

    constexpr bool ready(MonoTime now) noexcept {
        const auto elapsed = std::min(now - last_refill, one_token);
        tokens = std::min(capacity, tokens + elapsed * rate);
        last_refill = now;
        return tokens >= one_token;
    }
    constexpr void spend() noexcept { tokens -= one_token; }
    constexpr MonoTime refill_deadline() const noexcept {
        return tokens >= one_token ? qt::never : last_refill + (one_token - tokens + rate - 1) / rate;
    }
};

static_assert([] {
    PingBucket bucket;
    const MonoTime start = 2 * NGTCP2_SECONDS;
    for (unsigned i = 0; i < 32; ++i) {
        if (!bucket.ready(start)) return false;
        bucket.spend();
    }
    const auto refill = start + 1953125;
    return !bucket.ready(start) && bucket.refill_deadline() == refill &&
        !bucket.ready(refill - 1) && bucket.refill_deadline() == refill && bucket.ready(refill);
}());

struct ProbeQueue {
    std::array<std::uint64_t, max_pings> nonces;
    unsigned head = 0, count = 0;

    bool full() const noexcept { return count == nonces.size(); }
    void push(std::uint64_t nonce) noexcept { nonces[(head + count++) % nonces.size()] = nonce; }
    void pop() noexcept { head = (head + 1) % nonces.size(); --count; }
};

struct Pending {
    struct Scope { w::Id session, attachment{}; std::uint64_t after = 0; };
    w::Id id;
    StreamId stream;
    Reply::BodyCase reply;
    Request::BodyCase request = Request::BODY_NOT_SET;
    std::optional<w::Attempt> attempt{};
    std::optional<Scope> scope{};
    unsigned replies = 1;
};

struct Queued {
    QuicSession::Notice notice;
    std::size_t charge;
    bool command = false;
    std::optional<w::Id> settlement{};
};

struct PreviewGroup {
    std::pmr::string bytes; // BE16 length and one complete DATAGRAM per fragment.
    std::size_t head = 0;
    std::uint64_t sequence = 0;
    MonoTime deadline = 0;
    explicit PreviewGroup(std::pmr::memory_resource &memory) : bytes(&memory) {}
};

struct StreamDecoder {
    w::Decoder decoder;
    std::size_t prefix_credit = 0;
    bool blocked = false, held = false, admitted = false;

    explicit StreamDecoder(std::pmr::memory_resource &memory) noexcept : decoder(memory) {}
    void clear() noexcept { held = blocked = admitted = false; prefix_credit = 0; }
};

struct StreamClose {
    std::optional<std::uint64_t> reset, close_code;
    bool fin = false, stopped = false, closed = false;

    bool any_notice() const noexcept { return fin || reset || stopped || closed; }
};

struct AwaitingPreface {
    std::array<char, w::max_preface> header{};
    std::size_t header_size = 0;
};
struct ControlLane {};
struct SessionOpening {
    Request::BodyCase first = Request::BODY_NOT_SET;
    w::Id first_id{};
};
struct SessionBound {
    Request::BodyCase first;
    w::Id first_id;
    std::uint64_t event_cursor = 0;
    std::uint64_t replay_end = 0;
    std::optional<std::uint64_t> delivered{};
    PreviewGroup preview;
};
struct SessionTerminal {};
struct RpcOpening {
    Request::BodyCase first = Request::BODY_NOT_SET;
    w::Id first_id{};
    bool fin_seen = false;
};
struct RpcWatching {
    bool fin_seen = false;
};
struct RpcTerminal {
    bool fin_seen = false;
};
struct ToolAwaitingGrant {
    w::ToolMode mode;
    w::Attempt attempt;
};
struct ToolGranted {
    w::ToolMode mode;
    w::Attempt attempt;
};
struct ToolOpen {
    w::ToolMode mode;
    w::Attempt attempt;
    std::uint32_t sequence = 0;
    std::size_t chunk_bytes = 0;
};
struct ToolComplete {
    w::ToolMode mode;
    w::Attempt attempt;
};
struct Abandoned {
    std::optional<w::Preface> preface{};
};

using LanePhase = std::variant<
    AwaitingPreface,
    ControlLane,
    SessionOpening,
    SessionBound,
    SessionTerminal,
    RpcOpening,
    RpcWatching,
    RpcTerminal,
    ToolAwaitingGrant,
    ToolGranted,
    ToolOpen,
    ToolComplete,
    Abandoned>;

struct WireStream {
    LanePhase phase{AwaitingPreface{}};
    StreamDecoder rx;
    StreamClose close;
    std::optional<std::pmr::deque<Queued>> ready;
    std::uint64_t start_end = 0;
    MonoTime deadline = qt::never;
    std::optional<w::Id> refusal;
    bool refusal_conflict = false;
    bool long_lived = false;

    explicit WireStream(std::pmr::memory_resource &memory) noexcept : rx(memory) {}

    void push(Queued &&record, std::pmr::memory_resource &memory) {
        if (!ready) ready.emplace(&memory);
        ready->push_back(std::move(record));
    }
    bool queued() const noexcept { return ready && !ready->empty(); }
    bool dropped() const noexcept { return std::holds_alternative<Abandoned>(phase); }
    bool has_preface() const noexcept {
        return !std::holds_alternative<AwaitingPreface>(phase) &&
               (!std::holds_alternative<Abandoned>(phase) || std::get<Abandoned>(phase).preface.has_value());
    }
    std::optional<w::Preface> preface() const noexcept {
        if (std::holds_alternative<AwaitingPreface>(phase)) return std::nullopt;
        if (std::holds_alternative<ControlLane>(phase)) return w::Preface{StreamKind::control};
        if (std::holds_alternative<SessionOpening>(phase) || std::holds_alternative<SessionBound>(phase) ||
            std::holds_alternative<SessionTerminal>(phase)) return w::Preface{StreamKind::session};
        if (std::holds_alternative<RpcOpening>(phase) || std::holds_alternative<RpcWatching>(phase) ||
            std::holds_alternative<RpcTerminal>(phase)) return w::Preface{StreamKind::rpc};
        if (const auto *t = std::get_if<ToolAwaitingGrant>(&phase)) return w::Preface{StreamKind::tool, t->mode, t->attempt};
        if (const auto *t = std::get_if<ToolGranted>(&phase)) return w::Preface{StreamKind::tool, t->mode, t->attempt};
        if (const auto *t = std::get_if<ToolOpen>(&phase)) return w::Preface{StreamKind::tool, t->mode, t->attempt};
        if (const auto *t = std::get_if<ToolComplete>(&phase)) return w::Preface{StreamKind::tool, t->mode, t->attempt};
        return std::get<Abandoned>(phase).preface;
    }
    bool lane(StreamKind kind) const noexcept {
        const auto p = preface();
        return p && p->kind == kind;
    }
    bool is_bound() const noexcept {
        return std::holds_alternative<SessionBound>(phase) || std::holds_alternative<RpcWatching>(phase);
    }
    bool is_terminal() const noexcept {
        return std::holds_alternative<SessionTerminal>(phase) || std::holds_alternative<RpcTerminal>(phase);
    }
    bool is_rpc_waiting_for_fin(bool server) const noexcept {
        if (const auto *o = std::get_if<RpcOpening>(&phase)) return server && !o->fin_seen;
        if (const auto *t = std::get_if<RpcTerminal>(&phase)) return !t->fin_seen;
        return false;
    }
    void mark_rpc_fin() noexcept {
        if (auto *o = std::get_if<RpcOpening>(&phase)) o->fin_seen = true;
        else if (auto *w = std::get_if<RpcWatching>(&phase)) w->fin_seen = true;
        else if (auto *t = std::get_if<RpcTerminal>(&phase)) t->fin_seen = true;
    }
    const w::Attempt *tool_attempt() const noexcept {
        if (const auto *t = std::get_if<ToolAwaitingGrant>(&phase)) return &t->attempt;
        if (const auto *t = std::get_if<ToolGranted>(&phase)) return &t->attempt;
        if (const auto *t = std::get_if<ToolOpen>(&phase)) return &t->attempt;
        if (const auto *t = std::get_if<ToolComplete>(&phase)) return &t->attempt;
        return nullptr;
    }
};

inline bool chunk_allowed(const w::RawToolChunk &r, const ToolOpen &s, std::size_t limit) noexcept {
    return r.sequence && (r.channel == 1 || r.channel == 2) &&
        !r.bytes.empty() && r.bytes.size() <= limit && r.bytes.size() <= w::max_body - 6 &&
        (r.sequence <= s.sequence || (r.sequence == s.sequence + 1 && r.bytes.size() <= w::max_chunk - s.chunk_bytes));
}

inline void advance(ToolOpen &s, const w::RawToolChunk &r) noexcept {
    if (r.sequence > s.sequence) { ++s.sequence; s.chunk_bytes += r.bytes.size(); }
}

inline bool completion_allowed(const Completion &c, const ToolOpen &s) noexcept {
    return request_id(c.request_id()) && c.has_disposition() && disposition(c.disposition()) &&
           c.disposition().final_sequence() == s.sequence && c.has_signature() == c.has_chunk_sha256() &&
           (!c.has_signature() || (c.signature().size() == w::Signature{}.size() && c.chunk_sha256().size() == w::Digest{}.size()));
}
} // namespace harness::session_detail

namespace harness {
struct QuicSession::PeerState {
    using WireStream = session_detail::WireStream;
    using Pending = session_detail::Pending;
    using Queued = session_detail::Queued;
    using PingBucket = session_detail::PingBucket;
    using ProbeQueue = session_detail::ProbeQueue;

    quic_transport::Connection connection;
    QuicSession &session;

    PeerState(QuicSession &owner, quic_transport::Transport &transport, Peer id)
        : connection(transport, id), session(owner), mutations(&transport.memory()), settlements(&transport.memory()),
          identity(&transport.memory())
    { connection.protocol = this; }

    static PeerState &of(const quic_transport::Connection &peer) { return *static_cast<PeerState *>(peer.protocol); }

    enum class Phase { negotiation, hello, welcome, authorized };
    Phase phase = Phase::negotiation;
    bool suspended = false, control_turn = true;
    unsigned long_lived = 0, data_cursor = 1, preview_cursor = 1;
    std::array<std::uint64_t, 2> notice_ready{};
    std::uint64_t deadline_ready = 0, preview_ready = 0, welcome_end = 0;
    std::size_t parked_bytes = 0, parked_count = 0;
    wire::Id hello_id{};
    std::pmr::vector<Pending> mutations, settlements;
    relmoor::wire::ControlReply refusal_reply;
    ProbeQueue reliable_probes, datagram_probes;
    struct Pong { std::array<char, 16> bytes; MonoTime deadline; };
    std::array<Pong, session_detail::max_pings> pongs;
    unsigned pong_head = 0, pong_count = 0;
    PingBucket reliable_bucket, datagram_bucket;
    struct Incoming { std::array<char, wire::max_datagram> bytes; std::size_t size; };
    // Reclaim borrowed packets only at the start of the next pump.
    std::array<Incoming, 16> previews;
    std::size_t preview_begin = 0, preview_read = 0, preview_end = 0;
    std::array<std::optional<WireStream>, quic_transport::stream_slots> wire;
    wire::validation::Negotiated identity;

    std::size_t bulk_room() const noexcept { return session_detail::remaining(session_detail::bulk_bytes, connection.output[1].bytes); }
    std::size_t bulk_slots() const noexcept { return session_detail::remaining(session_detail::bulk_records, connection.output[1].records); }
    bool native_datagrams() const noexcept { return session.transport_.datagrams(connection); }
    void datagram_authority() noexcept {
        connection.datagram_authorized = authorized() && native_datagrams() && (identity.capabilities() & wire::cap_datagram);
    }
    bool authorized(unsigned roles = 0) const noexcept {
        return !connection.down && phase == Phase::authorized && !suspended && (!roles || (identity.roles() & roles));
    }
    bool within_negotiation() const noexcept { return monotonic_now() - connection.started < session_detail::negotiation; }
    WireStream &state(unsigned index) {
        auto &s = wire[index];
        return s ? *s : s.emplace(connection.owner.memory());
    }
    void mark_notice(unsigned index, unsigned band) noexcept {
        const auto bit = std::uint64_t{1} << index;
        const auto &s = wire[index];
        if (s && (s->queued() || s->refusal || s->close.any_notice()))
            notice_ready[band] |= bit;
        else notice_ready[band] &= ~bit;
    }
    void deadline(unsigned index, WireStream &st, MonoTime until) noexcept {
        st.deadline = until;
        const auto bit = std::uint64_t{1} << index;
        if (until == quic_transport::never) deadline_ready &= ~bit;
        else deadline_ready |= bit;
    }
    auto find_pending(std::pmr::vector<Pending> &v, std::string_view id) noexcept {
        const auto found = std::find_if(v.begin(), v.end(), [&](const Pending &p) { return wire::validation::bytes(p.id) == id; });
#ifdef HARNESS_TRANSPORT_METRICS
        ++session.request_probes_[found == v.end() ? v.size() : static_cast<std::size_t>(found - v.begin()) + 1];
#endif
        return found;
    }
    static void erase(std::pmr::vector<Pending> &v, std::pmr::vector<Pending>::iterator at) noexcept {
        if (at != v.end() - 1) *at = std::move(v.back());
        v.pop_back();
    }

    bool expect(const relmoor::wire::ControlRequest &r, StreamId sid, bool retry);
    bool expect_settlement(const relmoor::wire::ToolCompletion &c, StreamId sid, const wire::Attempt &attempt);
    bool response(StreamId sid, const relmoor::wire::ControlReply &m, bool remove);

    bool room(const quic_transport::Stream &s, std::size_t size) noexcept;
    template<class Write>
    std::optional<std::uint64_t> send_body(quic_transport::Stream &s, std::size_t body, Write write,
                                           bool fin, quic_transport::Priority priority) {
        const auto size = session_detail::framed_size(body);
        if (!size || !room(s, size)) return {};
        auto frame = session_detail::frame_body(connection.owner.memory(), body, write);
        if (!frame) return {};
        session.transport_.queue(connection, s, std::move(*frame), fin, priority);
        return s.end;
    }
    template<class Message>
    auto typed_frame(const Message &m, const google::protobuf::MessageLite &child, std::size_t body,
                     std::string_view preface = {}) {
        return session_detail::frame_body(connection.owner.memory(), body, [&](std::span<char> out) noexcept {
            out[0] = static_cast<char>(m.body_case());
            std::memcpy(out.data() + 1, m.request_id().data(), session_detail::typed_header - 1);
            return session_detail::serialize(child, out.subspan(session_detail::typed_header));
        }, preface);
    }
    std::optional<std::uint64_t> send_reply(quic_transport::Stream &s, const relmoor::wire::ControlReply &r,
                                            bool fin, quic_transport::Priority priority);
    std::optional<std::uint64_t> send_control_failure(quic_transport::Stream &s, const relmoor::wire::ControlReply &r);
    std::optional<std::uint64_t> send_child(quic_transport::Stream &s, unsigned char opcode,
                                            const google::protobuf::MessageLite &child, bool fin);

    void clear_preview(quic_transport::Stream &s, WireStream &st) noexcept;
    void retire_command(const Queued &q) noexcept {
        if (q.command) { --parked_count; parked_bytes -= q.charge; }
    }
    void discard_ready(quic_transport::Stream &s, WireStream &st) noexcept;
    void abandon(quic_transport::Stream &s, WireStream &st) noexcept;
    void abort(quic_transport::Stream &s, WireStream &st, wire::Code why) noexcept;
    bool try_refusal(quic_transport::Stream &s, WireStream &st);
    void datagram_in(std::span<const char> payload) noexcept;
    void expire_pongs(MonoTime now) noexcept;
    std::span<const char> peek_datagram(quic_transport::Priority priority, MonoTime now) noexcept;
    void consume_datagram(quic_transport::Priority priority) noexcept;

    const char *record(quic_transport::Stream &s, WireStream &st, std::size_t charge, bool &queued);
    quic_transport::Connection::Read read(quic_transport::StreamAddress address, std::span<const char> &in,
                                          quic_transport::Credit &used);
    quic_transport::Connection::End end(quic_transport::StreamAddress a) noexcept;
};
} // namespace harness
