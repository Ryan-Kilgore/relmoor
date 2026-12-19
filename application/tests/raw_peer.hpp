#pragma once

#include "quic/transport.hpp"
#include <poll.h>

#include <cerrno>
#include <map>
#include <stdexcept>
#include <utility>

namespace raw_fixture {
using namespace harness;
namespace qt = quic_transport;
inline void require(bool ok, const char *message) { if (!ok) throw std::runtime_error(message); }

inline constexpr std::string_view control_preface("\0HL\x01", 4);
// Do not use the production length/opcode encoder to construct negative inputs.
inline std::string frame(std::string_view body) {
    const auto n = body.size();
    std::string out{char(n >> 24), char(n >> 16), char(n >> 8), char(n)};
    out.append(body);
    return out;
}
inline std::string typed(unsigned opcode, std::string_view request, std::string_view child) {
    std::string body(1, static_cast<char>(opcode));
    body.append(request).append(child);
    return frame(body);
}
inline std::string probe(std::uint64_t nonce, bool pong = false, bool datagram = false) {
    std::string body(datagram ? 16 : 9, '\0');
    body.front() = datagram ? (pong ? 2 : 1) : (pong ? 10 : 13);
    for (unsigned i = 0; i < 8; ++i) body[body.size() - 1 - i] = static_cast<char>(nonce >> (8 * i));
    return datagram ? body : frame(body);
}

template<class Wire>
struct Endpoint {
    Reactor reactor;
    Wire wire;
    template<class... Args>
    explicit Endpoint(Args &&...args) : wire(reactor, std::forward<Args>(args)...) {
        require(reactor.initialize() == 0, "initialize reactor");
    }
    void step() {
        reactor.reap(&wire, [](void *opaque, const Reactor::Completion &c) { static_cast<Wire *>(opaque)->complete(c); });
        wire.pump(monotonic_now());
        reactor.flush();
        require(!reactor.failure(), "drive reactor");
    }
};

template<class A, class B, class Test>
void until(A &a, B &b, Test &&test, const char *why, MonoTime timeout = 3 * NGTCP2_SECONDS) {
    const auto deadline = monotonic_now() + timeout;
    while (!test()) {
        require(monotonic_now() < deadline, why);
        a.step();
        b.step();
        pollfd fds[]{{a.reactor.event_fd(), POLLIN, 0}, {b.reactor.event_fd(), POLLIN, 0}};
        require(poll(fds, 2, 1) >= 0 || errno == EINTR, "poll fixture reactors");
    }
}

class RawDial final : public qt::Transport {
    struct Capture {
        std::map<std::int64_t, std::string> incoming;
        std::int64_t held = -1;
    } capture_;
    static constexpr qt::Callbacks observe_{
        .room = [](void *) { return true; },
        .create = [](void *owner_state, qt::Transport &owner, qt::PeerId id) {
            auto p = qt::OwnedPeer(std::pmr::polymorphic_allocator<qt::Connection>(&owner.memory()).new_object<qt::Connection>(owner, id));
            p->protocol = owner_state;
            return p;
        },
        .destroy = [](qt::Connection &p) noexcept {
            std::pmr::polymorphic_allocator<qt::Connection>(&p.owner.memory()).delete_object(&p);
        },
        .connected = [](qt::Connection &) {},
        .disconnected = [](qt::Connection &, const char *) {},
        .read = [](qt::Connection &p, qt::StreamAddress a, std::span<const char> &bytes, qt::Credit &) -> qt::Connection::Read {
            auto &state = *static_cast<Capture *>(p.protocol);
            if (state.held == a.id) return {0, nullptr};
            state.incoming[a.id].append(bytes.data(), bytes.size());
            const auto n = bytes.size();
            bytes = {};
            return {n, nullptr};
        },
        .waiting = [](const qt::Connection &p, unsigned slot) noexcept {
            return p.streams[slot]->id == static_cast<const Capture *>(p.protocol)->held;
        },
        .idle = [](const qt::Connection &, unsigned) noexcept { return true; },
        .finish = [](qt::Connection &, qt::StreamAddress) noexcept -> qt::Connection::End { return {false, nullptr}; },
        .reset = [](qt::Connection &, qt::StreamAddress, std::uint64_t) noexcept -> const char * { return nullptr; },
        .closed = [](qt::Connection &, qt::StreamAddress, std::optional<std::uint64_t>) noexcept -> const char * { return nullptr; },
        .write_stopped = [](qt::Connection &, qt::StreamAddress) noexcept -> const char * { return nullptr; },
        .discard = [](qt::Connection &, qt::StreamAddress, qt::Credit &) noexcept {},
        .retire = [](qt::Connection &, unsigned) noexcept {},
    };
    qt::Connection *association() noexcept {
        for (auto &p : associations()) if (p && p->connected && !p->down) return p.get();
        return nullptr;
    }
    static qt::Config pipe(bool datagrams, Capture *observe) {
        return {.alpn = "harness", .peer_bidi = 3, .replenish_peer_bidi = true,
                .peer_uni = 0, .local_bidi = 48, .local_uni = 1,
                .callbacks = observe ? &observe_ : nullptr, .context = observe, .datagrams = datagrams};
    }
public:
    explicit RawDial(Reactor &r, bool datagrams = false, bool observe = false)
        : Transport(r, false, pipe(datagrams, observe ? &capture_ : nullptr)) {}
    std::optional<std::string> take_record(std::int64_t sid) {
        const auto it = capture_.incoming.find(sid);
        if (it == capture_.incoming.end() || it->second.size() < 4) return {};
        auto &bytes = it->second;
        std::size_t length = 0;
        for (unsigned i = 0; i < 4; ++i) length = length * 256 + static_cast<unsigned char>(bytes[i]);
        if (bytes.size() - 4 < length) return {};
        auto body = bytes.substr(4, length);
        bytes.erase(0, 4 + length);
        if (bytes.empty()) capture_.incoming.erase(it);
        return body;
    }
    void hold(std::int64_t sid) { capture_.held = sid; }
    void release() {
        auto &p = *association();
        p.resume[qt::Connection::band_of(capture_.held)] = true;
        capture_.held = -1;
    }
    std::size_t retained(std::int64_t sid) noexcept {
        auto *p = association();
        if (auto *s = p ? p->find(sid) : nullptr) return s->retained_size();
        return 0;
    }
    bool stop(std::int64_t sid) {
        auto &p = *association();
        auto *s = p.find(sid);
        return s && stop_read(p, *s, 0x10);
    }
    bool connected() const noexcept {
        for (const auto &p : associations()) if (p && p->connected && !p->down) return true;
        return false;
    }
    bool exporter(const std::array<std::uint8_t, 16> &binding, std::array<std::uint8_t, 32> &out) noexcept {
        auto *p = association();
        return p && p->tls.exporter("EXPORTER-Core3-v2-Pairing", binding, out);
    }
    void emit_bytes(std::string body) {
        auto &peer = *association();
        auto *stream = peer.find(0);
        if (!stream) stream = open(peer, Direction::bidi);
        require(stream && stream->id == 0, "raw control stream");
        queue(peer, *stream, std::pmr::string(body, &memory()), false);
    }
    std::int64_t open_bytes(std::string_view bytes, bool fin, Direction direction = Direction::bidi) {
        auto &p = *association();
        auto *s = open(p, direction);
        if (!s) return -1;
        queue(p, *s, std::pmr::string(bytes, &memory()), fin);
        return s->id;
    }
    bool tool_started(std::int64_t sid, std::uint64_t end) noexcept {
        auto *p = association();
        auto *s = p ? p->find(sid) : nullptr;
        return s && s->received >= end && !s->received_fin;
    }
    void write(std::int64_t sid, std::string_view bytes, bool fin = false) {
        auto &p = *association();
        auto *s = p.find(sid);
        require(s, "write known raw bidirectional stream");
        queue(p, *s, std::pmr::string(bytes, &memory()), fin);
    }
    unsigned bidi_credit() noexcept {
        auto *p = association();
        return p ? credit(*p, Direction::bidi) : 0;
    }
    bool acknowledged(std::int64_t sid, std::uint64_t end) noexcept {
        auto *p = association();
        auto *s = p ? p->find(sid) : nullptr;
        return s && s->acked >= end;
    }
    bool abort_reverse(std::int64_t sid) {
        auto *p = association();
        auto *s = p ? p->find(sid) : nullptr;
        return s && reset_write(*p, *s, 0x11);
    }
};
} // namespace raw_fixture
