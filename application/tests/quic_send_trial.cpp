#include "quic/transport.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <memory_resource>
#include <stdexcept>
#include <time.h>
#include <vector>
#include <utility>

namespace {
struct DatagramAttempt {
    const char *data;
    const harness::quic_transport::Stream &reliable;
    unsigned calls = 0;
    bool reliable_first = false;
};
DatagramAttempt *inject = nullptr; // Owner-thread fixture; armed only for one specific payload.
unsigned watched_kind, watched_writes;
bool reject_first;
}

void quic_watch_datagram(unsigned kind, bool refuse) {
    watched_kind = kind;
    watched_writes = 0;
    reject_first = refuse;
}

unsigned quic_finish_datagram_watch() {
    watched_kind = 0;
    return watched_writes;
}

extern "C" decltype(ngtcp2_conn_write_datagram_versioned) __real_ngtcp2_conn_write_datagram_versioned;
extern "C" decltype(ngtcp2_conn_write_datagram_versioned) __wrap_ngtcp2_conn_write_datagram_versioned;
extern "C" ngtcp2_ssize __wrap_ngtcp2_conn_write_datagram_versioned(
    ngtcp2_conn *conn, ngtcp2_path *path, int version, ngtcp2_pkt_info *pi, uint8_t *dest, size_t destlen,
    int *accepted, uint32_t flags, uint64_t id, const uint8_t *data, size_t datalen, ngtcp2_tstamp now) {
    if (watched_kind && datalen && data[0] == watched_kind) {
        ++watched_writes;
        if (reject_first && watched_writes == 1) { *accepted = 0; return 0; }
    }
    if (inject && data == reinterpret_cast<const uint8_t *>(inject->data)) {
        if (++inject->calls == 1) { *accepted = 0; return 0; }
        if (inject->calls == 2) inject->reliable_first = !inject->reliable.tx_pending;
    }
    return __real_ngtcp2_conn_write_datagram_versioned(conn, path, version, pi, dest, destlen, accepted, flags, id, data, datalen, now);
}

namespace {
using namespace harness;
namespace qt = quic_transport;
using Clock = std::chrono::steady_clock;

void require(bool ok, const char *message) { if (!ok) throw std::runtime_error(message); }

struct CountingMemory final : std::pmr::memory_resource {
    std::size_t allocations = 0, live = 0, high = 0;
    void *do_allocate(std::size_t n, std::size_t alignment) override {
        void *p = std::pmr::new_delete_resource()->allocate(n, alignment);
        ++allocations; live += n; high = std::max(high, live); return p;
    }
    void do_deallocate(void *p, std::size_t n, std::size_t alignment) override {
        live -= n; std::pmr::new_delete_resource()->deallocate(p, n, alignment);
    }
    bool do_is_equal(const std::pmr::memory_resource &other) const noexcept override { return this == &other; }
};

struct Stats {
    std::uint64_t bulk = 0, control = 0;
    std::vector<std::uint64_t> latencies;
    bool bad = false;
    std::span<const char> outbound;
    qt::Priority datagram_class = qt::Priority::critical;
    bool hold_control = false, hold_bulk = false, allow_stop = false;
    unsigned fins = 0;
    std::uint64_t bulk_at_datagram = 0, stop_generation = 0;
    std::array<char, qt::datagram_capacity> inbound;
    std::size_t datagrams = 0, inbound_size = 0;
};
struct Peer {
    qt::Connection connection;
    Stats *stats;
    std::uint64_t offset = 0;
    std::array<char, 16> probe{};
    std::size_t probe_size = 0;
    Peer(qt::Transport &t, qt::PeerId id, Stats *s) : connection(t, id), stats(s) {}
};
Peer &state(qt::Connection &c) { return *static_cast<Peer *>(c.protocol); }
const qt::Callbacks callbacks{
    .room = [](void *) { return true; },
    .create = [](void *ctx, qt::Transport &t, qt::PeerId id) {
        auto *p = std::pmr::polymorphic_allocator<Peer>(&t.memory()).new_object<Peer>(t, id, static_cast<Stats *>(ctx));
        p->connection.protocol = p;
        return qt::OwnedPeer(&p->connection);
    },
    .destroy = [](qt::Connection &c) noexcept { auto *p = &state(c); std::pmr::polymorphic_allocator<Peer>(&c.owner.memory()).delete_object(p); },
    .connected = [](qt::Connection &) {},
    .disconnected = [](qt::Connection &c, const char *) { state(c).stats->bad = true; },
    .read = [](qt::Connection &c, qt::StreamAddress a, std::span<const char> &input, qt::Credit &) -> qt::Connection::Read {
        auto &p = state(c); const auto n = input.size();
        if (a.id == 0 ? p.stats->hold_control : p.stats->hold_bulk) return {0, nullptr};
        if (a.id == 0) {
            for (char b : input) {
                p.probe[p.probe_size++] = b;
                if (p.probe_size == p.probe.size()) {
                    std::uint64_t sent, check;
                    std::memcpy(&sent, p.probe.data(), 8); std::memcpy(&check, p.probe.data() + 8, 8);
                    if (check != ~sent || monotonic_now() < sent) p.stats->bad = true;
                    else p.stats->latencies.push_back(monotonic_now() - sent);
                    ++p.stats->control; p.probe_size = 0;
                }
            }
        } else if (a.id == 4) {
            for (char b : input) {
                if (static_cast<unsigned char>(b) != static_cast<unsigned char>(p.offset % 251)) p.stats->bad = true;
                ++p.offset;
            }
            p.stats->bulk += n;
        } else p.stats->bad = true;
        input = {}; return {n, nullptr};
    },
    .waiting = [](const qt::Connection &, unsigned) noexcept { return false; },
    .idle = [](const qt::Connection &, unsigned) noexcept { return true; },
    .finish = [](qt::Connection &c, qt::StreamAddress) noexcept -> qt::Connection::End {
        ++state(c).stats->fins;
        return {false, nullptr};
    },
    .reset = [](qt::Connection &, qt::StreamAddress, std::uint64_t) noexcept -> const char * { return "unexpected reset"; },
    .closed = [](qt::Connection &, qt::StreamAddress, std::optional<std::uint64_t>) noexcept -> const char * { return nullptr; },
    .write_stopped = [](qt::Connection &c, qt::StreamAddress a) noexcept -> const char * {
        auto &stats = *state(c).stats;
        if (!stats.allow_stop || a.id != 4 || stats.stop_generation) return "unexpected stop";
        stats.stop_generation = c.rx_generation;
        return nullptr;
    },
    .discard = [](qt::Connection &, qt::StreamAddress, qt::Credit &) noexcept {},
    .retire = [](qt::Connection &, unsigned) noexcept {},
    .read_datagram = [](qt::Connection &c, std::span<const char> bytes) noexcept {
        auto &stats = *state(c).stats;
        std::memcpy(stats.inbound.data(), bytes.data(), bytes.size());
        stats.inbound_size = bytes.size();
        stats.bulk_at_datagram = stats.bulk;
        ++stats.datagrams;
    },
    .peek_datagram = [](qt::Connection &c, qt::Priority p, MonoTime) noexcept {
        const auto &stats = *state(c).stats;
        return p == stats.datagram_class ? stats.outbound : std::span<const char>{};
    },
    .consume_datagram = [](qt::Connection &c, qt::Priority p) noexcept {
        state(c).stats->outbound = {};
        c.scheduler.datagram_ready &= ~qt::priority_bit(p);
    },
};

void enqueue(qt::Connection &p, qt::Stream &s, std::span<const char> bytes,
             std::optional<qt::Priority> priority = {}, bool fin = false) {
    qt::Transport::queue(p, s, std::pmr::string(bytes.data(), bytes.size(), &p.owner.memory()), fin, priority);
}
void offer_datagram(qt::Connection &p, std::span<const char> bytes, qt::Priority priority = qt::Priority::critical) {
    auto &stats = *state(p).stats;
    require(stats.outbound.empty(), "fixture DATAGRAM overwrite");
    stats.datagram_class = priority;
    stats.outbound = bytes;
    p.scheduler.datagram_ready |= qt::priority_bit(priority);
}
std::array<char, 16> control_probe() {
    const auto t = monotonic_now(), inverse = ~t;
    std::array<char, 16> bytes;
    std::memcpy(bytes.data(), &t, 8);
    std::memcpy(bytes.data() + 8, &inverse, 8);
    return bytes;
}

struct Endpoint {
    Reactor reactor;
    qt::Transport wire;
    Endpoint(bool server, Stats &stats, CountingMemory &memory, bool datagrams = false, qt::ReceiveWindows windows = {})
        : wire(reactor, server, qt::Config{.alpn = "harness", .peer_bidi = 2, .replenish_peer_bidi = true,
              .peer_uni = 0, .local_bidi = 2, .local_uni = 0, .active = 4, .callbacks = &callbacks,
              .context = &stats, .memory = &memory, .receive_windows = windows, .datagrams = datagrams}) {
        require(reactor.initialize() == 0, "trial reactor initialization");
    }
    void step() {
        reactor.reap(&wire, [](void *p, const Reactor::Completion &c) { static_cast<qt::Transport *>(p)->complete(c); });
        wire.pump(monotonic_now()); reactor.flush(); require(!reactor.failure(), "trial reactor failure");
    }
};
qt::Connection *connected(Endpoint &e) {
    for (auto &p : e.wire.associations()) if (p && p->connected && !p->down) return p.get();
    return nullptr;
}

void datagram_cut(const char *cert, const char *key, const char *ca, bool enabled) {
    CountingMemory memory;
    Stats incoming, outgoing;
    Endpoint server(true, outgoing, memory, true), client(false, incoming, memory, enabled);
    std::string error;
    require(server.wire.listen("127.0.0.1", 0, cert, key, error), "datagram trial listen");
    require(client.wire.connect("127.0.0.1", server.wire.port(), ca, error), "datagram trial connect");
    const auto drive = [&](auto done, const char *why) {
        const auto deadline = Clock::now() + std::chrono::seconds(3);
        while (!done()) {
            require(!incoming.bad && !outgoing.bad && Clock::now() < deadline, why);
            client.step();
            server.step();
        }
    };
    drive([&] { return connected(client) && connected(server); }, "datagram trial handshake");
    auto &tx = *connected(server), &rx = *connected(client);
    require(server.wire.datagrams(tx) == enabled && client.wire.datagrams(rx) == enabled,
            "datagram negotiated its parameter unilaterally");
    if (!enabled) return;
    std::array<char, qt::datagram_capacity + 1> bytes;
    bytes.fill('a');
    const auto valid = std::span(bytes).first(qt::datagram_capacity);
    tx.datagram_authorized = true;
    offer_datagram(tx, valid);
    drive([&] { return outgoing.outbound.empty() && client.wire.metrics().datagrams_received != 0; },
          "pre-auth UDP not drained");
    require(!incoming.datagrams, "native datagram crossed the application authentication boundary");
    rx.datagram_authorized = true;
    offer_datagram(tx, bytes);
    drive([&] { return outgoing.outbound.empty(); }, "oversized native datagram did not drop");
    require(!incoming.datagrams, "oversized native datagram was delivered");
    bytes.fill('b');
    offer_datagram(tx, valid);
    drive([&] { return incoming.datagrams != 0; }, "native maximum datagram did not deliver");
    require(incoming.datagrams == 1 && incoming.inbound_size == valid.size() &&
            std::equal(valid.begin(), valid.end(), incoming.inbound.begin()), "native datagram bytes changed");
    std::puts("PASS: negotiated authenticated DATAGRAM, 1024-byte payload and 1025-byte drop");
}

struct LaneFixture {
    CountingMemory memory;
    Stats received, sent;
    Endpoint server, client;
    qt::Connection *tx = nullptr, *rx = nullptr;
    qt::Stream *control = nullptr, *bulk = nullptr;

    LaneFixture(const char *cert, const char *key, const char *ca, qt::ReceiveWindows windows = {})
        : server(true, sent, memory, true), client(false, received, memory, true, windows) {
        std::string error;
        require(server.wire.listen("127.0.0.1", 0, cert, key, error) &&
                client.wire.connect("127.0.0.1", server.wire.port(), ca, error), "lane send fixture listen/connect");
        drive([&] { tx = connected(server); rx = connected(client); return tx && rx; }, "lane send fixture handshake");
        auto *c = client.wire.open(*rx, qt::Transport::Direction::bidi);
        auto *b = client.wire.open(*rx, qt::Transport::Direction::bidi);
        require(c && b && c->id == 0 && b->id == 4, "lane send fixture stream admission");
        enqueue(*rx, *c, control_probe());
        enqueue(*rx, *b, std::span<const char>("\0", 1));
        drive([&] { return c->acked == c->end && b->acked == b->end && !server.wire.writing(); },
              "lane send fixture opener ACK and send lease drain");
        control = tx->find(0);
        bulk = tx->find(4);
        require(control && bulk && sent.control == 1 && sent.bulk == 1, "lane send fixture binding");
        tx->datagram_authorized = rx->datagram_authorized = true;
    }
    template<class Done>
    void drive(Done done, const char *why) {
        const auto limit = Clock::now() + std::chrono::seconds(3);
        while (!done()) {
            require(!received.bad && !sent.bad && Clock::now() < limit, why);
            server.step();
            client.step();
        }
        require(!received.bad && !sent.bad, why);
    }
    template<std::size_t N>
    std::array<IoToken, N> hold_normal() {
        std::array<IoToken, N> tokens;
        for (auto &token : tokens) {
            token = server.reactor.reserve_send(false).token;
            require(token != 0, "normal send reserve fixture saturated too early");
        }
        return tokens;
    }
    void release(std::span<const IoToken> tokens) { for (auto token : tokens) server.reactor.cancel(token); }
    void select(qt::Priority priority, unsigned budget) { tx->scheduler.service_class = unsigned(priority); tx->scheduler.service_left = budget; }
    void queue_bulk(std::size_t n, qt::Priority priority, bool fin = false) {
        std::pmr::string bytes(&memory);
        bytes.resize_and_overwrite(n, [&](char *out, std::size_t size) {
            for (std::size_t i = 0; i < size; ++i) out[i] = char((bulk->end + i) % 251);
            return size;
        });
        qt::Transport::queue(*tx, *bulk, std::move(bytes), fin, priority);
    }
};

void critical_lease_and_preview(const char *cert, const char *key, const char *ca) {
    using enum qt::Priority;
    LaneFixture f(cert, key, ca);
    const auto held = f.hold_normal<28>();
    const auto bytes = std::span<const char>("probe", 5);
    f.queue_bulk(731, replay);
    enqueue(*f.tx, *f.control, control_probe());
    f.select(replay, 1);
    offer_datagram(*f.tx, bytes);
    f.drive([&] { return f.received.control == 1 && f.received.datagrams == 1; }, "critical lease must carry Control and probe");
    require(f.bulk->tx_pending == 731 && !f.received.bulk &&
            f.tx->scheduler.service_class == unsigned(replay) && f.tx->scheduler.service_left == 1,
            "reserve fallback used a bulk lease or spent the bulk budget");
    require(f.received.inbound_size == bytes.size() && std::equal(bytes.begin(), bytes.end(), f.received.inbound.begin()),
            "critical DATAGRAM bytes changed on reserve fallback");
    f.release(held);
    f.drive([&] { return f.bulk->acked == f.bulk->end && f.control->acked == f.control->end; }, "bulk resumes after reserve release");
    require(f.received.bulk == 731, "bulk bytes after reserve release");

    const auto preview = std::span<const char>("preview", 7);
    f.queue_bulk(71, rpc);
    offer_datagram(*f.tx, preview, rpc);
    f.select(rpc, 2);
    DatagramAttempt attempt{preview.data(), *f.bulk};
    inject = &attempt;
    f.drive([&] { return f.received.datagrams == 2 && f.bulk->acked == f.bulk->end; }, "refused Preview must not stall reliable RPC");
    inject = nullptr;
    require(attempt.calls >= 2 && attempt.reliable_first && f.received.bulk == 802 && f.received.bulk_at_datagram == 802 &&
            f.received.inbound_size == preview.size() && std::equal(preview.begin(), preview.end(), f.received.inbound.begin()),
            "native zero-byte refusal lost Preview or ran it before reliable bytes");
}

std::pair<std::uint64_t, std::uint64_t> fifo_packets(const char *cert, const char *key, const char *ca, bool mixed) {
    using enum qt::Priority;
    LaneFixture f(cert, key, ca);
    const auto held = f.hold_normal<27>();
    const auto before = f.server.reactor.metrics();
    f.queue_bulk(797, replay);
    f.queue_bulk(911, replay);
    f.drive([&] { return f.bulk->frame_offset != 0; }, "send a partial initial frame with one available normal lease");
    require(f.bulk->tx_pending && f.bulk->frame_offset < 911, "FIFO cut needs a partially submitted frame");
    for (unsigned i = 0; i < 32; ++i) f.queue_bulk(293 + i, mixed && (i & 1) ? live : replay, i == 31);
    f.release(held);
    f.drive([&] { return f.received.fins == 1 && f.bulk->acked == f.bulk->end; }, "mixed FIFO terminal FIN and ACK");
    require(f.received.bulk == f.bulk->end && !f.bulk->tx_pending && !f.bulk->sending &&
            !f.tx->output[1].bytes, "FIFO cut changed bytes or stranded unacknowledged frames");
    const auto &after = f.server.reactor.metrics();
    return {after.send_packets - before.send_packets, after.send_sqes - before.send_sqes};
}

void flow_generation(const char *cert, const char *key, const char *ca) {
    using enum qt::Priority;
    LaneFixture f(cert, key, ca, {.initial_bidi = 64, .initial_connection = 96});
    f.received.hold_control = f.received.hold_bulk = true;
    for (unsigned i = 0; i < 6; ++i) enqueue(*f.tx, *f.control, control_probe());
    f.queue_bulk(128, replay);
    f.select(critical, 8);
    f.drive([&] {
        return f.control->write_blocked_generation == f.tx->rx_generation &&
            f.bulk->write_blocked_generation == f.tx->rx_generation &&
            !ngtcp2_conn_get_max_data_left(f.tx->conn);
    }, "native MAX_DATA blocks ready siblings");
    require(!ngtcp2_conn_get_max_stream_data_left(f.tx->conn, 0), "control did not exhaust its per-stream credit");
    f.received.hold_control = f.received.hold_bulk = false;
    f.rx->resume = {true, true};
    f.drive([&] { return f.control->acked == f.control->end && f.bulk->acked == f.bulk->end; }, "MAX_DATA/MAX_STREAM_DATA resume siblings");
    require(f.received.control == 6 && f.received.bulk == 128, "flow-credit recovery altered bytes");

    f.received.hold_bulk = true;
    f.queue_bulk(128, replay);
    f.drive([&] {
        return f.bulk->write_blocked_generation == f.tx->rx_generation &&
            !ngtcp2_conn_get_max_stream_data_left(f.tx->conn, 4) &&
            f.bulk->acked == f.bulk->end - f.bulk->tx_pending;
    }, "observe stream flow block even after all submitted data is ACKed");
    f.sent.allow_stop = true;
    const auto blocked = f.tx->rx_generation;
    require(f.client.wire.stop_read(*f.rx, *f.rx->find(4), 0x10), "queue STOP on blocked data lane");
    f.client.step();
    // Do not pump the sender until the first post-STOP ingress has arrived.
    const auto deadline = Clock::now() + std::chrono::seconds(3);
    while (f.tx->rx_generation == blocked) {
        require(Clock::now() < deadline, "blocked writer did not receive STOP packet");
        f.client.step();
        f.server.reactor.reap(&f.server.wire, [](void *p, const Reactor::Completion &c) {
            static_cast<qt::Transport *>(p)->complete(c);
        });
    }
    f.server.wire.pump(monotonic_now());
    require(f.sent.stop_generation == f.tx->rx_generation && f.bulk->send_aborted,
            "STOP missed first eligible ingress generation");
}

template<std::size_t N>
std::size_t probe_p95(const std::array<std::uint64_t, N> &before, const std::array<std::uint64_t, N> &after) {
    std::uint64_t total = 0;
    for (std::size_t i = 0; i < N; ++i) total += after[i] - before[i];
    auto rank = (95 * total + 99) / 100;
    for (std::size_t i = 0; i < N; ++i) {
        const auto n = after[i] - before[i];
        if (n >= rank) return i;
        rank -= n;
    }
    return 0;
}
std::uint64_t cpu_ns() { timespec t{}; require(clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t) == 0, "trial CPU clock"); return std::uint64_t(t.tv_sec) * 1000000000 + t.tv_nsec; }

void run(unsigned count, const char *cert, const char *key, const char *ca) {
    CountingMemory memory; Stats stats;
    Endpoint server(true, stats, memory);
    std::string error;
    require(server.wire.listen("127.0.0.1", 0, cert, key, error), "trial listen");
    std::vector<std::unique_ptr<Endpoint>> clients;
    for (unsigned i = 0; i < count; ++i) {
        clients.push_back(std::make_unique<Endpoint>(false, stats, memory));
        require(clients.back()->wire.connect("127.0.0.1", server.wire.port(), ca, error), "trial connect");
    }
    auto step = [&] { server.step(); for (auto &c : clients) c->step(); require(!stats.bad, "trial data or connection failure"); };
    auto deadline = Clock::now() + std::chrono::seconds(10);
    while (!std::all_of(clients.begin(), clients.end(), [](auto &c) { return connected(*c); })) {
        require(Clock::now() < deadline, "trial handshake timeout"); step();
    }
    struct Sender { qt::Connection *p; qt::Stream *control, *bulk; std::uint64_t offset = 0, probes = 0; };
    // Establish client-opened stream 0 and stream 4, then measure all data
    // leaving one server socket. Separate dialer sockets would hide GSO.
    for (auto &c : clients) {
        auto *p = connected(*c); auto *control = c->wire.open(*p, qt::Transport::Direction::bidi);
        auto *bulk = c->wire.open(*p, qt::Transport::Direction::bidi);
        require(control && bulk && control->id == 0 && bulk->id == 4, "trial stream admission");
        const auto t = monotonic_now(), check = ~t;
        std::array<char, 16> intro;
        std::memcpy(intro.data(), &t, 8);
        std::memcpy(intro.data() + 8, &check, 8);
        enqueue(*p, *control, intro);
        enqueue(*p, *bulk, std::span<const char>("\0", 1));
    }
    deadline = Clock::now() + std::chrono::seconds(10);
    while (stats.bulk != count || stats.control != count) {
        require(Clock::now() < deadline, "trial stream opener timeout");
        step();
    }
    std::vector<Sender> senders;
    for (const auto &p : server.wire.associations()) if (p && p->connected && !p->down) {
        auto *control = p->find(0), *bulk = p->find(4);
        require(control && bulk, "trial server stream binding");
        senders.push_back({p.get(), control, bulk});
    }
    require(senders.size() == count, "trial server peer count");
    stats.bulk = stats.control = 0;
    std::array<char, 16390> payload{};
    unsigned samples = 5;
    if (const char *env = std::getenv("HARNESS_SEND_TRIAL_SAMPLES")) { unsigned n = std::strtoul(env, nullptr, 10); if (n >= 1 && n <= 5) samples = n; }
    for (unsigned sample = 0; sample <= samples; ++sample) {
        const auto start = Clock::now(), stop = start + std::chrono::seconds(1);
        auto next_probe = start; const auto cpu = cpu_ns(); const auto alloc = memory.allocations;
        const auto delivered = stats.bulk; const auto controls = stats.control;
        stats.latencies.clear(); memory.high = memory.live;
        const auto tx_start = server.reactor.metrics();
        const auto wire_start = server.wire.metrics();
        while (Clock::now() < stop) {
            auto now = Clock::now();
            for (auto &s : senders) {
                if (qt::Transport::band_room(*s.p, s.bulk->band, payload.size()) &&
                    qt::Transport::stream_room(*s.bulk, payload.size()) && s.p->output[s.bulk->band].bytes < 128 * 1024) {
                    for (std::size_t i = 0; i < payload.size(); ++i) payload[i] = char((s.offset + i) % 251);
                    enqueue(*s.p, *s.bulk, payload);
                    s.offset += payload.size();
                }
                if (now >= next_probe && qt::Transport::band_room(*s.p, s.control->band, 16) && qt::Transport::stream_room(*s.control, 16)) {
                    std::array<char, 16> probe; auto t = monotonic_now(), inverse = ~t;
                    std::memcpy(probe.data(), &t, 8); std::memcpy(probe.data() + 8, &inverse, 8);
                    enqueue(*s.p, *s.control, probe);
                    ++s.probes;
                }
            }
            if (now >= next_probe) next_probe = now + std::chrono::milliseconds(10);
            step();
        }
        deadline = Clock::now() + std::chrono::seconds(10);
        auto done = [&] { for (auto &s : senders) if (s.bulk->acked != s.bulk->end || s.control->acked != s.control->end) return false; return true; };
        while (!done()) { require(Clock::now() < deadline, "trial ACK drain timeout"); step(); }
        std::uint64_t total = 0, probes = 0; for (auto &s : senders) { total += s.offset; probes += s.probes; }
        require(stats.bulk == total && stats.control == probes && stats.latencies.size() == stats.control - controls, "trial received byte or probe mismatch");
        require(!stats.latencies.empty(), "trial missing probes");
        std::sort(stats.latencies.begin(), stats.latencies.end());
        auto p95 = stats.latencies[(stats.latencies.size() * 95 + 99) / 100 - 1];
        if (sample) {
            const auto &tx_end = server.reactor.metrics();
            const auto &wire_end = server.wire.metrics();
            std::uint64_t groups = 0;
            for (unsigned n = 2; n < tx_end.send_groups.size(); ++n) groups += tx_end.send_groups[n] - tx_start.send_groups[n];
            std::printf("send_trial peers=%u sample=%u bytes=%lu probes=%lu allocs=%zu live_bytes=%zu high_bytes=%zu cpu_ns_per_byte=%.3f control_p95_ns=%lu send_sqes=%lu packets=%lu multi_groups=%lu cid_probe_p95=%zu stream_probe_p95=%zu write_probe_p95=%zu\n",
                count, sample, stats.bulk - delivered, stats.control - controls, memory.allocations - alloc,
                memory.live, memory.high, double(cpu_ns() - cpu) / double(stats.bulk - delivered), p95,
                tx_end.send_sqes - tx_start.send_sqes, tx_end.send_packets - tx_start.send_packets, groups,
                probe_p95(wire_start.cid_probes, wire_end.cid_probes),
                probe_p95(wire_start.stream_probes, wire_end.stream_probes),
                probe_p95(wire_start.eligible_probes, wire_end.eligible_probes));
        }
    }
}
} // namespace

void quic_send_cuts(const char *cert, const char *key, const char *ca) {
    critical_lease_and_preview(cert, key, ca);
    const auto uniform = fifo_packets(cert, key, ca, false);
    const auto mixed = fifo_packets(cert, key, ca, true);
    require(mixed.first <= uniform.first + 1 && mixed.second <= uniform.second + 1,
            "mixed FIFO priorities fragmented replay packets");
    flow_generation(cert, key, ca);
    std::printf("PASS: critical reserve, Preview fallback, MAX_DATA/STOP, FIFO bytes/FIN (uniform=%lu/%lu mixed=%lu/%lu packets/SQEs)\n",
                uniform.first, uniform.second, mixed.first, mixed.second);
}

void quic_send_trial(const char *cert, const char *key, const char *ca) {
    datagram_cut(cert, key, ca, false);
    datagram_cut(cert, key, ca, true);
    run(1, cert, key, ca); run(4, cert, key, ca);
}
