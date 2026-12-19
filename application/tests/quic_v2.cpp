#include "quic/session.hpp"
#include "raw_peer.hpp"
#include "udp_relay.hpp"
#include "wire/proof.hpp"
#include "wire/lanes.hpp"
#include "wire/validation.hpp"
#include "relmoor/backend.hpp"

#include <openssl/evp.h>
#include <poll.h>
#include <sys/eventfd.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

#include <array>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <memory>
#include <cstring>
#include <stdexcept>
#include <thread>
#include <utility>

void quic_send_trial(const char *cert, const char *key, const char *ca);
void quic_send_cuts(const char *cert, const char *key, const char *ca);
void quic_watch_datagram(unsigned kind, bool refuse);
unsigned quic_finish_datagram_watch();

// Link-wrap only the fixture executable. The SDK still drives its own reactor.
static harness::Reactor *last_reactor = nullptr;
extern "C" int fixture_real_init(harness::Reactor *) noexcept asm("__real__ZN7harness7Reactor10initializeEv");
extern "C" int fixture_init(harness::Reactor *) noexcept asm("__wrap__ZN7harness7Reactor10initializeEv");
extern "C" int fixture_init(harness::Reactor *reactor) noexcept {
    last_reactor = reactor;
    return fixture_real_init(reactor);
}

// Freeze only the fixture's C++ monotonic clock across the token-bucket cut.
static harness::MonoTime probe_clock = 0;
extern "C" harness::MonoTime fixture_real_clock() noexcept asm("__real__ZN7harness13monotonic_nowEv");
extern "C" harness::MonoTime fixture_clock() noexcept asm("__wrap__ZN7harness13monotonic_nowEv");
extern "C" harness::MonoTime fixture_clock() noexcept { return probe_clock ? probe_clock : fixture_real_clock(); }

namespace {
using namespace harness;
using namespace raw_fixture;
namespace w = wire;
namespace v2 = relmoor::wire;
namespace qt = quic_transport;
namespace events = relmoor::events;
using Kind = QuicSession::Kind;
using Notice = QuicSession::Notice;

template<class A, class B, class Test>
Notice next(A &a, B &b, QuicSession &wire, Test &&match, const char *why,
            QuicSession::Permit permit = nullptr) {
    std::optional<Notice> out;
    until(a, b, [&] {
        while (auto n = wire.take_if(permit)) {
            if (match(*n)) { out = std::move(n); return true; }
            require(n->kind != Kind::disconnected, n->reason ? n->reason : "unexpected disconnect");
        }
        return false;
    }, why);
    return std::move(*out);
}

w::Id id(unsigned char octet) { w::Id id; id.fill(octet); return id; }
std::string bytes(const w::Id &id) { return {reinterpret_cast<const char *>(id.data()), id.size()}; }
std::string rid(unsigned n) {
    std::string s(16, '\0');
    s.back() = static_cast<char>(n);
    return s;
}
void limits(v2::Welcome &w) {
    auto &l = *w.mutable_limits();
    l.set_max_frame_bytes(wire::max_body);
    l.set_max_preview_bytes(wire::max_preview);
    l.set_max_chunk_bytes(wire::max_chunk);
    l.set_max_attachments(12);
    l.set_max_active_associations(8);
    l.set_max_draining_associations(8);
    l.set_max_active_tool_exchanges(16);
}

struct RetainedCut {
    std::size_t allowance = 0, deferred = 0;
    unsigned finishes = 0, resets = 0;
    std::string received;
    bool telemetry = false;
    std::size_t pings = 0;

    static RetainedCut &state(const qt::Connection &p) noexcept {
        return *static_cast<RetainedCut *>(p.protocol);
    }
    qt::Config config() noexcept {
        static const qt::Callbacks callbacks{
            .room = [](void *) { return true; },
            .create = [](void *context, qt::Transport &transport, qt::PeerId id) {
                qt::OwnedPeer p(std::pmr::polymorphic_allocator<qt::Connection>(&transport.memory())
                    .new_object<qt::Connection>(transport, id));
                p->protocol = context;
                return p;
            },
            .destroy = [](qt::Connection &p) noexcept {
                std::pmr::polymorphic_allocator<qt::Connection>(&p.owner.memory()).delete_object(&p);
            },
            .connected = [](qt::Connection &) {},
            .disconnected = [](qt::Connection &, const char *) {},
            .read = [](qt::Connection &p, qt::StreamAddress address, std::span<const char> &left, qt::Credit &used) {
                auto &cut = state(p);
                if (cut.telemetry && !address.id) {
                    const auto n = left.size();
                    cut.pings += n;
                    left = {};
                    return qt::Connection::Read{n, nullptr};
                }
                const auto n = std::min(cut.allowance, left.size());
                if (!n) return qt::Connection::Read{0, nullptr};
                cut.received.append(left.data(), n);
                left = left.subspan(n);
                cut.allowance -= n;
                if (!cut.deferred) return qt::Connection::Read{n, nullptr};
                require(n == cut.deferred, "unexpected deferred fixture fragment");
                used.add(n);
                return qt::Connection::Read{0, nullptr, n};
            },
            .waiting = [](const qt::Connection &, unsigned) noexcept { return false; },
            .idle = [](const qt::Connection &p, unsigned) noexcept { return !state(p).deferred; },
            .finish = [](qt::Connection &p, qt::StreamAddress) noexcept {
                ++state(p).finishes;
                return qt::Connection::End{false, nullptr};
            },
            .reset = [](qt::Connection &p, qt::StreamAddress, std::uint64_t) noexcept -> const char * {
                ++state(p).resets;
                return nullptr;
            },
            .closed = [](qt::Connection &, qt::StreamAddress, std::optional<std::uint64_t>) noexcept -> const char * { return nullptr; },
            .write_stopped = [](qt::Connection &, qt::StreamAddress) noexcept -> const char * { return nullptr; },
            .discard = [](qt::Connection &, qt::StreamAddress, qt::Credit &) noexcept {},
            .retire = [](qt::Connection &, unsigned) noexcept {},
        };
        return {.alpn = "harness", .peer_bidi = 1, .replenish_peer_bidi = true,
                .callbacks = &callbacks, .context = this};
    }
};

void retained_cut(const char *cert, const char *key, const char *ca) {
    RetainedCut cut;
    Endpoint<qt::Transport> server(true, cut.config());
    Endpoint<qt::Transport> client(false, qt::Config{.alpn = "harness", .peer_bidi = 1, .replenish_peer_bidi = true,
                                                    .local_uni = 1});
    std::string error;
    require(server.wire.listen("127.0.0.1", 0, cert, key, error), "listen retention trial");
    require(client.wire.connect("127.0.0.1", server.wire.port(), ca, error), "connect retention trial");
    auto *sender = client.wire.peer(1);
    require(sender, "retention sender exists");
    qt::Connection *receiver = nullptr;
    auto drive = [&](auto done, const char *why) {
        until(client, server, [&] {
            require(!sender->down && (!receiver || !receiver->down), "retention trial lost association");
            return done();
        }, why);
    };
    drive([&] { receiver = server.wire.peer(1); return receiver && receiver->connected && sender->connected; },
          "retention trial handshake");
    const auto open = [&] {
        auto *s = client.wire.open(*sender, qt::Transport::Direction::uni);
        require(s, "retention trial opens uni");
        return s;
    };
    auto *send = open();
    const auto sid = send->id;
    const auto put = [&](std::string_view body, bool fin = false) {
        qt::Transport::queue(*sender, *send, std::pmr::string(body, &client.wire.memory()), fin);
    };
    const std::string initial = '\0' + std::string("\0\4\0", 3) + std::string(1024, 'a');
    for (std::size_t end = 1; end <= 4; ++end) {
        put(std::string_view(initial).substr(end - 1, 1));
        drive([&] { const auto *s = receiver->find(sid); return s && s->received == end; },
              "retain each fragmented header byte");
    }
    put(std::string_view(initial).substr(4));
    drive([&] { return receiver->find(sid)->received == initial.size(); }, "park fragmented body");
    const auto &retained = *receiver->find(sid);
    const auto backing_size = retained.retained.size();
    for (std::size_t n = 1; n <= 4; ++n) {
        cut.allowance = 1;
        receiver->resume[1] = true;
        drive([&] { return cut.received.size() == n; }, "consume a header byte");
        require(retained.retained.size() == backing_size, "consume-only rebuilt retained backing");
    }
    cut.allowance = 512;
    receiver->resume[1] = true;
    drive([&] { return cut.allowance == 0; }, "partially consume parked body");
    const std::string tail(retained.retained.capacity() - backing_size + 1, 'b');
    put(tail, true);
    drive([&] { return retained.received_fin; }, "tail and FIN behind retained data");
    require(cut.finishes == 0, "FIN escaped retained suffix");
    cut.allowance = initial.size() + tail.size() - cut.received.size();
    receiver->resume[1] = true;
    drive([&] { return cut.finishes == 1 && !receiver->find(sid); }, "deliver tail and retire");
    require(cut.received == initial + tail, "retained stream changed byte order");

    drive([&] { return client.wire.credit(*sender, qt::Transport::Direction::uni) != 0; }, "return native uni credit");
    send = open();
    const auto reset_id = send->id;
    cut.allowance = cut.deferred = 7;
    put("acquire and then park");
    drive([&] { auto *s = receiver->find(reset_id); return s && s->queued_credit == 7; }, "hold one queued credit");
    const auto slot = receiver->find(reset_id)->index;
    require(client.wire.reset_write(*sender, *send, 7), "reset stream with retained data and queued credit");
    drive([&] { return cut.resets == 1; }, "observe reset with queued credit");
    const auto *reset = receiver->find(reset_id);
    require(reset && reset->receive_aborted && reset->retained.empty() && reset->uncredited == 7 &&
            reset->queued_credit == 7 && cut.finishes == 1, "reset did not preserve only the deferred credit");
    server.wire.retire_record(receiver->id, 1, reset_id, 7, 7);
    cut.deferred = 0;
    drive([&] { return !receiver->find(reset_id) && client.wire.credit(*sender, qt::Transport::Direction::uni); },
          "release queued credit and retire reset stream");
    require(!receiver->pending_credit && !receiver->retained_bytes && !receiver->input[1].records,
            "reset stranded connection or retained credit");
    send = open();
    const auto reused = send->id;
    cut.allowance = 1;
    put("z");
    drive([&] { return receiver->find(reused) && cut.received.back() == 'z'; }, "receive on recycled slot");
    require(receiver->find(reused)->index == slot, "reset did not recycle the stream slot");
    std::puts("PASS: parked retained suffix, consume without compaction, FIN order and reset credit");
}

struct WindowSample {
    MonoTime forward, reverse, control;
    long rss;
};

WindowSample window_sample(const char *cert, const char *key, const char *ca, qt::ReceiveWindows windows,
                           const std::string &bulk, bool shaped) {
    RetainedCut from_client, from_server;
    const auto config = [&](RetainedCut &cut) {
        auto c = cut.config();
        c.peer_bidi = c.local_bidi = 4;
        c.receive_windows = windows;
        return c;
    };
    from_client.telemetry = from_server.telemetry = true;
    Endpoint<qt::Transport> server(true, config(from_client));
    Endpoint<qt::Transport> client(false, config(from_server));
    std::string error;
    require(server.wire.listen("127.0.0.1", 0, cert, key, error), "listen window trial");
    relay_fixture::UdpRelay relay(server.wire.port());
    if (shaped) relay.shape();
    require(client.wire.connect("127.0.0.1", shaped ? relay.port() : server.wire.port(), ca, error), "connect window trial");
    auto *c = client.wire.peer(1), *s = static_cast<qt::Connection *>(nullptr);
    const auto drive = [&](auto ready, const char *why) {
        const auto deadline = monotonic_now() + 5 * NGTCP2_SECONDS;
        while (!ready()) {
            require(c && !c->down && (!s || !s->down) && monotonic_now() < deadline, why);
            client.step();
            server.step();
            if (shaped) relay.pump();
            if (ready()) break;
            pollfd fds[4]{{client.reactor.event_fd(), POLLIN, 0}, {server.reactor.event_fd(), POLLIN, 0}};
            if (shaped) relay.poll_into(fds + 2);
            const auto next = std::min({client.wire.expiry().value_or(qt::never),
                server.wire.expiry().value_or(qt::never), relay.next_release()});
            const auto now = monotonic_now();
            timespec timeout{0, static_cast<long>(next > now ? std::min(next - now, NGTCP2_MILLISECONDS) : 0)};
            require(ppoll(fds, shaped ? 4 : 2, &timeout, nullptr) >= 0 || errno == EINTR, "poll window trial");
        }
    };
    drive([&] { s = server.wire.peer(1); return c && c->connected && s && s->connected; }, "window trial handshake");
    auto *control = client.wire.open(*c, qt::Transport::Direction::bidi);
    require(control && !control->id, "open trial control stream");
    const auto queue = [](qt::Connection &peer, qt::Stream &stream, std::string_view bytes, bool fin = false) {
        qt::Transport::queue(peer, stream, std::pmr::string(bytes, &peer.owner.memory()), fin);
    };
    const auto transfer = [&](bool forward, std::string_view body, bool stall) {
        auto &sender = forward ? *c : *s;
        auto &receiver = forward ? *s : *c;
        auto &cut = forward ? from_client : from_server;
        auto *stream = sender.owner.open(sender, qt::Transport::Direction::bidi);
        require(stream, "open trial data stream");
        const auto sid = stream->id;
        cut.received.clear();
        cut.received.reserve(body.size());
        cut.allowance = stall ? 0 : body.size();
        const auto target_fin = cut.finishes + 1;
        const auto started = monotonic_now();
        std::size_t sent = 0;
        const auto write = [&] {
            const auto len = std::min<std::size_t>(64 * 1024, body.size() - sent);
            if (len && qt::Transport::stream_room(*stream, len) && qt::Transport::band_room(sender, stream->band, len)) {
                queue(sender, *stream, body.substr(sent, len), sent + len == body.size());
                sent += len;
            }
        };
        if (stall) {
            drive([&] {
                write();
                return receiver.retained_bytes == windows.initial_bidi;
            }, "stalled receiver did not reach native initial stream credit");
            require(cut.finishes + 1 == target_fin && cut.received.empty() && receiver.retained_bytes <= windows.retained_limit() &&
                    receiver.retained_bytes == receiver.find(sid)->retained_size() &&
                    !ngtcp2_conn_get_max_stream_data_left(sender.conn, sid),
                    "stall exceeded initial stream credit or delivered prematurely");
            cut.allowance = body.size();
            receiver.resume[stream->band] = true;
        }
        drive([&] {
            write();
            return cut.finishes == target_fin && stream->acked == body.size();
        }, "flow stalled or FIN not observed");
        require(cut.received == body && !receiver.retained_bytes && !stream->sending && !stream->tx_pending,
                "window trial copied different bytes or stranded credit");
        return monotonic_now() - started;
    };
    for (bool forward : {true, false}) {
        transfer(forward, std::string_view(bulk).substr(0, windows.initial_bidi + 1), true);
        transfer(forward, std::string_view(bulk).substr(0, 131072), false);
    }
    const auto forward = transfer(true, bulk, false), reverse = transfer(false, bulk, false);
    std::array<MonoTime, 64> probes{};
    if (!shaped) {
        // Warm the control lane, then offer at most 400 probes/s independent of RTT.
        auto tick = monotonic_now();
        for (unsigned n = 0; n <= probes.size(); ++n) {
            drive([&] { return monotonic_now() >= tick; }, "pace control probe");
            const auto start = monotonic_now();
            queue(*c, *control, "p");
            drive([&] { return from_client.pings == n + 1; }, "control probe not received");
            queue(*s, *s->find(0), "p");
            drive([&] { return from_server.pings == n + 1; }, "control probe not echoed");
            if (n) probes[n - 1] = monotonic_now() - start;
            tick = start + 2500000;
        }
    }
    std::sort(probes.begin(), probes.end());
    rusage use{};
    require(getrusage(RUSAGE_SELF, &use) == 0, "sample process RSS high water");
    return {forward, reverse, probes[60], use.ru_maxrss};
}

void window_trial(const char *cert, const char *key, const char *ca) {
    constexpr std::size_t mib = 1024 * 1024, body = mib + 4;
    std::string payload(4 * body, '\0');
    for (std::size_t i = 0; i < payload.size(); ++i) {
        const auto at = i % body;
        payload[i] = at < 4 ? (at == 1 ? 0x10 : 0) : static_cast<char>((i ^ (i >> 10)) & 255);
    }
    constexpr qt::ReceiveWindows baseline{64 * 1024, 32 * 1024, 2 * mib, 0, 0};
    constexpr qt::ReceiveWindows tuned{256 * 1024, 64 * 1024, 2 * mib, 4 * mib, 4 * mib};
    const auto compare = [&](bool shaped, qt::ReceiveWindows windows) {
        // A process high-water mark cannot be reset between candidates.
        int pipefd[2];
        require(pipe(pipefd) == 0, "window sample pipe");
        const auto pid = fork();
        require(pid >= 0, "fork window sample");
        if (!pid) {
            close(pipefd[0]);
            try {
                const auto sample = window_sample(cert, key, ca, windows, payload, shaped);
                _exit(write(pipefd[1], &sample, sizeof(sample)) == sizeof(sample) ? 0 : 1);
            } catch (const std::exception &error) {
                std::fprintf(stderr, "window sample: %s\n", error.what());
                _exit(1);
            }
        }
        close(pipefd[1]);
        WindowSample sample{};
        const auto n = read(pipefd[0], &sample, sizeof(sample));
        close(pipefd[0]);
        int status;
        require(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status) &&
                n == sizeof(sample), "isolated window sample failed");
        return sample;
    };
    for (const bool shaped : {false, true}) {
        for (unsigned i = 0; i < 5; ++i) {
            const auto first = compare(shaped, i % 2 ? tuned : baseline);
            const auto second = compare(shaped, i % 2 ? baseline : tuned);
            const auto &a = i % 2 ? second : first, &b = i % 2 ? first : second;
            std::printf("WINDOW %s pair=%u baseline=%lu/%lu/%lu/%ld tuned=%lu/%lu/%lu/%ld (fwd_ns/rev_ns/probe_p95_ns/rss_kib)\n",
                shaped ? "wan" : "loopback", i, a.forward, a.reverse, a.control, a.rss, b.forward, b.reverse, b.control, b.rss);
        }
    }
}

v2::ControlRequest ping(unsigned n) {
    v2::ControlRequest p; p.set_request_id(rid(n)); p.mutable_ping(); return p;
}
v2::ControlRequest hello_request(EVP_PKEY &key, const w::Digest &exporter, unsigned roles,
                                 const w::Id &instance, std::uint64_t capabilities) {
    const std::array<w::Primitive, 1> ads{{{"read", 1}}};
    const auto binding = id(7);
    const auto advertised = roles & QuicSession::runner ? std::span<const w::Primitive>(ads) : std::span<const w::Primitive>{};
    w::Statement statement;
    w::Signature signature;
    require(w::sign(key, w::pairing_statement({exporter, binding, 1, roles, instance, capabilities, advertised}, statement),
                    signature), "sign fixture Hello");
    v2::ControlRequest r;
    r.set_request_id(rid(1));
    auto &h = *r.mutable_hello();
    h.set_binding_id(bytes(binding)); h.set_binding_version(1); h.set_roles(roles);
    h.set_instance_id(bytes(instance)); h.set_capabilities(capabilities);
    h.set_pairing_proof(signature.data(), signature.size());
    if (!advertised.empty()) {
        auto &p = *h.add_primitives();
        p.set_action("read"); p.set_version(1); p.set_routing_class(v2::EXTERNAL_RUNNER);
    }
    return r;
}
bool verify_hello(EVP_PKEY &key, const w::Digest &exporter, const v2::Hello &h) {
    w::Signature signature;
    if (h.pairing_proof().size() != signature.size()) return false;
    std::memcpy(signature.data(), h.pairing_proof().data(), signature.size());
    std::vector<w::Primitive> advertised;
    for (const auto &p : h.primitives()) advertised.push_back({p.action(), p.version()});
    w::Statement statement;
    return w::verify(key, w::pairing_statement({exporter, w::validation::id_of(h.binding_id()), h.binding_version(),
                   h.roles(), w::validation::id_of(h.instance_id()), h.capabilities(), advertised}, statement), signature);
}
v2::ControlReply welcome(const v2::ControlRequest &r) {
    v2::ControlReply result;
    result.set_request_id(r.request_id());
    auto &m = *result.mutable_welcome();
    m.set_binding_id(r.hello().binding_id()); m.set_binding_version(1); m.set_roles(r.hello().roles());
    m.set_instance_id(r.hello().instance_id()); m.set_capabilities(r.hello().capabilities() & w::cap_datagram);
    m.set_owner_id(bytes(id(1))); m.set_workspace_id(bytes(id(2)));
    if (m.roles() & QuicSession::runner) {
        m.set_runner_id(bytes(id(3))); m.set_runner_incarnation(1);
        m.set_observer_id(bytes(id(4))); m.set_observer_key_version(1);
        *m.add_primitives() = r.hello().primitives(0);
    }
    limits(m);
    return result;
}

void typed_round_trip(const char *cert, const char *key, const char *ca) {
    Endpoint<QuicSession> listener(true, QuicSession::Config{.active_associations = 2, .draining_associations = 1, .local_bidi = 1});
    Endpoint<QuicSession> dialer(false, QuicSession::Config{.peer_bidi = 1});
    auto &s = listener.wire;
    auto &d = dialer.wire;
    const auto kind = [](Kind k) { return [k](const Notice &n) { return n.kind == k; }; };
    const auto record = kind(Kind::record);
    std::string error;
    require(s.listen("127.0.0.1", 0, cert, key, error) && d.connect("127.0.0.1", s.port(), ca, error), "listen/dial harness");
    const auto dp = next(listener, dialer, d, kind(Kind::connected), "SDK handshake").peer;
    const auto sp = next(listener, dialer, s, kind(Kind::connected), "server handshake").peer;
    require(!d.send_probe(dp, 1, false) && !d.send_probe(dp, 1, true) && !s.bidi_credit(sp), "TLS is not pairing authority");

    const auto binding = id(7);
    const std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> pair(EVP_PKEY_Q_keygen(nullptr, nullptr, "ED25519"), EVP_PKEY_free);
    require(bool(pair), "generate fixture Ed25519 key");
    w::Digest client_exporter{}, server_exporter{};
    require(d.exporter(dp, binding, client_exporter) && !s.exporter(sp, binding, server_exporter), "export with Hello's context only");
    require(d.datagrams(dp) && s.datagrams(sp), "TLS negotiated native DATAGRAM");
    const auto hello = hello_request(*pair, client_exporter, QuicSession::client | QuicSession::runner, id(8), w::cap_datagram);
    auto malformed = hello;
    malformed.mutable_hello()->clear_pairing_proof();
    require(!d.send(dp, malformed), "invalid first Hello preserves control stream credit");
    require(d.send(dp, hello).has_value(), "send typed Hello after preflight failure");
    auto hello_notice = next(listener, dialer, s, record, "receive Hello");
    require(hello_notice.stream == 0 && s.exporter(sp, binding, server_exporter) && server_exporter == client_exporter &&
            !s.exporter(sp, id(9), server_exporter), "same-session, same-context exporter");
    const auto &offered = std::get<v2::ControlRequest>(hello_notice.record);
    require(verify_hello(*pair, server_exporter, offered.hello()), "verify Hello on original TLS exporter");
    auto response = welcome(offered);
    require(s.authorize(sp, response).has_value(), "queue verified Welcome");
    auto welcome_notice = next(listener, dialer, d, record, "receive Welcome");
    const auto &m = std::get<v2::ControlReply>(welcome_notice.record).welcome();
    auto changed = m;
    changed.set_instance_id(bytes(id(9)));
    require(!d.authorize(dp, changed) && !d.send_probe(dp, 2, true) && d.authorize(dp, m),
            "only the exact verified Welcome opens dial authority");
    require(s.datagram_authorized(sp) && d.datagram_authorized(dp), "signed capability enables native DATAGRAM");

    v2::ControlRequest status;
    status.set_request_id(rid(19));
    status.mutable_server_status();
    require(bool(d.send(dp, status)), "request correlated Control failure");
    const auto requested = next(listener, dialer, s, record, "receive Control request for failure");
    require(requested.stream == 0 && std::get<v2::ControlRequest>(requested.record).request_id() == status.request_id(),
            "Failure request identity");
    v2::ControlReply failed;
    failed.set_request_id(status.request_id());
    auto &failure = *failed.mutable_failure();
    failure.set_kind(v2::Failure::CURSOR_EXPIRED);
    failure.set_min_available_sequence(9);
    failure.set_archived(false);
    failure.set_retry_after_seconds(3);
    failure.set_retryable(true);
    const std::string detail(1023, 'x');
    failure.set_detail(detail + "é" + std::string(8192, 'y'));
    require(bool(s.send(sp, 0, failed)), "send bounded correlated Control failure");
    const auto failure_notice = next(listener, dialer, d, record, "receive bounded Control failure");
    const auto &reply = std::get<v2::ControlReply>(failure_notice.record);
    const auto &trimmed = reply.failure();
    require(failure_notice.stream == 0 && reply.request_id() == status.request_id() && reply.has_failure() &&
            trimmed.kind() == failure.kind() && trimmed.detail() == detail &&
            trimmed.has_min_available_sequence() && trimmed.min_available_sequence() == 9 &&
            trimmed.has_archived() && !trimmed.archived() && trimmed.retry_after_seconds() == 3 && trimmed.retryable(),
            "Control Failure lost UTF-8 boundary, scalar presence, or correlation");
    require(bool(d.send(dp, status)), "exact correlation can be reused after failure");
    next(listener, dialer, s, record, "request after Control failure");
    v2::ControlReply ready;
    ready.set_request_id(status.request_id());
    ready.mutable_server_status()->set_package_version("fixture");
    require(bool(s.send(sp, 0, ready)) &&
            std::get<v2::ControlReply>(next(listener, dialer, d, record, "reply after Control failure").record).has_server_status(),
            "Control remains usable after large Failure");

    v2::ControlRequest list;
    list.set_request_id(rid(2)); list.mutable_list_sessions();
    const auto l = d.send(dp, list);
    require(l && l->stream > 0 && d.send_probe(dp, 3, false) && d.send_probe(dp, 4, true), "queue RPC and both probe paths");
    const auto only_probe = [](void *, const Notice &n) { return std::holds_alternative<QuicSession::Probe>(n.record); };
    for (unsigned i = 0; i < 2; ++i) {
        const auto probe_notice = next(listener, dialer, s, record, "probe bypasses parked RPC", only_probe);
        const auto p = std::get<QuicSession::Probe>(probe_notice.record);
        require(p.nonce == (p.datagram ? 4 : 3) && s.send_probe(sp, p.nonce, p.datagram), "correct probe path and nonce");
        const auto pong = std::get<QuicSession::Probe>(next(listener, dialer, d, record, "receive Pong").record);
        require(pong.nonce == p.nonce && pong.datagram == p.datagram, "Pong swapped reliable and DATAGRAM correlation");
    }
    for (unsigned i = 0; i < 8; ++i)
        require(d.send_probe(dp, 40 + i, true), "fill expendable probe queue");
    // Drive the first flight without admitting any server notices.
    for (unsigned i = 0; i < 8; ++i) { dialer.step(); listener.step(); }
    require(d.send_probe(dp, 48, true) && d.send_probe(dp, 49, false), "offer both probes under DATAGRAM pressure");
    unsigned datagrams = 0;
    const auto only_reliable = [](void *, const Notice &n) {
        const auto *p = std::get_if<QuicSession::Probe>(&n.record);
        return p && !p->datagram;
    };
    const auto reliable = next(listener, dialer, s, record, "expendable traffic must not displace reliable Ping", only_reliable);
    require(std::get<QuicSession::Probe>(reliable.record).nonce == 49, "wrong reliable Ping under DATAGRAM pressure");
    while (s.take_if(only_probe)) ++datagrams;
    require(datagrams == 8, "reliable Ping did not bypass a full, bounded expendable queue");
    s.suspend(sp);
    require(!s.take_if(only_probe) && !s.send_probe(sp, 5, true) && !s.bidi_credit(sp), "snapshot suspension fences probes and tools");
    s.suspend(sp, false);
    auto listed = next(listener, dialer, s, record, "resume parked list");
    require(listed.stream == l->stream && std::get<v2::ControlRequest>(listed.record).has_list_sessions(), "parked RPC route retained");
    v2::ControlReply listing;
    listing.set_request_id(rid(2)); listing.mutable_session_list();
    require(!s.send(sp, 0, listing, true) && s.send(sp, l->stream, listing, true), "reply must use the original RPC lane");
    require(next(listener, dialer, d, record, "one-shot ListSessions reply").stream == l->stream, "list reply stream identity");

    v2::ControlRequest attach;
    attach.set_request_id(rid(6)); attach.mutable_attach_session()->set_session_id(bytes(id(1)));
    const auto a = d.send(dp, attach);
    require(a && a->stream != l->stream, "open distinct session lane");
    const auto opened = next(listener, dialer, s, record, "receive attach before write FIN");
    require(opened.stream == a->stream && std::get<v2::ControlRequest>(opened.record).has_attach_session(), "attach stays duplex");
    v2::ControlReply bound;
    bound.set_request_id(attach.request_id());
    bound.mutable_session()->set_session_id(bytes(id(1)));
    bound.mutable_session()->set_attachment_id(bytes(id(5)));
    bound.mutable_session()->set_workspace_id(bytes(id(2)));
    bound.mutable_session()->set_latest_sequence(1);
    bound.mutable_session()->set_min_retained_sequence(1);
    const auto bind_end = s.send(sp, a->stream, bound);
    require(bool(bind_end), "bind on attaching stream");
    require(next(listener, dialer, d, record, "Session binding reply").stream == a->stream, "Session reply route");
    until(listener, dialer, [&] { return s.acknowledged(sp, a->stream).value_or(0) >= *bind_end; }, "first reply ACK offset");

    std::string text(w::max_datagram - 45, 'x');
    text += "é!";
    s.suspend(sp);
    require(!s.datagram_authorized(sp) && !s.send_preview(sp, a->stream, 1, 1, 0, {.text = text}),
            "suspension revokes bound Preview");
    s.suspend(sp, false);
    require(s.send_preview(sp, a->stream, 1, 1, 0, {.text = text}), "queue preview spanning a UTF-8 boundary");
    std::string fragments;
    unsigned seq = 0;
    until(listener, dialer, [&] {
        while (auto packet = d.take_datagram()) {
            const auto preview = w::read_preview(packet->bytes);
            require(preview && preview->stream == a->stream && preview->as_of == 0 && preview->sequence == ++seq &&
                    packet->bytes.size() <= w::max_datagram, "preview coordinates, frame bound and UTF-8 boundary");
            fragments += preview->fields.text;
        }
        return fragments.size() >= text.size();
    }, "deliver fragmented preview without borrowing beyond the pump");
    require(seq == 2 && fragments == text, "bounded preview altered split text");

    const auto at_expiry = [&](w::DatagramKind kind, auto queue) {
        const auto deadline = monotonic_now();
        probe_clock = deadline - 17 * NGTCP2_MILLISECONDS;
        const bool queued = queue();
        probe_clock = 0;
        require(queued, "queue expendable record for the exact expiry cut");
        quic_watch_datagram(static_cast<unsigned>(kind), false);
        s.pump(deadline);
        require(quic_finish_datagram_watch() == 0, "expendable record was sent at its expiry");
    };
    at_expiry(w::DatagramKind::pong, [&] { return s.send_probe(sp, 50, true); });
    at_expiry(w::DatagramKind::preview, [&] {
        return s.send_preview(sp, a->stream, 1, 1, 0, {.text = "expired"});
    });

    v2::DurableEvent event;
    event.set_sequence(1); event.set_execution_id(1);
    auto &final = *event.mutable_assistant_message();
    final.set_epoch(1); final.set_display_text(std::string(w::max_display + 1, 'x'));
    require(!s.send_session(sp, a->stream, event), "one byte over the display ceiling is rejected");
    final.mutable_display_text()->pop_back();
    const auto end = s.send_session(sp, a->stream, event);
    require(end && d.send_probe(dp, 51, true), "queue maximum durable display and authorized Ping");
    const auto incoming = next(listener, dialer, s, record, "consume Ping with durable output pending", only_probe);
    const auto ping = std::get<QuicSession::Probe>(incoming.record);
    require(ping.datagram && ping.nonce == 51 && s.send_probe(sp, ping.nonce, ping.datagram),
            "queue the addressed Pong");
    quic_watch_datagram(static_cast<unsigned>(w::DatagramKind::pong), true);
    bool seen_pong = false, seen_final = false;
    until(listener, dialer, [&] {
        while (auto n = d.take()) {
            if (const auto *p = std::get_if<QuicSession::Probe>(&n->record)) {
                require(p->nonce == 51 && p->datagram && !seen_pong, "unexpected or duplicate Pong");
                seen_pong = true;
            } else if (const auto *e = std::get_if<v2::DurableEvent>(&n->record)) {
                require(n->stream == a->stream && e->assistant_message().display_text() == final.display_text(),
                        "maximum row byte equality after probe pressure");
                seen_final = true;
            } else {
                require(n->kind != Kind::disconnected, "peer disconnected during concurrent probe and bulk");
            }
        }
        require(!d.take_datagram(), "expired Preview reached the client");
        return seen_pong && seen_final;
    }, "retry an unaccepted Pong and deliver the bulk row");
    require(quic_finish_datagram_watch() >= 2, "Pong did not survive a refused datagram write");
    until(listener, dialer, [&] { return s.acknowledged(sp, a->stream).value_or(0) >= *end; }, "whole record ACK");
    require(d.park(dp, a->stream, w::Code::stream_detached), "STOP/reset only selected subscription");

    v2::ControlRequest watch;
    watch.set_request_id(rid(7)); watch.mutable_watch_sessions();
    const auto ws = d.send(dp, watch);
    require(bool(ws), "open watch independently");
    require(next(listener, dialer, s, record, "watch after client FIN").stream == ws->stream, "Watch route");
    v2::ControlReply watched;
    watched.set_request_id(watch.request_id()); watched.mutable_watch_started()->set_watch_id(bytes(id(5)));
    require(bool(s.send(sp, ws->stream, watched)), "WatchStarted before updates");
    v2::SessionSummaryDelta delta;
    delta.mutable_summary()->set_session_id(bytes(id(1))); delta.mutable_summary()->set_workspace_id(bytes(id(2)));
    require(bool(s.send_watch(sp, ws->stream, delta)), "send Watch summary");
    require(std::get<v2::ControlReply>(next(listener, dialer, d, record, "first Watch reply").record).has_watch_started(),
            "Watch delta cannot precede first reply");
    require(std::holds_alternative<v2::SessionSummaryDelta>(next(listener, dialer, d, record, "Watch summary").record),
            "watch delta type");
    require(d.stop(dp, ws->stream, w::Code::stream_detached), "stop the idle watch without a follow-on update");
    next(listener, dialer, s, [&](const Notice &n) { return n.stream == ws->stream &&
         (n.kind == Kind::stopped || n.kind == Kind::closed); }, "idle watch STOP reaches owner");

    w::Preface reconcile{.kind = w::StreamKind::tool, .mode = w::ToolMode::reconcile, .attempt = {id(1), 1, 2, 3, 4, id(6)}};
    auto bad_preface = reconcile;
    bad_preface.mode = w::ToolMode::dispatch;
    const v2::ToolDispatch invalid;
    const auto available = s.bidi_credit(sp);
    require(available == 1 && !s.open_tool(sp, bad_preface, &invalid) && s.bidi_credit(sp) == available,
            "invalid dispatch preserved stream credit");
    for (unsigned i = 0; i != 3; ++i) {
        const auto exchange = s.open_tool(sp, reconcile);
        require(exchange && exchange->preface_end == 71 && !s.bidi_credit(sp), "open reconcile with explicit ready, no FIN");
        const auto start = next(listener, dialer, d, kind(Kind::tool_ready), "reconcile requires readiness record");
        require(start.preface && start.preface->attempt == reconcile.attempt, "exact attempt scope");
        if (!i) {
            const w::RawToolChunk chunk{1, v2::STDERR, std::span("\0\xff" "out", 5)};
            using Send = QuicSession::RunnerSend;
            require(d.send_runner_chunk(dp, start.stream, chunk) == Send::invalid, "receipt precedes raw chunk");
            v2::RunnerToolRecord receipt;
            receipt.mutable_receipt();
            require(d.send_runner(dp, start.stream, receipt) == Send::queued &&
                    d.send_runner_chunk(dp, start.stream, chunk) == Send::queued, "runner reverse half starts without server FIN");
            v2::ToolCancel cancel;
            auto &ref = *cancel.mutable_ref();
            ref.set_session_id(bytes(reconcile.attempt.session)); ref.set_nonce(bytes(reconcile.attempt.nonce));
            ref.set_execution_id(1); ref.set_operation_id(2); ref.set_attempt_id(3); ref.set_generation(5);
            require(!s.send_tool_cancel(sp, exchange->stream, cancel), "misaddressed cancel could fence an unrelated attempt");
            ref.set_generation(4);
            require(s.send_tool_cancel(sp, exchange->stream, cancel), "cancel traverses the live tool send half");
            const auto cancel_notice = next(listener, dialer, d, record, "same-tool cancel during output");
            require(cancel_notice.stream == start.stream && w::validation::attempt_matches(
                std::get<v2::ToolCancel>(cancel_notice.record).ref(), reconcile.attempt), "exact Cancel attempt");
            next(listener, dialer, s, record, "runner receipt");
            const auto received = next(listener, dialer, s, record, "binary runner chunk");
            const auto raw = w::read_raw_chunk(std::get<QuicSession::ServerIngress>(received.record).body, w::max_chunk);
            require(raw && raw->sequence == 1 && raw->channel == v2::STDERR &&
                    std::ranges::equal(raw->bytes, chunk.bytes), "binary chunk changed across lease/decode");
            unsigned accepted = 0;
            while (d.send_runner_chunk(dp, start.stream, chunk) == Send::queued)
                require(++accepted < 1024, "unbounded tool send queue");
            require(accepted && d.send_runner_chunk(dp, start.stream, chunk) == Send::pressure,
                    "valid chunk did not report transient pressure");
            until(listener, dialer, [&] {
                while (s.take()) {}
                return d.send_runner_chunk(dp, start.stream, chunk) == Send::queued;
            }, "exact raw retry after pressure");
        }
        require(s.park(sp, exchange->stream), "exact tool park");
        until(listener, dialer, [&] { while (s.take()) {} while (d.take()) {} return s.bidi_credit(sp) == 1; }, "tool park recovers credit");
    }

    Endpoint<QuicSession> replay(false);
    require(replay.wire.connect("127.0.0.1", s.port(), ca, error), "dial second TLS association");
    const auto rp = next(listener, replay, replay.wire, kind(Kind::connected), "second TLS handshake").peer;
    require(replay.wire.send(rp, hello).has_value(), "replay signed Hello over second association");
    const auto second = next(listener, replay, s, record, "receive copied Hello").peer;
    w::Digest second_exporter{};
    require(second != sp && s.exporter(second, binding, second_exporter) && second_exporter != client_exporter &&
            !verify_hello(*pair, second_exporter, hello.hello()), "pairing proof is not transferable between TLS associations");
    s.close(second, w::Code::auth_failed);
    const auto rejected = next(listener, replay, replay.wire, kind(Kind::disconnected), "second association refused");
    require(rejected.code == static_cast<std::uint64_t>(w::Code::auth_failed) && s.bidi_credit(sp) == 1,
            "invalid proof does not supersede the established binding");
}

// Independent wire emitter: bypass the SDK's local phase and role guard.
void emit_hello(RawDial &peer, const v2::ControlRequest &r, std::string_view preface = control_preface) {
    peer.emit_bytes(std::string(preface) + typed(2, r.request_id(), r.hello().SerializeAsString()));
}

Notice authorize_raw(Endpoint<QuicSession> &server, Endpoint<RawDial> &raw, unsigned roles) {
    auto &s = server.wire;
    w::Digest exporter{};
    const std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> pair(EVP_PKEY_Q_keygen(nullptr, nullptr, "ED25519"), EVP_PKEY_free);
    require(pair && raw.wire.exporter(id(7), exporter), "raw TLS exporter");
    const auto r = hello_request(*pair, exporter, roles, id(8), 0);
    emit_hello(raw.wire, r);
    auto n = next(server, raw, s, [](const Notice &e) { return e.kind == Kind::record; }, "structural raw Hello");
    require(s.exporter(n.peer, id(7), exporter) &&
            verify_hello(*pair, exporter, std::get<v2::ControlRequest>(n.record).hello()), "verify raw Hello");
    require(s.authorize(n.peer, welcome(r)).has_value(), "authorize fixture binding");
    return n;
}

void control_pressure(const char *cert, const char *key, const char *ca) {
    Endpoint<QuicSession> server(true);
    Endpoint<RawDial> raw(false, true);
    auto &s = server.wire;
    std::string error;
    require(s.listen("127.0.0.1", 0, cert, key, error) && raw.wire.connect("127.0.0.1", s.port(), ca, error),
            "listen/dial Control pressure");
    until(server, raw, [&] { return raw.wire.connected(); }, "Control pressure TLS");
    const auto peer = authorize_raw(server, raw, QuicSession::client).peer;
    until(server, raw, [&] { return bool(raw.wire.take_record(0)); }, "raw Welcome");
    std::string burst;
    constexpr unsigned count = 40;
    for (unsigned i = 0; i < count; ++i) burst += probe(i + 1);
    raw.wire.emit_bytes(burst);
    const auto reject = [](void *, const Notice &) { return false; };
    until(server, raw, [&] {
        require(!s.take_if(reject) && !raw.wire.take_record(0), "paused Ping escaped the permit");
        return raw.wire.acknowledged(0, control_preface.size() + burst.size());
    }, "deliver reliable burst while the permit is held");

    // All requests have reached QUIC; do not reap another packet or drive the
    // dialer. Resume retained bytes locally and exhaust the exact initial burst.
    const MonoTime first = monotonic_now();
    {
        struct RestoreClock { ~RestoreClock() { probe_clock = 0; } } restore;
        const auto start = probe_clock = first;
        for (unsigned i = 1; i <= 32; ++i) {
            const auto n = s.take();
            const auto *p = n ? std::get_if<QuicSession::Probe>(&n->record) : nullptr;
            require(p && !p->datagram && p->nonce == i, "initial token burst lost a reliable Ping");
            s.pump(start); // Apply only the reliable-pop wake to the retained suffix.
        }
        require(!s.take(), "reliable probe escaped an empty bucket");
        const auto refill = s.expiry();
        require(refill && *refill == start + 1953125, "throttled reliable Ping did not arm its first refill");
        probe_clock = *refill - 1;
        require(!s.take() && s.expiry() == refill, "reliable refill moved or fired early");
        probe_clock = *refill; // Drive the timer wake, without any native ingress.
        s.pump(probe_clock);
        const auto n = s.take();
        const auto *p = n ? std::get_if<QuicSession::Probe>(&n->record) : nullptr;
        require(p && !p->datagram && p->nonce == 33, "timer wake did not deliver the next reliable Ping");
        require(!s.take() && s.expiry() == *refill + 1953125, "timer wake spent more than one token or failed to rearm");
        std::this_thread::sleep_until(relmoor::Clock::time_point(std::chrono::nanoseconds(probe_clock)));
    }
    for (unsigned i = 1; i <= 33; ++i) require(s.send_probe(peer, i, false), "queue timer-cut Pong");

    unsigned admitted = 33, received = 0;
    until(server, raw, [&] {
        while (admitted < count) {
            auto n = s.take();
            if (!n) break;
            const auto *p = std::get_if<QuicSession::Probe>(&n->record);
            require(p && !p->datagram && p->nonce == ++admitted, "reliable Ping lost, reordered or disconnected");
            require(admitted <= 32 + (monotonic_now() - first) * 512 / NGTCP2_SECONDS, "reliable burst exceeded refill bound");
            require(s.send_probe(peer, p->nonce, false), "queue reliable Pong");
        }
        while (const auto body = raw.wire.take_record(0)) {
            require(++received <= count && *body == probe(received, true).substr(4), "reliable Pong lost FIFO identity");
        }
        return received == count;
    }, "deliver all 40 reliable Pongs under rate limiting");
    require(!s.take() && raw.wire.connected(), "burst duplicated a Ping or closed Control");

    for (const unsigned id : {21, 22}) {
        const auto stream = raw.wire.open_bytes("\x04" + typed(14, rid(id), {}), true);
        const auto request = next(server, raw, s, [](const Notice &n) { return n.kind == Kind::record; }, "park ListSessions correlation");
        require(request.stream == stream && std::get<v2::ControlRequest>(request.record).request_id() == rid(id),
                "wrong parked correlation");
    }
    raw.wire.emit_bytes(typed(17, rid(21), {}) + typed(17, rid(22), {}) + typed(17, rid(23), {}));
    unsigned replies = 0;
    until(server, raw, [&] {
        while (auto n = s.take()) {
            require(n->kind != Kind::disconnected, "conflict closed Control");
            if (n->kind != Kind::record) continue;
            const auto &r = std::get<v2::ControlRequest>(n->record);
            require(n->stream == 0 && r.has_server_status() && r.request_id() == rid(23), "refused request reached authority");
            v2::ControlReply reply;
            reply.set_request_id(r.request_id());
            reply.mutable_server_status()->set_package_version("fixture");
            require(bool(s.send(peer, 0, reply)), "queue real status after refusals");
        }
        while (const auto body = raw.wire.take_record(0)) {
            const auto envelope = w::read_typed(*body);
            v2::ControlReply r;
            require(envelope && w::parse_reply(r, *envelope) && r.request_id() == rid(21 + replies), "wrong refusal correlation/order");
            if (replies < 2) require(r.has_failure() && r.failure().kind() == v2::Failure::CONFLICT &&
                                     !r.failure().retryable(), "wrong conflict disposition");
            else require(replies == 2 && r.has_server_status(), "missing real status after refusals");
            ++replies;
        }
        return replies == 3;
    }, "two Control refusals followed by a real reply");
    raw.wire.emit_bytes(probe(99));
    const auto fresh = next(server, raw, s, [](const Notice &n) { return n.kind == Kind::record; }, "fresh Ping after conflicts");
    require(std::get<QuicSession::Probe>(fresh.record).nonce == 99 && s.send_probe(peer, 99, false), "queue fresh Pong");
    until(server, raw, [&] {
        const auto body = raw.wire.take_record(0);
        if (!body) return false;
        require(*body == probe(99, true).substr(4), "unexpected reply after conflict cut");
        return true;
    }, "fresh Pong after conflicts");
}

void unauthenticated_control(const char *cert, const char *key, const char *ca) {
    Endpoint<QuicSession> server(true);
    std::string error;
    require(server.wire.listen("127.0.0.1", 0, cert, key, error), "listen for raw dial");
    for (const auto preface : {std::string_view("\0", 1), std::string_view("\0HL\x02", 4), control_preface}) {
        Endpoint<RawDial> raw;
        require(raw.wire.connect("127.0.0.1", server.wire.port(), ca, error), "raw dial");
        until(server, raw, [&] { return raw.wire.connected(); }, "raw TLS handshake");
        if (preface == control_preface) {
            raw.wire.emit_bytes(std::string(preface) + probe(1));
        } else {
            const std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> pair(EVP_PKEY_Q_keygen(nullptr, nullptr, "ED25519"), EVP_PKEY_free);
            w::Digest exporter;
            require(pair && raw.wire.exporter(id(7), exporter), "sign valid Hello following the wrong prefix");
            emit_hello(raw.wire, hello_request(*pair, exporter, QuicSession::client, id(8), 0), preface);
        }
        const auto n = next(server, raw, server.wire, [](const Notice &e) {
            require(e.kind != Kind::record, "wrong revision or unauthorized command escaped adapter");
            return e.kind == Kind::disconnected;
        }, "reject wrong revision or Ping before Hello");
        require(n.code == static_cast<std::uint64_t>(w::Code::protocol_error), "unauthenticated Control close code");
    }
}

void lane_faults(const char *cert, const char *key, const char *ca) {
    Endpoint<QuicSession> server(true);
    Endpoint<RawDial> raw(true, true);
    auto &s = server.wire;
    std::string error;
    require(s.listen("127.0.0.1", 0, cert, key, error) && raw.wire.connect("127.0.0.1", s.port(), ca, error), "listen/dial lane faults");
    until(server, raw, [&] { return raw.wire.connected(); }, "lane fault TLS");
    const auto n = authorize_raw(server, raw, QuicSession::client);
    require(s.datagrams(n.peer) && !s.datagram_authorized(n.peer) && !s.send_probe(n.peer, 1, true),
            "native DATAGRAM without the signed capability is not authorized");
    until(server, raw, [&] { return bool(raw.wire.take_record(0)); }, "observe zero-capability Welcome");
    v2::Prompt prompt;
    prompt.set_session_id(bytes(id(1))); prompt.set_text("never dispatch malformed RPC");
    const auto command = typed(6, rid(3), prompt.SerializeAsString());
    const auto good = raw.wire.open_bytes("\x04" + command, false);
    require(good > 0, "open valid RPC whose FIN is delayed");
    const std::array malformed{
        "\x03" + command, // Unassigned lane.
        "\x01" + command, // Prompt on Session.
        "\x02" + command, // Client-initiated Tool.
        "\x04" + typed(0x7f, rid(2), {}), // Unknown opcode.
        "\x04" + command + command, // Second record before FIN.
        "\x04" + command + '\0', // Trailing partial prefix.
        "\x04" + frame(std::string("\x06", 1) + std::string(15, 'a')), // Short typed header.
        "\x04" + typed(6, std::string(16, '\0'), prompt.SerializeAsString()),
        std::string("\x04\0\0\0\0", 5), // Zero body.
        std::string("\x04\0\x10\0\x01", 5), // +1 over the framing ceiling.
    };
    std::array<QuicSession::StreamId, malformed.size()> invalid{};
    for (std::size_t i = 0; i < malformed.size(); ++i) {
        invalid[i] = raw.wire.open_bytes(malformed[i], true);
        require(invalid[i] > 0, "open well-formed QUIC lane for bad application bytes");
    }
    auto wait_for_pong = [&](std::uint64_t nonce) {
        raw.wire.emit_bytes(probe(nonce));
        const auto e = next(server, raw, s, [&](const Notice &e) {
            require(!std::holds_alternative<v2::ControlRequest>(e.record), "malformed or unfinished RPC reached authority");
            return std::holds_alternative<QuicSession::Probe>(e.record);
        }, "reliable probe survives bad lanes");
        require(std::get<QuicSession::Probe>(e.record).nonce == nonce && s.send_probe(n.peer, nonce, false), "Control remains live");
    };
    unsigned rejected = 0;
    until(server, raw, [&] {
        while (const auto e = s.take()) {
            require(e->kind != Kind::disconnected && e->kind != Kind::record, "bad lane escaped validation or disconnected siblings");
            if (e->kind == Kind::reset && e->code == static_cast<std::uint64_t>(w::Code::stream_invalid_frame)) {
                const auto i = std::ranges::find(invalid, e->stream);
                require(i != invalid.end(), "malformed lane reset the wrong stream");
                *i = -1;
                ++rejected;
            }
        }
        return rejected == invalid.size() && raw.wire.acknowledged(good, command.size() + 1);
    }, "each malformed lane retired, and complete request without FIN did not dispatch");
    wait_for_pong(2);
    raw.wire.write(good, {}, true); // Exact first boundary, zero-byte native FIN.
    const auto valid = next(server, raw, s, [](const Notice &e) { return e.kind == Kind::record; }, "complete RPC becomes admissible at FIN");
    require(valid.stream == good && std::get<v2::ControlRequest>(valid.record).prompt().text() == prompt.text(),
            "only the valid RPC reached authority");
    v2::ControlReply reply;
    reply.set_request_id(rid(3));
    reply.mutable_admitted()->set_session_id(bytes(id(1)));
    reply.mutable_admitted()->set_execution_id(1);
    require(bool(s.send(n.peer, good, reply, true)), "correlate exact RPC after FIN");
    until(server, raw, [&] { while (s.take()) {} return raw.wire.bidi_credit() == 47; }, "native credit returns on terminal closure");

    v2::AttachSession attach;
    attach.set_session_id(bytes(id(1)));
    const auto opener = "\x01" + typed(4, rid(5), attach.SerializeAsString());
    const auto incumbent = raw.wire.open_bytes(opener, false);
    require(incumbent > 0 && next(server, raw, s, [](const Notice &e) { return e.kind == Kind::record; },
                                  "receive complete Session opener").stream == incumbent, "valid opener reaches authority");
    const auto partial = raw.wire.open_bytes(opener.substr(0, 8), false);
    require(partial > incumbent && raw.wire.bidi_credit() == 45, "partial Session holds its native slot");
    wait_for_pong(4);
    bool reset = false;
    until(server, raw, [&] {
        while (const auto e = s.take()) {
            require(e->kind != Kind::disconnected && e->kind != Kind::record, "partial Session escaped the timeout fence");
            if (e->kind != Kind::reset) continue;
            require(!reset && e->stream == partial && e->code == static_cast<std::uint64_t>(w::Code::stream_invalid_frame),
                    "opener deadline reset a valid sibling");
            reset = true;
        }
        return reset && raw.wire.bidi_credit() == 46;
    }, "only partial Session expires and returns native credit", 7 * NGTCP2_SECONDS);
    wait_for_pong(5);
    v2::ControlReply bound;
    bound.set_request_id(rid(5));
    auto &session = *bound.mutable_session();
    session.set_session_id(attach.session_id());
    session.set_attachment_id(bytes(id(5)));
    session.set_workspace_id(bytes(id(2)));
    session.set_min_retained_sequence(1);
    require(bool(s.send(n.peer, incumbent, bound)), "valid Session may bind after the opener deadline");
    require(!s.send_preview(n.peer, incumbent, 1, 1, 0, {.text = "unauthorized"}), "zero capability refuses bound Preview");
    v2::DurableEvent event;
    event.set_sequence(1);
    event.set_execution_id(1);
    event.mutable_assistant_message()->set_epoch(1);
    event.mutable_assistant_message()->set_display_text("after the opener deadline");
    require(bool(s.send_session(n.peer, incumbent, event)), "incumbent can still send durable data");
    unsigned records = 0;
    until(server, raw, [&] {
        while (const auto body = raw.wire.take_record(incumbent)) {
            if (records++ == 0) require(*body == typed(3, rid(5), session.SerializeAsString()).substr(4), "wrong binding reply");
            else require(records == 2 && *body == char(w::stream_update_opcode) + event.SerializeAsString(), "wrong incumbent data");
        }
        return records == 2;
    }, "valid sibling's binding and data arrive after incomplete Session expires");
    require(s.park(n.peer, incumbent, w::Code::stream_detached), "retire incumbent before native credit exhaustion cut");
    until(server, raw, [&] { while (s.take()) {} return raw.wire.bidi_credit() == 47; }, "return incumbent native credit");

    // All 47 remaining native slots are open and awaiting FIN. Stream 0
    // continues while a 48th non-Control stream cannot even be opened.
    for (unsigned i = 0; i < 47; ++i)
        require(raw.wire.open_bytes("\x04" + typed(6, rid(64 + i), prompt.SerializeAsString()), false) >= 0,
                "native non-Control credit unexpectedly reduced");
    require(raw.wire.open_bytes("\x04" + command, false) < 0, "48th non-Control stream bypassed native credit");
    wait_for_pong(3);
}

void malformed_tool(const char *cert, const char *key, const char *ca) {
    Endpoint<QuicSession> server(true);
    Endpoint<RawDial> raw;
    auto &s = server.wire;
    std::string error;
    require(s.listen("127.0.0.1", 0, cert, key, error) && raw.wire.connect("127.0.0.1", s.port(), ca, error), "listen/dial raw tool faults");
    until(server, raw, [&] { return raw.wire.connected(); }, "TLS for malformed tool cut");
    const auto n = authorize_raw(server, raw, QuicSession::runner);
    until(server, raw, [&] { return s.bidi_credit(n.peer) == 3; }, "Welcome acknowledged before server opens Tool");
    w::Preface p{.kind = w::StreamKind::tool, .mode = w::ToolMode::reconcile, .attempt = {id(1), 1, 2, 3, 4, id(6)}};
    const auto bad = s.open_tool(n.peer, p);
    ++p.attempt.execution;
    const auto good = s.open_tool(n.peer, p);
    ++p.attempt.execution;
    const auto reset = s.open_tool(n.peer, p);
    require(bad && good && reset, "open unrelated tool exchanges");
    until(server, raw, [&] {
        return raw.wire.tool_started(bad->stream, bad->preface_end) && raw.wire.tool_started(good->stream, good->preface_end) &&
               raw.wire.tool_started(reset->stream, reset->preface_end);
    }, "receive explicit ready on three open Tool streams");
    constexpr std::string_view partial("\0\0\0\x08\x01", 5);
    raw.wire.write(reset->stream, partial);
    until(server, raw, [&] { return raw.wire.acknowledged(reset->stream, partial.size()); }, "partial tool record reached peer");
    require(raw.wire.abort_reverse(reset->stream), "reset the admitted partial record");
    raw.wire.write(bad->stream, partial, true);
    raw.wire.write(good->stream, frame("\x01")); // Receipt is one byte; it does not settle.
    raw.wire.emit_bytes(probe(2));
    bool invalid = false, aborted = false, receipt = false, ping_seen = false;
    until(server, raw, [&] {
        while (auto e = s.take()) {
            require(e->kind != Kind::disconnected, "malformed tool poisoned association");
            if (e->kind == Kind::reset && e->stream == bad->stream)
                invalid = e->code == static_cast<std::uint64_t>(w::Code::stream_invalid_frame);
            if (e->kind == Kind::reset && e->stream == reset->stream)
                aborted = e->code == static_cast<std::uint64_t>(w::Code::stream_aborted);
            if (const auto *r = std::get_if<v2::RunnerToolRecord>(&e->record))
                receipt |= e->stream == good->stream && r->has_receipt();
            if (const auto *r = std::get_if<QuicSession::Probe>(&e->record))
                ping_seen = r->nonce == 2 && !r->datagram && s.send_probe(n.peer, 2, false);
        }
        return invalid && aborted && receipt && ping_seen;
    }, "mid-record FIN and reset leave sibling Tool and Control usable");
}

auto fixture_pairing_key() {
    constexpr std::array<unsigned char, 32> seed{
        0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60, 0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
        0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19, 0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60,
    }; // RFC 8032 test key; never use for a real binding.
    return std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)>{
        EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, nullptr, seed.data(), seed.size()), EVP_PKEY_free};
}

// Stdio barriers let the SQL driver hold the actual session row while the
// QUIC peer proves transport liveness and absence of a premature receipt.
void live_server(const char *ca, const char *service, bool split) {
    using namespace std::chrono_literals;
    const auto port = std::stoul(service);
    require(port > 0 && port <= 65535, "invalid fixture port");
    struct PreviewCopy {
        std::uint64_t execution, as_of;
        std::uint32_t epoch;
        std::string text;
    };
    struct Inbox {
        std::deque<v2::ControlReply> replies;
        std::deque<v2::DurableEvent> events;
        std::deque<PreviewCopy> previews;
        std::deque<v2::SessionSummaryDelta> summaries;
        std::optional<events::Pong> pong;
        std::uint64_t delivered = 0;
        relmoor::StreamId watch = -1;
        bool revocation_cut = false, fenced = false, store_events = true;
    } inbox, sibling_inbox, replacement_inbox;
    const auto key = fixture_pairing_key();
    require(bool(key), "load the fixture key");
    constexpr unsigned instance_a = 0x81, instance_b = 0x82;
    const auto callback = [](void *opaque, const relmoor::Notice &notice) {
        auto &in = *static_cast<Inbox *>(opaque);
        std::visit([&](const auto &event) {
            using E = std::remove_cvref_t<decltype(event)>;
            if constexpr (std::is_same_v<E, events::Receipt>) in.replies.push_back(event.reply);
            else if constexpr (std::is_same_v<E, events::SessionBound>) in.delivered = event.preface.after_sequence;
            else if constexpr (std::is_same_v<E, events::Durable>) {
                require(event.durable.sequence() == ++in.delivered, "SDK attachment received a noncontiguous row");
                if (in.store_events) in.events.push_back(event.durable);
            } else if constexpr (std::is_same_v<E, events::Preview>) {
                require(event.preview.as_of == in.delivered, "Preview not tied to the attachment's delivered cursor");
                in.previews.push_back({event.preview.execution_id, event.preview.as_of, event.preview.epoch,
                                       std::string(event.preview.text)});
            } else if constexpr (std::is_same_v<E, events::Watching>) in.watch = event.stream;
            else if constexpr (std::is_same_v<E, events::Summary>) in.summaries.push_back(event.summary);
            else if constexpr (std::is_same_v<E, events::Pong>) {
                require(!in.pong, "duplicate/unconsumed Pong");
                in.pong = event;
            } else if constexpr (std::is_same_v<E, events::PingTimeout>) {
                throw std::runtime_error("probe censored");
            } else if constexpr (std::is_same_v<E, events::Offline> || std::is_same_v<E, events::UnknownReceipt>) {
                if (!in.revocation_cut) throw std::runtime_error(std::string(event.detail));
                if constexpr (std::is_same_v<E, events::Offline>) in.fenced = true;
            } else if constexpr (std::is_same_v<E, events::ProtocolError>) {
                throw std::runtime_error(std::string(event.detail));
            }
        }, notice);
    };
    const relmoor::Config config{.host = "127.0.0.1", .ca_file = ca, .port = static_cast<std::uint16_t>(port),
                                  .binding = id(7), .binding_version = 1, .automatic_cursor_ack = false,
                                  .reconnect = false, .instance_id = id(instance_a)};
    relmoor::Backend sdk(config, *key, callback, &inbox);
    std::unique_ptr<relmoor::Backend> sibling, replacement;
    const bool rounded_poll = std::getenv("HARNESS_LIVE_ROUNDED_POLL") != nullptr;
    struct Wakes { unsigned fd = 0, timer = 0; };
    Wakes *measured_wakes = nullptr;
    auto drive = [&](auto &&ready, const char *why) {
        const auto end = relmoor::Clock::now() + 3s;
        while (!ready()) {
            std::array<pollfd, 3> fds{};
            std::size_t count = 0;
            auto wake = end;
            for (auto *client : {&sdk, sibling.get(), replacement.get()}) {
                if (!client) continue;
                client->pump();
                fds[count++] = {client->event_fd(), POLLIN, 0};
                wake = std::min(wake, client->deadline().value_or(end));
            }
            if (ready()) return;
            const auto now = relmoor::Clock::now();
            require(now < end, why);
            const auto delay = std::max(wake - now, 0ns);
            int result;
            if (rounded_poll) {
                const auto ms = std::chrono::ceil<std::chrono::milliseconds>(delay);
                result = poll(fds.data(), count, static_cast<int>(ms.count()));
            } else {
                const auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(delay).count();
                const timespec timeout{static_cast<time_t>(ns / 1000000000), static_cast<long>(ns % 1000000000)};
                result = ppoll(fds.data(), count, &timeout, nullptr);
            }
            require(result >= 0 || errno == EINTR, "poll SDK reactors");
            if (measured_wakes && delay > 0ns) {
                measured_wakes->fd += result > 0;
                measured_wakes->timer += result == 0;
            }
        }
    };
    const auto ping_on = [&](relmoor::Backend &client, Inbox &in, unsigned n, bool datagram) {
        require(client.submit(ping(n)) == relmoor::Submit::queued, "queue SDK probe");
        drive([&] { return in.pong.has_value(); }, "probe did not complete");
        require(bytes(in.pong->request) == rid(n) && in.pong->datagram == datagram, "wrong SDK probe correlation or path");
        in.pong.reset();
    };
    drive([&] { return sdk.welcome(); }, "live SDK pairing");
    const auto &welcome = *sdk.welcome();
    require(welcome.roles() == QuicSession::client && welcome.owner_id() == bytes(id(1)) &&
        welcome.workspace_id() == bytes(id(2)) && welcome.instance_id() == bytes(id(instance_a)) &&
        (welcome.capabilities() & w::cap_datagram), "registry-scoped Welcome with DATAGRAM and signed instance");
    auto send = [&](const v2::ControlRequest &p) { require(sdk.submit(p) == relmoor::Submit::queued, "queue live request"); };
    auto reply = [&](unsigned id, const char *why, bool allow_failure = false) {
        drive([&] { return !inbox.replies.empty(); }, why);
        auto r = std::move(inbox.replies.front());
        inbox.replies.pop_front();
        require(r.request_id() == rid(id), "unexpected or premature live receipt");
        if (r.has_failure() && !allow_failure) throw std::runtime_error(r.failure().detail());
        return r;
    };

    v2::ControlRequest status;
    status.set_request_id(rid(2)); status.mutable_server_status();
    send(status);
    const auto ready = reply(2, "ServerStatus").server_status();
    require(ready.db_ready() && ready.package_version() == "0.0.1", "v2 package readiness");

    v2::ControlRequest open;
    open.set_request_id(rid(3));
    auto &o = *open.mutable_open_session();
    (*o.mutable_labels())["test"] = "held-row";
    send(open);
    const auto session = reply(3, "headless OpenSession").session();
    require(session.session_id().size() == 16 && session.session_id() != std::string(16, '\0') &&
        session.attachment_id().empty() && !session.has_parent_session_id(), "committed parentless headless session");
    auto foreign_open = open;
    foreign_open.set_request_id(rid(25));
    foreign_open.mutable_open_session()->set_credential_id(bytes(id(0xa1)));
    send(foreign_open);
    require(reply(25, "foreign credential Open", true).failure().kind() == v2::Failure::UNAUTHENTICATED,
        "Open cannot select another owner's profile");
    v2::ControlRequest foreign_prompt;
    foreign_prompt.set_request_id(rid(26));
    auto &foreign = *foreign_prompt.mutable_prompt();
    foreign.set_session_id(session.session_id());
    foreign.set_text("must not fall back to this owner's default");
    foreign.set_credential_id(bytes(id(0xa1)));
    send(foreign_prompt);
    require(reply(26, "foreign credential Prompt", true).failure().kind() == v2::Failure::UNAUTHENTICATED,
        "Prompt cannot use another owner's profile or fall back from an explicit profile");
    v2::ControlRequest list;
    list.set_request_id(rid(7));
    (*list.mutable_list_sessions()->mutable_label_filter())["test"] = "held-row";
    send(list);
    const auto matches = reply(7, "ListSessions").session_list();
    require(matches.sessions_size() == 1 && matches.sessions(0).session_id() == session.session_id() &&
        !matches.sessions(0).has_parent_session_id(), "scoped ListSessions contains the committed session");
    v2::ControlRequest watch;
    watch.set_request_id(rid(8));
    (*watch.mutable_watch_sessions()->mutable_label_filter())["test"] = "held-row";
    send(watch);
    require(reply(8, "WatchStarted").watch_started().watch_id().size() == 16, "watch identity");
    drive([&] { return !inbox.summaries.empty(); }, "WatchSessions initial summary");
    require(!inbox.summaries.front().removed() && inbox.summaries.front().summary().session_id() == session.session_id() &&
        inbox.summaries.front().summary().min_retained_sequence() == matches.sessions(0).min_retained_sequence(),
        "watch emits the committed matching session");
    v2::ControlRequest attach;
    attach.set_request_id(rid(9)); attach.mutable_attach_session()->set_session_id(session.session_id());
    send(attach);
    const auto attached = reply(9, "AttachSession").session();
    require(attached.session_id() == session.session_id() && attached.attachment_id().size() == 16 &&
        !attached.after_sequence(), "attach from sequence zero");
    require(welcome.limits().max_attachments() == 2, "live attachment capacity fixture");
    v2::ControlRequest capacity;
    capacity.set_request_id(rid(22));
    capacity.mutable_open_session()->set_attach(true);
    (*capacity.mutable_open_session()->mutable_labels())["test"] = "capacity-cut";
    auto sibling_config = config;
    sibling_config.instance_id = id(instance_b);
    sibling_config.datagrams = false;
    sibling_inbox.store_events = false;
    sibling = std::make_unique<relmoor::Backend>(sibling_config, *key, callback, &sibling_inbox);
    drive([&] { return sibling->welcome(); }, "same binding, different CLIENT instance");
    require(sibling->welcome()->instance_id() == bytes(id(instance_b)) && !sibling->welcome()->capabilities(),
            "disabled DATAGRAM or independent instance negotiation failed");
    require(sibling->submit(attach) == relmoor::Submit::queued && sibling->submit(watch) == relmoor::Submit::queued,
            "same binding and correlation IDs on a different association must be independent");
    drive([&] { return sibling_inbox.replies.size() == 2 && !sibling_inbox.summaries.empty(); }, "second attachment and watch");
    bool saw_binding = false, saw_watch = false;
    for (const auto &r : sibling_inbox.replies) {
        if (r.has_session())
            saw_binding = r.session().after_sequence() == 0 && r.session().session_id() == session.session_id() &&
                r.session().attachment_id().size() == 16 && r.session().attachment_id() != attached.attachment_id();
        else if (r.has_watch_started()) saw_watch = r.watch_started().watch_id().size() == 16;
    }
    require(saw_binding && saw_watch, "peer instances accidentally share an attachment or watch");
    send(capacity);
    require(reply(22, "attached Open at capacity", true).failure().kind() == v2::Failure::UNAVAILABLE,
        "Open must not enter the database without attachment capacity");
    sibling_inbox.replies.clear();
    sibling_inbox.summaries.clear();
    require(inbox.watch >= 0 && sdk.unwatch(inbox.watch) && !sdk.unwatch(inbox.watch) && !sdk.unwatch(0),
            "unwatch retires only the known Watch stream");
    inbox.summaries.clear();
    ping_on(*sibling, sibling_inbox, 28, false);
    for (unsigned char c : session.session_id()) std::printf("%02x", c);
    std::puts("");
    std::fflush(stdout);
    char line[32];
    require(std::fgets(line, sizeof(line), stdin) && std::string_view(line) == (split ? "locked\n" : "start\n"),
        "wait for SQL test barrier");

    v2::ControlRequest prompt;
    prompt.set_request_id(rid(4)); prompt.mutable_prompt()->set_session_id(session.session_id());
    prompt.mutable_prompt()->set_text("held-row exactly once");
    send(prompt);
    if (split) {
        ping_on(sdk, inbox, 5, true);
        require(inbox.replies.empty(), "blocked Prompt replied before entering DB wait");
        std::puts("submitted");
        std::fflush(stdout);
        require(std::fgets(line, sizeof(line), stdin) && std::string_view(line) == "blocked\n", "confirm actual DB wait");
        ping_on(sdk, inbox, 6, true);
        std::array<std::chrono::nanoseconds, 128> probes;
        std::array<Wakes, probes.size()> wakes{};
        const bool trace = std::getenv("HARNESS_LIVE_PING_TRACE") != nullptr;
        auto next_probe = relmoor::Clock::now();
        for (unsigned i = 0; i < probes.size(); ++i) {
            std::this_thread::sleep_until(next_probe);
            const auto start = relmoor::Clock::now();
            if (trace) measured_wakes = &wakes[i];
            ping_on(sdk, inbox, 100 + i, true);
            probes[i] = relmoor::Clock::now() - start;
            measured_wakes = nullptr;
            next_probe = start + 2500us;
        }
        if (trace) for (unsigned i = 0; i < probes.size(); ++i)
            std::fprintf(stderr, "lock_ping wait=%s sample=%u rtt_ns=%lld fd_wakes=%u timer_wakes=%u\n",
                         rounded_poll ? "poll" : "ppoll", i, static_cast<long long>(probes[i].count()),
                         wakes[i].fd, wakes[i].timer);
        std::ranges::sort(probes);
        require(inbox.replies.empty(), "mutation acknowledged before releasing real DB lock");
        constexpr bool sanitized = __has_feature(address_sanitizer) || __has_feature(thread_sanitizer) ||
                                   __has_feature(undefined_behavior_sanitizer) || __has_feature(memory_sanitizer);
        std::fprintf(stderr, "held DB lock: 128/128 DATAGRAM probes, p99=%lld ns (%s)\n",
                     static_cast<long long>(probes[126].count()),
                     sanitized ? "sanitizer diagnostic only" : "required < 1 ms");
        if constexpr (!sanitized)
            require(probes[126] < 1ms, "warm no-loss DATAGRAM Ping p99 under DB lock must be below 1ms");
        std::puts("pong");
        std::fflush(stdout);
        require(std::fgets(line, sizeof(line), stdin) && std::string_view(line) == "released\n", "wait for SQL release");
    }
    const auto aborted = reply(4, "aborted Prompt", true);
    require(aborted.has_failure() && aborted.failure().kind() == v2::Failure::UNAVAILABLE,
        "outer commit abort must return UNAVAILABLE");
    std::puts("fusion aborted");
    std::fflush(stdout);
    require(std::fgets(line, sizeof(line), stdin) && std::string_view(line) == "retry fusion\n",
        "wait for aborted transaction audit");
    send(prompt);
    const auto admitted = reply(4, "Prompt after retry").admitted();
    require(admitted.session_id() == session.session_id() && admitted.execution_id() > 0, "committed Prompt receipt");
    send(prompt);
    require(reply(4, "exact Prompt retry").admitted().execution_id() == admitted.execution_id(), "exact retry execution");
    std::puts("committed");
    std::fflush(stdout);
    require(std::fgets(line, sizeof(line), stdin) && std::string_view(line) == "drain\n", "wait for receipt check");
    auto &pending_events = inbox.events;
    auto event = [&] {
        drive([&] { return !pending_events.empty(); }, "session event");
        auto m = std::move(pending_events.front());
        pending_events.pop_front();
        return m;
    };
    std::uint64_t sequence = 0;
    auto durable = [&](const v2::DurableEvent &d) {
        require(d.sequence() == ++sequence && d.execution_id() == admitted.execution_id(),
                "contiguous committed events");
    };
    for (;;) {
        const auto d = event();
        durable(d);
        if (d.has_status() && d.status().phase() == v2::ExecutionStatus::INFERENCING) break;
    }
    require(pending_events.empty(), "unexpected record after the inference frontier");
    std::puts("inferencing");
    std::fflush(stdout);
    constexpr std::string_view prefix = "\x01" "é中";
    drive([&] { return !inbox.previews.empty() && sibling_inbox.delivered >= sequence; }, "Preview at committed frontier");
    const auto &preview = inbox.previews.front();
    require(preview.execution == admitted.execution_id() && preview.epoch == 1 && preview.as_of == sequence &&
            preview.text == prefix && sibling_inbox.previews.empty(), "ephemeral delta only on DATAGRAM attachment");
    std::puts("preview");
    std::fflush(stdout);
    bool final = false, usage = false;
    for (;;) {
        const auto d = event();
        durable(d);
        if (d.has_assistant_message()) {
            const std::string_view text = d.assistant_message().display_text();
            require(!final && d.assistant_message().epoch() == 1 && text.size() == w::max_display &&
                text.starts_with(prefix) && text.find_first_not_of('x', prefix.size()) == text.npos,
                "exact typed final at display ceiling");
            final = true;
        }
        if (d.has_usage()) {
            require(!usage && d.usage().input_tokens() == 29 && d.usage().output_tokens() == 13 &&
                d.usage().cached_input_tokens() == 10, "exact durable provider usage");
            usage = true;
        }
        if (d.has_status()) {
            require(d.status().phase() == v2::ExecutionStatus::COMPLETED, d.status().detail().c_str());
            break;
        }
    }
    require(final && usage, "completion must follow committed final and usage");
    v2::ControlRequest ack;
    ack.set_request_id(rid(10));
    auto *cursor = ack.mutable_cursor_ack();
    cursor->set_session_id(session.session_id());
    cursor->set_attachment_id(attached.attachment_id());
    cursor->set_sequence(sequence);
    send(ack);
    require(reply(10, "CursorAck").has_acknowledged(), "committed cursor reply");
    auto ahead = ack;
    ahead.set_request_id(rid(29)); ahead.mutable_cursor_ack()->set_sequence(sequence + 1);
    const auto pending = sdk.submit(ahead);
    require(pending == relmoor::Submit::invalid ||
            (pending == relmoor::Submit::queued && reply(29, "CursorAck past sent bound", true).has_failure()),
            "CursorAck advanced one beyond the sent frontier");
    drive([&] { return sibling_inbox.delivered == sequence &&
               std::ranges::any_of(sibling_inbox.summaries, [&](const auto &summary) {
                    return summary.summary().latest_sequence() >= sequence;
               }); }, "second attachment and its independent Watch reach the completed turn");
    require(inbox.summaries.empty() && sibling_inbox.previews.empty(),
            "retired watch or no-DATAGRAM attachment received further updates");
    watch.set_request_id(rid(30));
    send(watch);
    require(reply(30, "reopen retired watch slot").has_watch_started(), "retired watch slot was not reusable");
    std::printf("%llu\n", static_cast<unsigned long long>(sequence));
    std::fflush(stdout);

    require(std::fgets(line, sizeof(line), stdin) && std::string_view(line) == "overflow\n", "wait for typed final check");
    prompt.set_request_id(rid(11));
    prompt.mutable_prompt()->set_text("display ceiling plus one");
    send(prompt);
    const auto overflow = reply(11, "second Prompt").admitted().execution_id();
    require(overflow > admitted.execution_id(), "new execution for the overflow cut");
    for (;;) {
        const auto d = event();
        require(d.sequence() == ++sequence && d.execution_id() == overflow &&
            !d.has_assistant_message(), "oversize final cannot leak to durable history");
        if (d.has_status() && d.status().phase() == v2::ExecutionStatus::FAILED) {
            require(d.status().detail().find("display limit") != std::string::npos, "explicit display limit error");
            break;
        }
    }
    const auto watch_caught_up = [&](const Inbox &target) {
        return std::ranges::any_of(target.summaries, [&](const auto &delta) {
            return delta.summary().session_id() == session.session_id() && delta.summary().latest_sequence() >= sequence;
        });
    };
    drive([&] { return watch_caught_up(inbox) && watch_caught_up(sibling_inbox); },
          "replacement and sibling watches both observe the next turn");
    v2::ControlRequest detach;
    detach.set_request_id(rid(12));
    detach.mutable_detach_session()->set_session_id(session.session_id());
    detach.mutable_detach_session()->set_attachment_id(attached.attachment_id());
    send(detach);
    require(reply(12, "DetachSession").detached().attachment_id() == attached.attachment_id(),
        "detach only the addressed attachment");
    std::puts("overflow rejected");
    std::fflush(stdout);
    require(std::fgets(line, sizeof(line), stdin) && std::stoull(line) == sequence, "wait for archival registration");
    attach.set_request_id(rid(13));
    const auto attach_deadline = relmoor::Clock::now() + 2s;
    for (;;) {
        send(attach);
        const auto expired = reply(13, "AttachSession below retained floor", true);
        if (expired.has_failure() && expired.failure().kind() == v2::Failure::UNAVAILABLE &&
            expired.failure().retryable() && relmoor::Clock::now() < attach_deadline)
            continue; // Detached precedes the native close that frees capacity.
        require(expired.has_failure() && expired.failure().kind() == v2::Failure::CURSOR_EXPIRED &&
                expired.failure().archived() && expired.failure().min_available_sequence() == sequence + 1,
                expired.has_failure() ? expired.failure().detail().c_str() : "missing archival floor failure");
        break;
    }
    attach.set_request_id(rid(14));
    attach.mutable_attach_session()->set_after_sequence(sequence);
    send(attach);
    const auto resumed = reply(14, "AttachSession on retained floor").session();
    require(resumed.after_sequence() == sequence && resumed.min_retained_sequence() == sequence + 1 &&
        resumed.attachment_id() != attached.attachment_id(), "new attachment at retained floor");
    ack.set_request_id(rid(21));
    ack.mutable_cursor_ack()->set_sequence(sequence);
    require(sdk.submit(ack) == relmoor::Submit::invalid, "retired attachment ACK must not be routed onto its replacement");
    std::puts("stale attachment fenced");
    std::fflush(stdout);
    require(std::fgets(line, sizeof(line), stdin) && std::string_view(line) == "fenced\n",
        "wait for durable cursor audit");
    send(open);
    require(reply(3, "exact archived OpenSession").session().session_id() == session.session_id(),
        "archived OpenSession retains its original outcome");
    send(prompt);
    require(reply(11, "exact archived Prompt").admitted().execution_id() == overflow,
        "archived Prompt retains its original outcome");
    prompt.mutable_prompt()->set_text("different");
    send(prompt);
    require(reply(11, "changed archived Prompt", true).failure().kind() == v2::Failure::CONFLICT,
        "archived digest still rejects changed reuse");
    constexpr std::array failures{v2::Failure::UNAUTHENTICATED, v2::Failure::BUDGET_EXCEEDED, v2::Failure::RATE_LIMIT};
    for (unsigned i = 0; i < failures.size(); ++i) {
        v2::ControlRequest models;
        models.set_request_id(rid(15 + i));
        models.mutable_model_request();
        send(models);
        const auto failure = reply(15 + i, "provider model failure", true).failure();
        const bool rate_limited = failures[i] == v2::Failure::RATE_LIMIT;
        require(failure.kind() == failures[i] && failure.retryable() == rate_limited &&
            failure.retry_after_seconds() == (rate_limited ? 7u : 0u), "precise HTTP failure mapping");
    }
    constexpr std::array prompts{"remember me", "recall me"};
    constexpr std::array messages{"remembered", "recalled"};
    for (unsigned i = 0; i < prompts.size(); ++i) {
        prompt.set_request_id(rid(18 + i));
        prompt.mutable_prompt()->set_text(prompts[i]);
        send(prompt);
        const auto execution = reply(18 + i, "context ordering Prompt").admitted().execution_id();
        bool saw_text = false;
        for (;;) {
            const auto d = event();
            require(d.sequence() == ++sequence && d.execution_id() == execution,
                "resumed attachment received only the new committed turn");
            if (d.has_assistant_message()) {
                require(!saw_text && d.assistant_message().display_text() == messages[i], "small exact final");
                saw_text = true;
            }
            if (d.has_status() && d.status().phase() == v2::ExecutionStatus::FAILED)
                throw std::runtime_error(d.status().detail());
            if (d.has_status() && d.status().phase() == v2::ExecutionStatus::COMPLETED) break;
        }
        require(saw_text, "context turn completed without its durable display");
    }
    detach.set_request_id(rid(23));
    detach.mutable_detach_session()->set_attachment_id(resumed.attachment_id());
    send(detach);
    require(reply(23, "detach replacement").has_detached(), "detach B before retrying Open");
    status.set_request_id(rid(24));
    send(status);
    require(reply(24, "attachment retirement status").has_server_status(), "control still works after detach");
    const auto retry_deadline = std::chrono::steady_clock::now() + 2s;
    for (;;) {
        send(capacity);
        const auto retry = reply(22, "retry Open after attachment retirement", true);
        if (retry.has_session()) {
            require(retry.session().session_id() != session.session_id() &&
                    retry.session().attachment_id().size() == 16, "capacity retry did not create a new attachment");
            send(capacity);
            const auto exact = reply(22, "attached Open exact retry on incumbent stream").session();
            require(exact.session_id() == retry.session().session_id() &&
                    exact.attachment_id() == retry.session().attachment_id(), "exact Open retry rebound its live Session");
            auto changed = capacity;
            (*changed.mutable_open_session()->mutable_labels())["test"] = "changed-capacity-cut";
            const auto submit = sdk.submit(changed);
            require(submit == relmoor::Submit::invalid ||
                    (submit == relmoor::Submit::queued && reply(22, "changed attached Open", true).failure().kind() == v2::Failure::CONFLICT),
                    "changed Open reused incumbent state");
            break;
        }
        require(retry.failure().kind() == v2::Failure::UNAVAILABLE &&
                std::chrono::steady_clock::now() < retry_deadline, "closing attachment never returned capacity");
    }
    drive([&] { return sibling_inbox.delivered == sequence; }, "sibling reaches exact latest before replacement");
    const auto sibling_cursor = sibling_inbox.delivered;
    inbox.revocation_cut = true; // Replacing the exact instance may fence only this association.
    replacement = std::make_unique<relmoor::Backend>(config, *key, callback, &replacement_inbox);
    drive([&] { return replacement->welcome() && inbox.fenced; }, "replace same-binding, same-instance CLIENT");
    require(!sibling_inbox.fenced && sibling_inbox.delivered == sibling_cursor && sibling->welcome(),
            "replacing A disturbed B's active attachment or authority");
    ping_on(*sibling, sibling_inbox, 30, false);
    ping_on(*replacement, replacement_inbox, 31, true);
    std::puts("retention checked");
    std::fflush(stdout);

    require(std::fgets(line, sizeof(line), stdin) && std::string_view(line) == "revoked\n",
        "wait for committed binding revocation");
    sibling_inbox.revocation_cut = replacement_inbox.revocation_cut = true;
    prompt.set_request_id(rid(27));
    prompt.mutable_prompt()->set_text("must not be admitted after revocation");
    const auto after_revoke = replacement->submit(prompt);
    require(after_revoke == relmoor::Submit::queued || after_revoke == relmoor::Submit::not_ready,
            "unexpected post-revocation submission result");
    drive([&] { return sibling_inbox.fenced && replacement_inbox.fenced; }, "revocation must retire both independent CLIENTs");
    for (const auto &r : replacement_inbox.replies)
        require(r.request_id() == rid(27) && r.has_failure() &&
            (r.failure().kind() == v2::Failure::FORBIDDEN || r.failure().kind() == v2::Failure::UNAUTHENTICATED),
            "revoked Prompt received an authoritative result");
    std::puts("both instances fenced");
}

void live_rpc_isolation(const char *ca, const char *service, bool split) {
    Endpoint<RawDial> peer(false, true);
    auto &raw = peer.wire;
    const auto key = fixture_pairing_key();
    const auto port = std::stoul(service);
    std::string error;
    require(key && port > 0 && port <= 65535 && raw.connect("127.0.0.1", static_cast<std::uint16_t>(port), ca, error),
            "dial live RPC isolation");
    auto drive = [&](auto ready, const char *why) {
        const auto limit = monotonic_now() + 3 * NGTCP2_SECONDS;
        while (!ready()) {
            require(monotonic_now() < limit, why);
            peer.step();
            pollfd fd{peer.reactor.event_fd(), POLLIN, 0};
            require(poll(&fd, 1, 1) >= 0 || errno == EINTR, "poll raw live peer");
        }
    };
    auto record = [&](std::int64_t stream) {
        std::optional<std::string> body;
        drive([&] { return bool(body = raw.take_record(stream)); }, "live lane did not deliver its next frame");
        return std::move(*body);
    };
    auto child = [&]<class Message>(std::int64_t stream, unsigned opcode, unsigned correlation, Message &out) {
        const auto body = record(stream);
        if (body.size() >= 17 && body[0] == 6 && opcode != 6) {
            v2::Failure failure;
            if (failure.ParseFromArray(body.data() + 17, static_cast<int>(body.size() - 17)))
                throw std::runtime_error("lane correlation " + std::to_string(correlation) + ": " + failure.detail());
        }
        require(body.size() >= 17 && static_cast<unsigned char>(body[0]) == opcode &&
                body.substr(1, 16) == rid(correlation) &&
                out.ParseFromArray(body.data() + 17, static_cast<int>(body.size() - 17)), "unexpected typed lane reply");
        return body.size();
    };
    auto rpc = [&](unsigned opcode, unsigned correlation, const auto &message) {
        const auto stream = raw.open_bytes("\x04" + typed(opcode, rid(correlation), message.SerializeAsString()), true);
        require(stream > 0, "open raw live RPC");
        return stream;
    };
    auto barrier = [](std::string_view expected) {
        char line[64];
        require(std::fgets(line, sizeof(line), stdin) && line == expected, "live RPC SQL barrier");
    };
    drive([&] { return raw.connected(); }, "raw live TLS");
    w::Digest exporter;
    const auto instance = id(0x83);
    require(raw.exporter(id(7), exporter), "raw live exporter");
    emit_hello(raw, hello_request(*key, exporter, QuicSession::client, instance, 0));
    v2::Welcome welcome;
    child(0, 2, 1, welcome);
    require(welcome.instance_id() == bytes(instance), "live RPC fixture instance");

    v2::OpenSession large;
    auto &labels = *large.mutable_labels();
    labels["rpc-large"] = "yes";
    for (unsigned i = 0; i < 15; ++i) {
        auto name = "label-" + std::to_string(i);
        name.resize(64, 'x');
        labels[name] = std::string(256, 'a' + i);
    }
    v2::Session opened;
    for (unsigned i = 0; i < 33; ++i) child(rpc(3, 120 + i, large), 3, 120 + i, opened);
    v2::OpenSession target;
    (*target.mutable_labels())["rpc-live"] = "yes";
    child(rpc(3, 90, target), 3, 90, opened);
    const auto interrupted_session = opened.session_id();
    child(rpc(3, 91, target), 3, 91, opened);
    const auto admitted_session = opened.session_id();
    v2::Prompt prompt;
    prompt.set_session_id(interrupted_session);
    prompt.set_text("hold for rpc interrupt");
    v2::Admitted admitted;
    child(rpc(6, 92, prompt), 5, 92, admitted);

    v2::ListSessions list;
    (*list.mutable_label_filter())["rpc-large"] = "yes";
    const auto held = rpc(14, 93, list);
    raw.hold(held);
    v2::AttachSession attach;
    attach.set_session_id(interrupted_session);
    const auto replay = raw.open_bytes("\x01" + typed(4, rid(94), attach.SerializeAsString()), false);
    require(replay > 0, "open replay beside parked response");
    child(replay, 3, 94, opened);
    require(opened.attachment_id().size() == 16 && opened.latest_sequence() > 0, "parked list blocked replay binding");
    v2::WatchSessions watch;
    (*watch.mutable_label_filter())["rpc-live"] = "yes";
    const auto active = rpc(15, 95, watch);
    v2::WatchStarted started;
    child(active, 15, 95, started);
    drive([&] { return raw.retained(held) == 64 * 1024; }, "list must stop at real stream receive credit");
    const auto credit = raw.bidi_credit();
    const auto stopped = rpc(15, 96, watch);
    require(raw.stop(stopped), "STOP Watch before WatchStarted");

    for (const auto &session : {interrupted_session, admitted_session}) {
        for (unsigned char c : session) std::printf("%02x", c);
        std::putchar(' ');
    }
    std::printf("%llu\n", static_cast<unsigned long long>(admitted.execution_id()));
    std::fflush(stdout);
    barrier("submit\n");

    v2::Interrupt interrupt;
    interrupt.set_session_id(interrupted_session);
    interrupt.set_execution_id(admitted.execution_id());
    raw.emit_bytes(typed(8, rid(97), interrupt.SerializeAsString()));
    prompt.set_session_id(admitted_session);
    prompt.set_text("rpc committed without reply");
    const auto abandoned = rpc(6, 98, prompt);
    if (split) raw.emit_bytes(probe(99));
    peer.step();
    std::puts("queued");
    std::fflush(stdout);
    if (split) {
        barrier("blocked\n");
        require(record(0) == probe(99, true).substr(4), "locked mutations blocked reliable Ping");
        raw.emit_bytes(typed(17, rid(100), {}));
        v2::ServerStatus status;
        child(0, 16, 100, status);
        require(!status.package_version().empty(), "locked mutations blocked correlated ServerStatus");
        require(!raw.take_record(abandoned) && !raw.take_record(0) && raw.retained(held) == 64 * 1024,
                "locked mutations leaked a reply or replay escaped held credit");
        std::puts("pong");
        std::fflush(stdout);
    }
    // The driver observes both committed SQL receipts without this client
    // pumping the socket. Discard just Prompt's response, after commit.
    char id_line[48];
    require(std::fgets(id_line, sizeof(id_line), stdin), "wait for committed Prompt execution");
    const auto expected = std::stoull(id_line);
    require(expected && raw.stop(abandoned), "retire Prompt receive half after commit");
    v2::Acknowledged ack;
    child(0, 13, 97, ack);
    if (!split) {
        raw.emit_bytes(probe(99));
        require(record(0) == probe(99, true).substr(4), "single-worker probe beside held list");
        raw.emit_bytes(typed(17, rid(100), {}));
        v2::ServerStatus status;
        child(0, 16, 100, status);
        require(!status.package_version().empty(), "single-worker status beside held list");
    }
    child(rpc(6, 98, prompt), 5, 98, admitted);
    require(admitted.session_id() == admitted_session && admitted.execution_id() == expected, "retry changed committed execution");

    std::uint64_t sequence = 0;
    for (;;) {
        const auto body = record(replay);
        v2::DurableEvent row;
        require(!body.empty() && static_cast<unsigned char>(body[0]) == 0x80 &&
                row.ParseFromArray(body.data() + 1, static_cast<int>(body.size() - 1)) &&
                row.sequence() == ++sequence && row.execution_id() == interrupt.execution_id(), "noncontiguous replay during RPC pressure");
        if (row.has_status() && row.status().phase() == v2::ExecutionStatus::CANCELED) break;
    }
    for (;;) {
        const auto body = record(active);
        v2::SessionSummaryDelta delta;
        require(!body.empty() && static_cast<unsigned char>(body[0]) == 0x80 &&
                delta.ParseFromArray(body.data() + 1, static_cast<int>(body.size() - 1)), "Watch delta during RPC pressure");
        if (delta.summary().session_id() == interrupted_session && delta.summary().phase() == v2::ExecutionStatus::CANCELED) break;
    }
    require(!raw.take_record(abandoned) && !raw.take_record(stopped) && raw.retained(held) == 64 * 1024,
            "retired lanes delivered data or list escaped held credit");
    drive([&] { return raw.bidi_credit() >= credit; }, "stopped Watch did not free credit");
    raw.release();
    v2::SessionList page;
    const auto size = child(held, 14, 93, page);
    require(size > 144 * 1024 && page.sessions_size() == 32 && !page.next_page_token().empty(),
            "expected a maximum row-count page with credit-spanning labels");
    for (const auto &summary : page.sessions())
        require(summary.labels_size() == 16 && summary.labels().at("rpc-large") == "yes", "parked list lost scope or bytes");
    std::puts("exact retry, replay, watch, list");
}

void sdk_reconnect(const char *cert, const char *tls_key, const char *ca) {
    using namespace std::chrono_literals;
    Endpoint<QuicSession> server(true);
    auto &wire = server.wire;
    std::string error;
    require(wire.listen("127.0.0.1", 0, cert, tls_key, error), "listen for SDK reconnect");
    const std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> key(
        EVP_PKEY_Q_keygen(nullptr, nullptr, "ED25519"), EVP_PKEY_free);
    require(bool(key), "generate SDK reconnect fixture identity");
    struct Observed {
        unsigned ready = 0, offline = 0, bound = 0, unknown = 0, admitted = 0, watches = 0;
        unsigned opens = 0, recovered = 0;
        std::uint64_t delivered = 0;
    } seen;
    relmoor::Backend sdk({.host = "127.0.0.1", .ca_file = ca, .port = wire.port(),
                          .binding = id(7), .binding_version = 1, .request_timeout = 250ms},
        *key, [](void *opaque, const relmoor::Notice &n) {
            auto &s = *static_cast<Observed *>(opaque);
            std::visit([&](const auto &event) {
                using E = std::remove_cvref_t<decltype(event)>;
                if constexpr (std::is_same_v<E, events::Ready>) ++s.ready;
                else if constexpr (std::is_same_v<E, events::Offline>) ++s.offline;
                else if constexpr (std::is_same_v<E, events::ProtocolError>) throw std::runtime_error(std::string(event.detail));
                else if constexpr (std::is_same_v<E, events::SessionBound>) {
                    require(event.preface.after_sequence == s.delivered, "reattach from delivered cursor");
                    ++s.bound;
                } else if constexpr (std::is_same_v<E, events::Watching>) ++s.watches;
                else if constexpr (std::is_same_v<E, events::Durable>)
                    require(event.durable.sequence() == ++s.delivered && event.session == id(1), "reconnect duplicated durable delivery");
                else if constexpr (std::is_same_v<E, events::UnknownReceipt>) {
                    require(bytes(event.request) == rid(33) && !event.detail.empty(), "unknown receipt lost request or reason");
                    ++s.unknown;
                }
                else if constexpr (std::is_same_v<E, events::Receipt>) {
                    s.admitted += event.reply.has_admitted();
                    if (event.reply.has_session() && bytes(event.request) == rid(31)) {
                        ++s.opens;
                        s.recovered += event.reply.session().attachment_id().empty();
                    }
                }
            }, n);
        }, &seen);
    unsigned connections = 0, acks = 0, prompts = 0;
    v2::ControlRequest original;
    relmoor::Clock::time_point withheld_at{};
    w::Id instance{};
    std::string incomplete_request;
    const auto server_step = [&] {
        server.step();
        while (const auto n = wire.take()) {
            const auto *r = std::get_if<v2::ControlRequest>(&n->record);
            if (!r) continue;
            if (r->has_hello()) {
                w::Digest exporter;
                const auto &h = r->hello();
                const auto offered = w::validation::id_of(h.instance_id());
                require(offered != w::Id{} && (instance == w::Id{} || instance == offered) &&
                    wire.exporter(n->peer, id(7), exporter) && verify_hello(*key, exporter, h) &&
                    wire.authorize(n->peer, welcome(*r)).has_value(), "verify SDK exporter and stable instance on reconnect");
                instance = offered;
                ++connections;
                continue;
            }
            v2::ControlReply reply;
            reply.set_request_id(r->request_id());
            if (r->has_attach_session() || r->has_open_session()) {
                const auto after = r->attach_session().after_sequence();
                require(r->has_open_session() || (after == connections - 1 && r->attach_session().session_id() == bytes(id(1))),
                    "SDK must not use server latest as reconnect cursor");
                if (r->has_attach_session() && connections == 2) {
                    if (incomplete_request.empty()) {
                        incomplete_request = r->request_id();
                        withheld_at = relmoor::Clock::now();
                        continue; // Lose the first reply, not the association or its Watch.
                    }
                    require(r->request_id() != incomplete_request &&
                            relmoor::Clock::now() >= withheld_at + 100ms && seen.delivered == after,
                        "lost Session reply must expire without advancing the cursor");
                }
                const auto aid = id(static_cast<unsigned char>(10 + connections));
                auto &session = *reply.mutable_session();
                session.set_session_id(bytes(id(1))); session.set_attachment_id(bytes(aid)); session.set_workspace_id(bytes(id(2)));
                session.set_after_sequence(after); session.set_latest_sequence(after + 1);
                session.set_model("fixture"); session.set_min_retained_sequence(1);
                if (r->has_open_session() && seen.opens) {
                    if (connections > 1) session.clear_attachment_id();
                    require(wire.send(n->peer, n->stream, reply).has_value(), "exact Open replay");
                    continue;
                }
                if (r->has_attach_session()) {
                    auto empty = reply;
                    empty.mutable_session()->clear_attachment_id();
                    require(!wire.send(n->peer, n->stream, empty), "unattached successful Attach rejected without losing correlation");
                }
                require(wire.send(n->peer, n->stream, reply).has_value(), "fixture bound attachment on its request stream");
                v2::DurableEvent event;
                event.set_sequence(after + 1);
                event.set_execution_id(1);
                event.mutable_user_text()->set_text("durable");
                require(wire.send_session(n->peer, n->stream, event).has_value(), "fixture replay event");
                continue;
            } else if (r->has_watch_sessions()) {
                const auto wid = id(static_cast<unsigned char>(20 + connections));
                reply.mutable_watch_started()->set_watch_id(bytes(wid));
            } else if (r->has_cursor_ack()) {
                ++acks;
                require(r->cursor_ack().sequence() == acks && r->cursor_ack().attachment_id() ==
                    bytes(id(static_cast<unsigned char>(10 + connections))), "SDK ACK cites current attachment only");
                reply.mutable_acknowledged();
            } else if (r->has_prompt()) {
                ++prompts;
                if (prompts == 1) {
                    original = *r;
                    wire.close(n->peer); // The request reached authority; its response is lost.
                    continue;
                }
                require(prompts == 2 && original.SerializeAsString() == r->SerializeAsString(), "exact retry of unknown command");
                reply.mutable_admitted()->set_session_id(bytes(id(1)));
                reply.mutable_admitted()->set_execution_id(2);
            } else throw std::runtime_error("unexpected SDK reconnect control");
            require(wire.send(n->peer, n->stream, reply).has_value(), "send SDK reconnect reply on its request stream");
        }
    };
    const auto run = [&](auto ready, const char *what, std::chrono::seconds timeout = 3s) {
        const auto end = relmoor::Clock::now() + timeout;
        while (!ready()) {
            require(relmoor::Clock::now() < end, what);
            sdk.pump();
            server_step();
            pollfd fds[]{{sdk.event_fd(), POLLIN, 0}, {server.reactor.event_fd(), POLLIN, 0}};
            require(poll(fds, 2, 1) >= 0 || errno == EINTR, "poll SDK reconnect cut");
        }
    };
    run([&] { return seen.ready == 1; }, "initial SDK pairing");
    {
        require(last_reactor && last_reactor->event_fd() == sdk.event_fd(), "capture initialized SDK reactor");
        const int signal = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
        require(signal >= 0, "create SDK burst fixture");
        for (unsigned i = 0; i < 80; ++i) require(last_reactor->poll(signal, POLLIN), "stage 80 SDK completions");
        last_reactor->flush();
        require(!eventfd_write(signal, 1), "signal completion burst once");
        pollfd fd{sdk.event_fd(), POLLIN, 0};
        require(poll(&fd, 1, 1000) == 1, "SDK completion burst failed to wake");
        sdk.pump();
        const auto deadline = sdk.deadline();
        require(deadline && *deadline <= relmoor::Clock::now(), "SDK lost the remaining CQ batch");
        sdk.pump(); // No further wake or signal.
        for (unsigned i = 0; i < 80; ++i) require(last_reactor->poll(signal, POLLIN), "SDK failed to retire burst");
        last_reactor->flush();
        sdk.pump();
        sdk.pump();
        close(signal);
    }
    v2::ControlRequest attach, watch, prompt;
    attach.set_request_id(rid(31)); attach.mutable_open_session()->set_attach(true);
    watch.set_request_id(rid(32)); watch.mutable_watch_sessions();
    auto invalid = watch;
    invalid.set_request_id(std::string(16, '\0'));
    require(sdk.submit(invalid) == relmoor::Submit::invalid, "nil request correlation rejected permanently");
    require(sdk.submit(attach) == relmoor::Submit::queued && sdk.submit(attach) == relmoor::Submit::invalid &&
            sdk.submit(watch) == relmoor::Submit::queued,
        "queue subscribed streams");
    run([&] { return seen.watches == 1 && acks == 1; }, "first attachment timer ACK and watch");
    require(sdk.submit(attach) == relmoor::Submit::queued, "same-association Open retry");
    run([&] { return seen.opens == 2; }, "same-association Open receipt");
    require(seen.bound == 1 && !seen.recovered, "existing stream retained on exact Open replay");
    prompt.set_request_id(rid(33)); prompt.mutable_prompt()->set_session_id(bytes(id(1)));
    prompt.mutable_prompt()->set_text("exact request");
    require(sdk.submit(prompt) == relmoor::Submit::queued, "send request at disconnect cut");
    run([&] { return seen.ready == 2 && seen.watches == 2 && acks == 2; },
        "reconnect restored session, cursor and watch after a lost Session reply");
    require(seen.bound == 2 && seen.unknown == 1 && seen.offline == 1 && seen.delivered == 2 &&
        seen.admitted == 0 && sdk.submit(prompt) == relmoor::Submit::queued, "unknown is not a durable receipt");
    run([&] { return seen.admitted == 1; }, "exact retry acknowledged after reconnect");
    require(sdk.submit(attach) == relmoor::Submit::queued, "retry Open after association loss");
    run([&] { return seen.recovered == 1; }, "durable Open receipt with no attachment");
    require(seen.bound == 2 && seen.opens == 3, "recovered Open did not invent a stream");
}

void sdk_preview_loss(const char *cert, const char *key_file, const char *ca) {
    using namespace std::chrono_literals;
    using Clock = relmoor::Clock;
    constexpr unsigned cadence_frames = 12;
    constexpr auto frame_interval = std::chrono::duration_cast<std::chrono::nanoseconds>(1s) / 60;
    const std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> key(
        EVP_PKEY_Q_keygen(nullptr, nullptr, "ED25519"), EVP_PKEY_free);
    require(bool(key), "generate Preview fixture identity");
    const auto exercise = [&](bool lossy) {
        Endpoint<QuicSession> server(true);
        auto &wire = server.wire;
        std::string error;
        require(wire.listen("127.0.0.1", 0, cert, key_file, error), "listen for SDK Preview loss cut");
        relay_fixture::UdpRelay relay(wire.port());
        using Fragment = std::pair<std::uint64_t, bool>;
        struct Observed {
            struct Update { unsigned frame; std::array<char, 16> text; std::size_t size; };
            std::array<Clock::time_point, cadence_frames> offered{}, arrived{};
            std::optional<Update> latest;
            bool cadence = false, status = false;
            unsigned gaps = 0;
            std::vector<Fragment> fragments;
            std::vector<std::string> durable;
            relmoor::StreamId session = -1;
            std::uint64_t cursor = 0;
            bool pong = false, timeout = false;
        } seen;
        relmoor::Backend sdk({.host = "127.0.0.1", .ca_file = ca, .port = relay.port(),
                              .binding = id(7), .binding_version = 1, .request_timeout = 250ms,
                              .automatic_cursor_ack = false, .reconnect = false},
            *key, [](void *opaque, const relmoor::Notice &n) {
                auto &s = *static_cast<Observed *>(opaque);
                if (const auto *bound = std::get_if<events::SessionBound>(&n)) s.session = bound->stream;
                else if (const auto *d = std::get_if<events::Durable>(&n)) {
                    require(d->durable.sequence() == ++s.cursor, "loss cut durable cursor diverged");
                    s.durable.push_back(d->durable.SerializeAsString());
                } else if (const auto *p = std::get_if<events::Preview>(&n)) {
                    require(p->stream == s.session && p->preview.as_of == s.cursor &&
                            p->preview.execution_id == 1 && p->preview.epoch == 1, "stale or foreign Preview");
                    if (s.cadence) {
                        const auto sequence = p->preview.sequence;
                        require(sequence >= 6 && sequence % 2 == 0 && sequence <= 4 + 2 * cadence_frames,
                                "superseded Preview escaped before render");
                        const auto frame = static_cast<unsigned>((sequence - 6) / 2);
                        require(s.offered[frame] != Clock::time_point{} && s.arrived[frame] == Clock::time_point{} &&
                                p->preview.text.size() == 1 && p->preview.gap, "wrong cadence Preview or missing replacement gap");
                        s.arrived[frame] = Clock::now();
                        ++s.gaps;
                        auto &latest = s.latest.emplace();
                        latest.frame = frame;
                        latest.size = p->preview.text.size();
                        std::ranges::copy(p->preview.text, latest.text.begin());
                    } else s.fragments.emplace_back(p->preview.sequence, p->preview.gap);
                } else if (const auto *r = std::get_if<events::Receipt>(&n); r && r->reply.has_server_status()) {
                    require(s.cadence && !s.status && bytes(r->request) == rid(36) && r->reply.request_id() == rid(36),
                            "wrong reliable Control correlation during Preview cadence");
                    s.status = true;
                } else if (const auto *p = std::get_if<events::Pong>(&n)) {
                    require(p->datagram && bytes(p->request) == rid(35), "wrong Preview-cut Pong");
                    s.pong = true;
                } else if (const auto *p = std::get_if<events::PingTimeout>(&n)) {
                    require(p->datagram && bytes(p->request) == rid(35), "timed-out probe changed paths");
                    s.timeout = true;
                } else if (const auto *e = std::get_if<events::ProtocolError>(&n)) {
                    throw std::runtime_error(std::string(e->detail));
                }
            }, &seen);
        QuicSession::Peer peer = 0;
        relmoor::StreamId session_stream = -1;
        unsigned ping_count = 0;
        const auto durable = [&](const v2::DurableEvent &event) {
            require(wire.send_session(peer, session_stream, event).has_value(), "queue ordered durable event");
        };
        const auto drive = [&](auto done, const char *why, Clock::time_point tick = Clock::time_point::max()) {
            const auto until = Clock::now() + 2s;
            while (!done()) {
                require(Clock::now() < until, why);
                sdk.pump();
                relay.pump();
                server.step();
                relay.pump();
                bool noticed = false;
                while (auto n = wire.take()) {
                    noticed = true;
                    if (const auto *r = std::get_if<v2::ControlRequest>(&n->record)) {
                        if (r->has_hello()) {
                            w::Digest exporter;
                            require(wire.exporter(n->peer, id(7), exporter) && verify_hello(*key, exporter, r->hello()) &&
                                    wire.authorize(n->peer, welcome(*r)).has_value(), "authorize Preview peer");
                            peer = n->peer;
                        } else if (r->has_open_session()) {
                            v2::ControlReply reply;
                            reply.set_request_id(r->request_id());
                            auto &s = *reply.mutable_session();
                            s.set_session_id(bytes(id(1))); s.set_workspace_id(bytes(id(2))); s.set_attachment_id(bytes(id(5)));
                            s.set_model("fixture"); s.set_min_retained_sequence(1); s.set_latest_sequence(1);
                            session_stream = n->stream;
                            require(wire.send(peer, session_stream, reply).has_value(), "bind SDK Preview fixture");
                            v2::DurableEvent start;
                            start.set_sequence(1); start.set_execution_id(1);
                            start.mutable_user_text()->set_text("start");
                            durable(start);
                        } else if (r->has_server_status()) {
                            v2::ControlReply reply;
                            reply.set_request_id(r->request_id());
                            reply.mutable_server_status()->set_package_version("fixture");
                            require(wire.send(peer, 0, reply).has_value(), "queue reliable Control during Preview cadence");
                        }
                    } else if (const auto *p = std::get_if<QuicSession::Probe>(&n->record)) {
                        require(++ping_count == 1 && p->datagram, "negotiated probe retried or switched to reliable");
                        if (!lossy) require(wire.send_probe(peer, p->nonce, true), "queue sample Pong");
                    }
                }
                if (noticed || done()) continue;
                pollfd fds[]{{sdk.event_fd(), POLLIN, 0}, {server.reactor.event_fd(), POLLIN, 0}, {}, {}};
                relay.poll_into(fds + 2);
                auto wake = std::min(until, tick);
                if (const auto expiry = sdk.deadline()) wake = std::min(wake, *expiry);
                if (const auto expiry = wire.expiry()) wake = std::min(wake, Clock::time_point(std::chrono::nanoseconds(*expiry)));
                const auto now = Clock::now();
                if (wake <= now) continue;
                const auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(wake - now).count();
                const timespec timeout{static_cast<time_t>(ns / 1000000000), static_cast<long>(ns % 1000000000)};
                require(ppoll(fds, 4, &timeout, nullptr) >= 0 || errno == EINTR, "poll SDK Preview cut");
            }
        };
        drive([&] { return sdk.welcome() != nullptr; }, "pair SDK Preview fixture");
        v2::ControlRequest open;
        open.set_request_id(rid(34)); open.mutable_open_session()->set_attach(true);
        require(sdk.submit(open) == relmoor::Submit::queued, "queue attached Preview fixture");
        drive([&] { return seen.cursor == 1; }, "initial durable frontier");
        const auto emit = [&](std::string_view text, unsigned count, bool hold) {
            relay.hold_downstream = hold;
            require(wire.send_preview(peer, session_stream, 1, 1, 1, {.text = text}), "queue sample Preview");
            if (!hold) drive([&] { return seen.fragments.size() == count; }, "receive expected Preview");
            else {
                const auto end = relmoor::Clock::now() + 22ms;
                drive([&] { return relmoor::Clock::now() >= end; }, "capture held Preview", end);
                require(relay.held(), "fixture failed to hold downstream traffic");
                relay.hold_downstream = false;
            }
        };
        relay.duplicate_next_downstream = lossy;
        emit("one", 1, false);
        emit("two", 2, lossy);
        emit("three", lossy ? 2 : 3, false);
        if (lossy) relay.release_held();
        emit("four", 4, lossy);

        if (!lossy) {
            seen.cadence = true;
            const auto start = Clock::now();
            unsigned displayed = 0, empty = 0, last_frame = 0;
            for (unsigned frame = 0; frame < cadence_frames; ++frame) {
                if (!frame) {
                    v2::ControlRequest status;
                    status.set_request_id(rid(36));
                    status.mutable_server_status();
                    require(sdk.submit(status) == relmoor::Submit::queued, "offer reliable Control during Preview cadence");
                }
                require(wire.send_preview(peer, session_stream, 1, 1, 1, {.text = "superseded"}), "queue older Preview group");
                const char text = static_cast<char>('A' + frame);
                seen.offered[frame] = Clock::now();
                require(wire.send_preview(peer, session_stream, 1, 1, 1, {.text = {&text, 1}}), "replace unsent Preview group");
                const auto tick = start + (frame + 1) * frame_interval;
                drive([&] { return Clock::now() >= tick; }, "drive Preview between render ticks", tick);
                if (const auto update = std::exchange(seen.latest, std::nullopt)) {
                    require(update->frame <= frame && (!displayed || update->frame > last_frame) &&
                            update->size == 1 && update->text[0] == static_cast<char>('A' + update->frame),
                            "render did not consume the latest copied Preview in order");
                    last_frame = update->frame;
                    ++displayed;
                } else ++empty;
            }
            require(seen.status && displayed, "cadence must observe reliable Control and latest Preview");
            std::array<std::int64_t, cadence_frames> latency, interarrival;
            unsigned received = 0, intervals = 0;
            Clock::time_point previous{};
            for (unsigned i = 0; i < cadence_frames; ++i) if (seen.arrived[i] != Clock::time_point{}) {
                latency[received++] = std::chrono::duration_cast<std::chrono::nanoseconds>(seen.arrived[i] - seen.offered[i]).count();
                if (previous != Clock::time_point{})
                    interarrival[intervals++] = std::chrono::duration_cast<std::chrono::nanoseconds>(seen.arrived[i] - previous).count();
                previous = seen.arrived[i];
            }
            const auto p99 = [](auto values) {
                std::ranges::sort(values);
                return values.empty() ? std::int64_t{0} : values[(values.size() * 99 + 99) / 100 - 1];
            };
            std::printf("preview_cadence frames=%u received=%u displayed=%u empty_ticks=%u sequence_gaps=%u "
                        "callback_p99_ns=%ld interarrival_p99_ns=%ld frame_ns=%ld\n",
                        cadence_frames, received, displayed, empty, seen.gaps, p99(std::span(latency).first(received)),
                        p99(std::span(interarrival).first(intervals)), frame_interval.count());
        }

        require(sdk.submit(ping(35)) == relmoor::Submit::queued, "sample negotiated Ping");
        v2::DurableEvent final;
        final.set_execution_id(1); final.set_sequence(2);
        final.mutable_assistant_message()->set_epoch(1);
        final.mutable_assistant_message()->set_display_text("authoritative");
        durable(final);
        final.set_sequence(3); final.mutable_usage()->set_output_tokens(1);
        durable(final);
        final.set_sequence(4); final.mutable_status()->set_phase(v2::ExecutionStatus::COMPLETED);
        durable(final);
        drive([&] { return seen.cursor == 4; }, "durable final must not wait for Preview or Pong");
        if (lossy) relay.release_held();
        drive([&] { return seen.pong || seen.timeout; }, "report Pong or censored DATAGRAM probe");
        const std::vector<Fragment> expected = lossy ? std::vector<Fragment>{{1, false}, {3, true}} :
            std::vector<Fragment>{{1, false}, {2, false}, {3, false}, {4, false}};
        require(seen.fragments == expected && ping_count == 1 && seen.timeout == lossy && seen.pong != lossy &&
                (!lossy || relay.reordered_and_duplicated == 1), "late, duplicate, or missing Preview lost isolation");
        return seen.durable;
    };
    require(exercise(false) == exercise(true), "DATAGRAM loss changed durable final, usage, or sequence");
    std::puts("PASS: SDK Preview duplicate/reorder/stale drop, gap, probe censoring and exact durable output");
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc == 5 && std::string_view(argv[1]) == "--send-trial") {
            quic_send_trial(argv[2], argv[3], argv[4]);
            return 0;
        }
        if (argc == 5 && std::string_view(argv[1]) == "--transport-trial") {
            retained_cut(argv[2], argv[3], argv[4]);
            window_trial(argv[2], argv[3], argv[4]);
            return 0;
        }
        if (argc == 4 && (std::string_view(argv[1]) == "--live" || std::string_view(argv[1]) == "--live-single")) {
            live_server(argv[2], argv[3], std::string_view(argv[1]) == "--live");
            return 0;
        }
        if (argc == 4 && (std::string_view(argv[1]) == "--rpc-live" || std::string_view(argv[1]) == "--rpc-live-single")) {
            live_rpc_isolation(argv[2], argv[3], std::string_view(argv[1]) == "--rpc-live");
            return 0;
        }
        require(argc == 4, "usage: harness-quic-test [--transport-trial|--send-trial] CERT KEY CA | --[rpc-]live[-single] CA PORT");
        typed_round_trip(argv[1], argv[2], argv[3]);
        unauthenticated_control(argv[1], argv[2], argv[3]);
        control_pressure(argv[1], argv[2], argv[3]);
        malformed_tool(argv[1], argv[2], argv[3]);
        lane_faults(argv[1], argv[2], argv[3]);
        quic_send_cuts(argv[1], argv[2], argv[3]);
        sdk_reconnect(argv[1], argv[2], argv[3]);
        sdk_preview_loss(argv[1], argv[2], argv[3]);
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s\n", e.what());
        return 1;
    }
}
