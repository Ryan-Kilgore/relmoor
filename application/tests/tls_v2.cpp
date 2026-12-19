#include "harness.pb.h"
#include "quic/tls.hpp"
#include "wire/preface.hpp"
#include "raw_peer.hpp"
#include <optional>
#include <utility>

#include <arpa/inet.h>
#include <poll.h>
#include <unistd.h>

#include <cerrno>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <deque>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace harness;
using namespace std::chrono_literals;
namespace v2 = relmoor::wire;
using Clock = std::chrono::steady_clock;

namespace {
void require(bool ok, const char *what)
{
    if (!ok) throw std::runtime_error(what);
}

ngtcp2_tstamp timestamp()
{
    return std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now().time_since_epoch()).count();
}

struct Address {
    sockaddr_storage storage{};
    socklen_t length = sizeof(storage);
    sockaddr *addr() { return reinterpret_cast<sockaddr *>(&storage); }
    ngtcp2_addr quic() { return {addr(), length}; }
    unsigned port() const {
        return ntohs(storage.ss_family == AF_INET ? reinterpret_cast<const sockaddr_in *>(&storage)->sin_port :
                                                    reinterpret_cast<const sockaddr_in6 *>(&storage)->sin6_port);
    }
};

struct Fd {
    int fd = -1;
    ~Fd() { if (fd >= 0) close(fd); }
    Fd() = default;
    Fd(const Fd &) = delete;
    Fd &operator=(const Fd &) = delete;
};

struct Received { std::string bytes; bool fin = false; };
struct Pending { std::int64_t id; std::string data; std::size_t offset = 0; bool fin; };

class Endpoint {
public:
    Endpoint(QuicTlsContext &context, bool server, int family) : context_(context), server_(server) {
        fd_.fd = socket(family, SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
        require(fd_.fd >= 0, "loopback UDP socket");
        if (family == AF_INET) {
            auto &v4 = *reinterpret_cast<sockaddr_in *>(&local.storage);
            v4.sin_family = AF_INET;
            v4.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            local.length = sizeof(v4);
        } else {
            auto &v6 = *reinterpret_cast<sockaddr_in6 *>(&local.storage);
            v6.sin6_family = AF_INET6;
            v6.sin6_addr = in6addr_loopback;
            local.length = sizeof(v6);
        }
        require(bind(fd_.fd, local.addr(), local.length) == 0 && getsockname(fd_.fd, local.addr(), &local.length) == 0,
                "bind numeric loopback");
    }

    ~Endpoint() { if (conn) ngtcp2_conn_del(conn); }

    void dial(Address destination, const char *name, bool bad_alpn = false) {
        ngtcp2_cid initial{}, source{};
        require(quic_random_cid(initial) && quic_random_cid(source), "connection IDs");
        setup(destination, initial, source, nullptr, name);
        if (bad_alpn) {
            wrong_protocol_ = ptls_iovec_init("wrong/1", 7);
            tls.native().handshake_properties.client.negotiated_protocols.list = &wrong_protocol_;
        }
    }

    int fd() const { return fd_.fd; }
    bool transmitted() const { return tx_pos_ != 0; }

    void transmit_junk(const Address &dest) {
        const char junk[] = "not a quic initial";
        require(sendto(fd(), junk, sizeof(junk), 0, reinterpret_cast<const sockaddr *>(&dest.storage), dest.length) == sizeof(junk),
                "send invalid packet");
    }

    void queue_bytes(std::int64_t id, std::string bytes, bool fin) {
        tx_.push_back({id, std::move(bytes), 0, fin});
    }

    void pump() {
        if (error) return;
        std::array<std::uint8_t, 2048> buffer;
        for (unsigned n = 0; n < 32; ++n) {
            Address remote;
            const auto count = recvfrom(fd(), buffer.data(), buffer.size(), 0, remote.addr(), &remote.length);
            if (count < 0 && errno == EINTR) continue;
            if (count < 0 && errno == EAGAIN) break;
            require(count >= 0, "read test UDP packet");
            if (!conn) {
                ngtcp2_pkt_hd initial{};
                if (!server_ || ngtcp2_accept(&initial, buffer.data(), count) != 0 || initial.version != quic_version)
                    continue;
                ngtcp2_cid scid{};
                require(quic_random_cid(scid), "server connection ID");
                setup(remote, initial.scid, scid, &initial.dcid, nullptr);
            }
            ngtcp2_path path{local.quic(), remote.quic(), nullptr};
            ngtcp2_pkt_info info{};
            const auto rc = ngtcp2_conn_read_pkt(conn, &path, &info, buffer.data(), count, timestamp());
            if (rc && rc != NGTCP2_ERR_DISCARD_PKT) {
                error = rc;
                return;
            }
        }
        if (!conn) return;
        auto now = timestamp();
        if (ngtcp2_conn_get_expiry(conn) <= now && (error = ngtcp2_conn_handle_expiry(conn, now)) != 0) return;
        for (unsigned batch = 0; batch < 16; ++batch) {
            ngtcp2_path_storage outgoing;
            ngtcp2_path_storage_zero(&outgoing);
            ngtcp2_pkt_info info{};
            ngtcp2_ssize written = -1;
            auto *stream = tx_pos_ == tx_.size() ? nullptr : &tx_[tx_pos_];
            ngtcp2_vec data{};
            if (stream) data = {reinterpret_cast<std::uint8_t *>(stream->data.data()) + stream->offset,
                                stream->data.size() - stream->offset};
            now = timestamp();
            const auto count = ngtcp2_conn_writev_stream(conn, &outgoing.path, &info, buffer.data(), buffer.size(), &written,
                stream && stream->fin ? NGTCP2_WRITE_STREAM_FLAG_FIN : NGTCP2_WRITE_STREAM_FLAG_NONE,
                stream ? stream->id : -1, stream ? &data : nullptr, stream ? 1 : 0, now);
            if (count < 0) { error = static_cast<int>(count); return; }
            if (!count) break;
            if (stream && written >= 0 && (stream->offset += written) == stream->data.size()) ++tx_pos_;
            require(sendto(fd(), buffer.data(), count, 0, outgoing.path.remote.addr, outgoing.path.remote.addrlen) == count,
                    "write test UDP packet");
            ngtcp2_conn_update_pkt_tx_time(conn, now);
        }
    }

    std::map<std::int64_t, Received> received;
    Address local;
    ngtcp2_conn *conn = nullptr;
    QuicTlsSession tls;
    bool connected = false;
    bool fixture_accept_early = false; // Standalone issued-ticket positive control only.
    std::optional<ngtcp2_stateless_reset_token> advertised_reset;
    bool received_early = false;
    int error = 0;

private:
    void setup(Address remote, const ngtcp2_cid &dcid, const ngtcp2_cid &scid,
               const ngtcp2_cid *original, const char *name) {
        auto callbacks = quic_crypto_callbacks(server_);
        callbacks.handshake_completed = [](ngtcp2_conn *, void *opaque) -> int {
            auto &self = *static_cast<Endpoint *>(opaque);
            if (!self.tls.negotiated()) return NGTCP2_ERR_CALLBACK_FAILURE;
            self.connected = true;
            return 0;
        };
        callbacks.recv_stream_data = [](ngtcp2_conn *, std::uint32_t flags, std::int64_t stream,
            std::uint64_t offset, const std::uint8_t *data, std::size_t size, void *opaque, void *) noexcept -> int {
            auto &self = *static_cast<Endpoint *>(opaque);
            const bool early = (flags & NGTCP2_STREAM_DATA_FLAG_0RTT) != 0;
            if ((early && !self.fixture_accept_early) || (!early && !self.connected)) return NGTCP2_ERR_CALLBACK_FAILURE;
            self.received_early |= early;
            try {
                auto &received = self.received[stream];
                if (offset != received.bytes.size() || size > wire::max_body || received.bytes.size() + size > wire::max_body)
                    return NGTCP2_ERR_CALLBACK_FAILURE;
                if (size) received.bytes.append(reinterpret_cast<const char *>(data), size);
                received.fin = (flags & NGTCP2_STREAM_DATA_FLAG_FIN) != 0;
                return 0;
            } catch (...) {
                return NGTCP2_ERR_CALLBACK_FAILURE;
            }
        };
        ngtcp2_settings settings;
        ngtcp2_settings_default(&settings);
        settings.initial_ts = timestamp();
        settings.handshake_timeout = 5 * NGTCP2_SECONDS;
        ngtcp2_transport_params parameters;
        ngtcp2_transport_params_default(&parameters);
        parameters.initial_max_streams_bidi = server_ ? 1 : 0;
        parameters.initial_max_streams_uni = 2;
        parameters.initial_max_stream_data_bidi_local = parameters.initial_max_stream_data_bidi_remote = 65536;
        parameters.initial_max_stream_data_uni = 32768;
        parameters.initial_max_data = 2 * 1024 * 1024;
        parameters.max_idle_timeout = 30 * NGTCP2_SECONDS;
        ngtcp2_path path{local.quic(), remote.quic(), nullptr};
        if (original) {
            parameters.original_dcid = *original;
            parameters.original_dcid_present = 1;
            if (advertised_reset) {
                parameters.stateless_reset_token_present = 1;
                std::memcpy(parameters.stateless_reset_token, advertised_reset->data, sizeof(parameters.stateless_reset_token));
            }
        }
        const auto rc = server_ ? ngtcp2_conn_server_new(&conn, &dcid, &scid, &path, quic_version, &callbacks,
                &settings, &parameters, nullptr, this) :
            ngtcp2_conn_client_new(&conn, &dcid, &scid, &path, quic_version, &callbacks,
                &settings, &parameters, nullptr, this);
        require(rc == 0, ngtcp2_strerror(rc));
        const auto *problem = tls.attach(context_, conn, name);
        require(!problem, problem);
    }

    QuicTlsContext &context_;
    const bool server_;
    Fd fd_;
    ptls_iovec_t wrong_protocol_{};
    std::deque<Pending> tx_;
    std::size_t tx_pos_ = 0;
};

bool until(Endpoint &server, Endpoint *client, auto condition)
{
    const auto end = Clock::now() + 6s;
    if (condition()) return true;
    while (Clock::now() < end) {
        if (client) client->pump();
        server.pump();
        if (condition()) return true;
        pollfd descriptors[] = {{server.fd(), POLLIN, 0}, {client ? client->fd() : -1, POLLIN, 0}};
        const int n = poll(descriptors, 2, 1);
        require(n >= 0 || errno == EINTR, "poll test UDP endpoints");
    }
    return condition();
}

void proof(QuicTlsContext &serving, QuicTlsContext &trust, int family, const char *identity, int expected_alert,
           bool wrong_alpn = false)
{
    Endpoint server(serving, true, family), client(trust, false, family);
    client.transmit_junk(server.local);
    server.pump();
    require(!server.conn, "listener admitted initial junk");
    client.dial(server.local, identity, wrong_alpn);
    require(until(server, &client, [&] { return (server.connected && client.connected) || server.error || client.error; }),
            "loopback handshake deadline");
    if (expected_alert) {
        auto &failed = wrong_alpn ? server : client;
        require(!failed.connected && failed.error == NGTCP2_ERR_CRYPTO &&
                ngtcp2_conn_get_tls_alert(failed.conn) == expected_alert, "wrong TLS negative-control classification");
        std::printf("PASS: QUIC TLS rejected %s with alert %d\n", identity, expected_alert);
        return;
    }
    require(server.connected && client.connected, "authenticated loopback did not connect");
    std::int64_t control = -1, events = -1;
    require(ngtcp2_conn_open_bidi_stream(client.conn, &control, nullptr) == 0 && control == 0, "client control stream 0");
    require(ngtcp2_conn_open_uni_stream(server.conn, &events, nullptr) == 0 && events == 3, "independent generic server stream");
    const auto ping = raw_fixture::probe(1);
    v2::DurableEvent event;
    event.set_sequence(1);
    event.set_execution_id(1);
    event.mutable_user_text()->set_text(std::string(20000, 'e'));
    const auto update = raw_fixture::frame(std::string(1, '\x80') + event.SerializeAsString());
    client.queue_bytes(control, ping, true);
    server.queue_bytes(events, update, true);
    require(until(server,&client,[&]{return server.received[control].fin && client.received[events].fin;}) &&
            server.received[control].bytes == ping && client.received[events].bytes == update,
            "interleaved records changed");
    const auto pong = raw_fixture::probe(1, true);
    server.queue_bytes(control, pong, true);
    require(until(server, &client, [&] { return client.received[control].fin; }) &&
            client.received[control].bytes == pong, "bidirectional reply changed");
    std::printf("PASS: %s: QUIC v1 TLS, %s SAN and bidirectional split frames with two streams and FIN\n",
        identity, family == AF_INET ? "IPv4/DNS" : "IPv6");
}

struct SavedTicket {
    ptls_save_ticket_t callback{[](ptls_save_ticket_t *self, ptls_t *, ptls_iovec_t input) noexcept -> int {
        auto &entry = *reinterpret_cast<SavedTicket *>(self);
        try {
            entry.bytes.assign(input.base, input.base + input.len);
            return 0;
        } catch (...) {
            return PTLS_ERROR_NO_MEMORY;
        }
    }};
    std::vector<std::uint8_t> bytes;
};

void early_proof(const char *cert, const char *key, const char *ca, QuicTlsContext &product,
                 unsigned postgres_port = 0)
{
    // In-process test issuer, never linked into the application. An opaque
    // fixture ticket is used only across fresh associations in this test.
    ptls_encrypt_ticket_t copy_ticket{[](ptls_encrypt_ticket_t *, ptls_t *, int, ptls_buffer_t *out, ptls_iovec_t in) {
        const auto rc = ptls_buffer_reserve(out, in.len);
        if (rc != 0) return rc;
        std::memcpy(out->base + out->off, in.base, in.len);
        out->off += in.len;
        return 0;
    }};
    SavedTicket saved;
    QuicTlsContext issuer("harness"), ticket_client("harness");
    const auto *problem = issuer.listen(cert, key);
    require(!problem, problem);
    problem = ticket_client.dial(ca);
    require(!problem, problem);
    issuer.native().ticket_lifetime = 60;
    issuer.native().max_early_data_size = 16384;
    issuer.native().encrypt_ticket = &copy_ticket;
    ticket_client.native().save_ticket = &saved.callback;
    std::array<std::uint8_t, 1024> params;
    std::size_t size;
    {
        Endpoint server(issuer, true, AF_INET), client(ticket_client, false, AF_INET);
        client.dial(server.local, "localhost");
        require(until(server, &client, [&] { return server.connected && client.connected && !saved.bytes.empty(); }),
                "test-only issued 0-RTT ticket missing");
        size = ngtcp2_conn_encode_0rtt_transport_params(client.conn, params.data(), params.size());
        require(size > 0 && size <= params.size(), "remember issued QUIC transport parameters");
    }
    const auto ticket = saved.bytes;
    for (bool accept : {true, false}) {
        Endpoint server(accept ? issuer : product, true, AF_INET), client(ticket_client, false, AF_INET);
        server.fixture_accept_early = accept;
        client.dial(server.local, "localhost");
        client.tls.native().handshake_properties.client.session_ticket = ptls_iovec_init(ticket.data(), ticket.size());
        require(ngtcp2_conn_decode_and_set_0rtt_transport_params(client.conn, params.data(), size) == 0,
                "test client retained QUIC 0-RTT parameters");
        std::int64_t control = -1;
        require(ngtcp2_conn_open_bidi_stream(client.conn, &control, nullptr) == 0 && control == 0, "test early client stream");
        const auto probe = std::string(raw_fixture::control_preface) + raw_fixture::probe(1);
        client.queue_bytes(control, probe, true);
        client.pump();
        require(!client.connected && client.transmitted(), "test peer failed to emit a command before the handshake");
        require(until(server, &client, [&] { return server.connected && client.connected; }), "post-attempt handshake");
        if (accept) {
            require(server.received_early && server.received.at(control).bytes == probe, "test ticket did not enable real early data");
        } else {
            require(!server.received_early && server.received.empty() &&
                ngtcp2_conn_get_tls_early_data_rejected(client.conn), "production TLS admitted an early command");
        }
    }
    std::puts("PASS: an issued fixture ticket sent 0-RTT; product TLS rejected it and delivered no early application record");
    if (!postgres_port) return;
    Endpoint client(ticket_client, false, AF_INET);
    auto destination = client.local;
    reinterpret_cast<sockaddr_in *>(destination.addr())->sin_port = htons(postgres_port);
    client.dial(destination, "localhost");
    client.tls.native().handshake_properties.client.session_ticket = ptls_iovec_init(ticket.data(), ticket.size());
    require(ngtcp2_conn_decode_and_set_0rtt_transport_params(client.conn, params.data(), size) == 0,
            "install early peer transport parameters");
    std::int64_t control = -1;
    require(ngtcp2_conn_open_bidi_stream(client.conn, &control, nullptr) == 0 && control == 0, "early peer control");
    client.queue_bytes(control, std::string(raw_fixture::control_preface) + raw_fixture::probe(1), false);
    client.pump();
    require(!client.connected && client.transmitted(), "fixture did not send before handshake");
    require(until(client,nullptr,[&]{return client.connected;}) &&
            ngtcp2_conn_get_tls_early_data_rejected(client.conn) && client.received.empty(),
            "packaged worker accepted early data");
}

void peer_reset(const char *cert, const char *key, const char *ca)
{
    QuicTlsContext context("harness");
    require(!context.listen(cert, key), "initialize reset fixture TLS");
    Endpoint server(context, true, AF_INET), sibling(context, true, AF_INET);
    server.advertised_reset.emplace();
    require(quic_random_bytes(server.advertised_reset->data), "allocate fixture reset token");
    raw_fixture::Endpoint<raw_fixture::RawDial> client, observer;
    std::string error;
    require(client.wire.connect("localhost", server.local.port(), ca, error) &&
            observer.wire.connect("localhost", sibling.local.port(), ca, error), "connect reset fixtures");
    const auto drive = [&](auto ready, const char *detail) {
        require(until(server, &sibling, [&] {
            client.step();
            observer.step();
            return ready();
        }), detail);
    };
    drive([&] { return server.connected && sibling.connected && client.wire.connected() && observer.wire.connected(); },
          "reset fixture handshakes");
    const auto *path = ngtcp2_conn_get_path(server.conn);
    std::array<std::uint8_t, 48> random;
    random.fill(0x46);
    const auto emit = [&](int fd, const ngtcp2_stateless_reset_token &token, unsigned length) {
        std::array<std::uint8_t, 64> packet;
        require(ngtcp2_pkt_write_stateless_reset2(packet.data(), packet.size(), &token, random.data(), random.size())
                == static_cast<ngtcp2_ssize>(packet.size()), "encode fixture reset");
        require(sendto(fd, packet.data(), length, 0, path->remote.addr, path->remote.addrlen) == length,
                "send fixture reset");
    };
    auto wrong = *server.advertised_reset;
    wrong.data[0] ^= 1;
    emit(sibling.fd(), *server.advertised_reset, 64);
    emit(server.fd(), wrong, 64);
    emit(server.fd(), *server.advertised_reset, 20);
    client.wire.emit_bytes("alive");
    drive([&] { return client.wire.acknowledged(0, 5); }, "unmatched reset retired the live peer");
    emit(server.fd(), *server.advertised_reset, 64);
    drive([&] { return !client.wire.connected(); }, "addressed reset failed to retire its peer");
    observer.wire.emit_bytes("after reset");
    drive([&] { return observer.wire.acknowledged(0, 11); }, "independent association lost after reset");
    std::puts("PASS: addressed stateless reset retired one peer and independent traffic continued");
}

} // namespace

void tls_checks(const char *cert, const char *key, const char *ca, const char *other_ca, const char *other_key,
                unsigned port)
{
    QuicTlsContext server("harness"), trusted("harness"), untrusted("harness"), mismatch("harness");
    require(!server.listen(cert,key) && !trusted.dial(ca), "fixture TLS context");
    if (!port) {
        require(!untrusted.dial(other_ca) && mismatch.listen(cert,other_key), "TLS fixture key/trust mismatch");
        require(!server.native().max_early_data_size && !server.native().encrypt_ticket && !trusted.native().save_ticket,
                "product context enables early data or issues tickets");
        proof(server,trusted,AF_INET,"localhost",0);
        proof(server,trusted,AF_INET,"127.0.0.1",0);
        proof(server,trusted,AF_INET6,"::1",0);
        proof(server,untrusted,AF_INET,"localhost",PTLS_ALERT_UNKNOWN_CA);
        proof(server,trusted,AF_INET,"other.invalid",PTLS_ALERT_BAD_CERTIFICATE);
        proof(server,trusted,AF_INET6,"::2",PTLS_ALERT_BAD_CERTIFICATE);
        proof(server,trusted,AF_INET,"localhost",PTLS_ALERT_NO_APPLICATION_PROTOCOL,true);
        peer_reset(cert,key,ca);
    }
    early_proof(cert,key,ca,server,port);
}
