#include "raw_peer.hpp"
#include "udp_relay.hpp"

#include <cstdio>
#include <algorithm>
#include <filesystem>

void tls_checks(const char *, const char *, const char *, const char *, const char *, unsigned);

namespace {
using namespace raw_fixture;
void version_negotiation(Endpoint<qt::Transport> &server)
{
    struct Fd { int fd; ~Fd() { if (fd >= 0) close(fd); } } udp{socket(AF_INET, SOCK_DGRAM | SOCK_CLOEXEC, 0)};
    require(udp.fd >= 0, "fixture version-negotiation socket");
    sockaddr_in destination{};
    destination.sin_family = AF_INET;
    destination.sin_port = htons(server.wire.port());
    destination.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    std::array<std::uint8_t, 1200> probe{};
    constexpr std::array<std::uint8_t, 23> header{
        0xc0, 0x12, 0x34, 0x56, 0x78, 8, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 14, 15, 16};
    std::ranges::copy(header, probe.begin());
    const auto send = [&](std::size_t bytes) {
        require(sendto(udp.fd, probe.data(), bytes, 0, reinterpret_cast<const sockaddr *>(&destination),
                       sizeof(destination)) == static_cast<ssize_t>(bytes), "send fixture unsupported version");
    };
    const auto readable = [&](unsigned ms) {
        const auto until = monotonic_now() + ms * NGTCP2_MILLISECONDS;
        pollfd fds[]{{udp.fd, POLLIN, 0}, {server.reactor.event_fd(), POLLIN, 0}};
        do {
            server.step();
            require(poll(fds, 2, 1) >= 0 || errno == EINTR, "poll version negotiation");
            if (fds[0].revents & POLLIN) return true;
        } while (monotonic_now() < until);
        return false;
    };
    const auto reply = [&] {
        require(readable(1000), "missing QUIC version negotiation");
        std::array<std::uint8_t, 256> bytes;
        const auto count = recv(udp.fd, bytes.data(), bytes.size(), MSG_DONTWAIT);
        ngtcp2_version_cid decoded{};
        constexpr std::array<std::uint8_t, 4> v1{0, 0, 0, 1};
        require(count == header.size() + v1.size() &&
                ngtcp2_pkt_decode_version_cid(&decoded, bytes.data(), count, 16) == 0 &&
                decoded.version == 0 && decoded.dcidlen == 8 && decoded.scidlen == 8 &&
                std::equal(decoded.dcid, decoded.dcid + 8, header.data() + 15) &&
                std::equal(decoded.scid, decoded.scid + 8, header.data() + 6) &&
                std::equal(v1.begin(), v1.end(), bytes.data() + header.size()),
                "version negotiation did not swap fixture CIDs and advertise only QUIC v1");
    };
    send(0);
    send(header.size());
    require(!readable(100), "empty or undersized unsupported packet elicited a response");
    std::array<std::uint8_t, 2049> oversized{};
    std::ranges::copy(header, oversized.begin());
    require(sendto(udp.fd, oversized.data(), oversized.size(), 0, reinterpret_cast<const sockaddr *>(&destination),
                   sizeof(destination)) == static_cast<ssize_t>(oversized.size()), "send oversized unsupported version");
    require(!readable(100) && server.wire.receive_drops() == 1, "oversized UDP reached QUIC version negotiation");
    send(probe.size());
    reply();
    const auto version = [&](std::uint32_t value) {
        for (unsigned i = 0; i < 4; ++i) probe[1 + i] = static_cast<std::uint8_t>(value >> (24 - 8 * i));
    };
    version(NGTCP2_PROTO_VER_V2);
    probe[0] = 0xd0; // v2's long Initial codepoint.
    const auto payload = probe.size() - header.size() - 3;
    probe[header.size() + 1] = 0x40 | (payload >> 8);
    probe[header.size() + 2] = payload & 255;
    ngtcp2_pkt_hd shape{};
    require(!ngtcp2_accept(&shape, probe.data(), probe.size()) && shape.type == NGTCP2_PKT_INITIAL,
            "test did not construct a structurally valid v2 Initial");
    send(probe.size() - 1);
    require(!readable(100), "undersized v2 Initial elicited negotiation");
    send(probe.size());
    reply();
    probe[0] = 0xe0; // v2 0-RTT, not an Initial.
    send(probe.size());
    require(!readable(100), "v2 non-Initial elicited negotiation");
    version(0);
    send(probe.size());
    require(!readable(100), "inbound VN elicited negotiation");
    std::puts("PASS: empty datagram ignored; unknown and valid v2 Initial negotiated v1 only; other v2 and inbound VN ignored");
}

void churn(Endpoint<qt::Transport> &server, const char *ca) {
    const auto fds = [] {
        return std::distance(std::filesystem::directory_iterator("/proc/self/fd"), std::filesystem::directory_iterator{});
    };
    const auto original = fds();
    qt::PeerId last = 0;
    for (unsigned i = 0; i < 100; ++i) {
        Endpoint<RawDial> client;
        std::string error;
        require(client.wire.connect("127.0.0.1", server.wire.port(), ca, error), "dial churn client");
        qt::PeerId peer = 0;
        until(server, client, [&] {
            for (const auto &p : server.wire.associations())
                if (p && p->connected && !p->down && p->id > last) peer = p->id;
            return peer && client.wire.connected();
        }, "churn handshake");
        last = peer;
        server.wire.close(peer);
        until(server, client, [&] { return !client.wire.connected(); }, "churn close");
    }
    require(fds() == original, "fresh associations leaked file descriptors");
    std::puts("PASS: 100 sequential authenticated associations with monotonic IDs and stable FD count");
}
}

int main(int argc, char **argv)
{
    using namespace raw_fixture;
    if (argc != 4 && argc != 5 && argc != 6) return 2;
    try {
        if (argc == 5 || argc == 6) {
            tls_checks(argv[1], argv[2], argv[3], argv[4], argc == 6 ? argv[5] : nullptr,
                       argc == 5 ? static_cast<unsigned>(std::stoul(argv[4])) : 0);
            if (argc == 5) return 0;
        }
        harness::quic_set_idle_timeout_ms(1500);
        Endpoint<qt::Transport> server(true, qt::Config{.alpn = "harness", .peer_bidi = 1, .replenish_peer_bidi = true});
        Endpoint<RawDial> client, sibling;
        std::string error;
        require(server.wire.listen("127.0.0.1", 0, argv[1], argv[2], error), "listen");
        version_negotiation(server);
        churn(server, argv[3]);
        relay_fixture::UdpRelay relay(server.wire.port());
        relay.drop_initial = true;
        require(client.wire.connect("127.0.0.1", relay.port(), argv[3], error), "relay connect");
        const auto drive = [&](auto ready, const char *detail) {
            until(server,client,[&]{relay.pump(); sibling.step(); return ready();},detail);
        };
        drive([&]{return client.wire.connected();}, "recover lost Initial");
        require(relay.dropped == 1, "first Initial bypassed relay");
        client.wire.emit_bytes("data");
        drive([&]{return client.wire.acknowledged(0,4);}, "raw stream ACK");
        auto live = std::ranges::find_if(server.wire.associations(), [](const auto &p){return p && p->connected && !p->down && p->find(0);});
        require(live != server.wire.associations().end(), "fault stream lost its peer");
        auto &connection = **live;
        auto *stream = connection.find(0);
        require(stream != nullptr, "missing stream for fault burst");
        relay.fault_burst();
        constexpr std::size_t size = 192 * 1024;
        server.wire.queue(connection,*stream,std::pmr::string(size,'r', &server.wire.memory()),false);
        drive([&]{return stream->acked == size;}, "ACK after lost, duplicated, reordered datagrams");
        require(relay.dropped == 2 && relay.reordered_and_duplicated == 1, "fault burst did not run");
        relay.rebind();
        client.wire.emit_bytes("same stream");
        drive([&]{return client.wire.acknowledged(0,15);}, "NAT rebinding changed stream or peer");
        require(sibling.wire.connect("127.0.0.1",server.wire.port(),argv[3],error), "connect idle sibling");
        drive([&]{return sibling.wire.connected();}, "sibling handshake");
        relay.cut = true;
        drive([&]{return !client.wire.connected();}, "black-holed association did not expire");
        sibling.wire.emit_bytes("ok");
        drive([&]{return sibling.wire.acknowledged(0,2);}, "keepalive sibling lost credit after idle timeout");
        std::puts("PASS: Initial loss, reorder, duplication, rebinding and isolated idle expiry");
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s\n", e.what());
        return 1;
    }
}
