#pragma once

#include "reactor.hpp"
#include <arpa/inet.h>
#include <poll.h>
#include <unistd.h>
#include <cerrno>
#include <algorithm>
#include <array>
#include <deque>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>

namespace relay_fixture {
using harness::UdpAddress, harness::bind_udp;
inline void require(bool condition, const char *detail) {
    if (!condition) throw std::runtime_error(detail);
}
class UdpRelay {
public:
    explicit UdpRelay(std::uint16_t target);
    ~UdpRelay();
    static inline UdpRelay *active = nullptr;
    bool drop_initial = false, cut = false, drop_downstream = false;
    bool hold_downstream = false, duplicate_next_downstream = false;
    unsigned dropped = 0, reordered_and_duplicated = 0, to_server = 0, from_server = 0;
    std::uint16_t port() const;
    void fault_burst() { faults_ = 1; }
    std::size_t held() const noexcept { return held_.size(); }
    void release_held();
    void shape() noexcept { shaped_ = true; }
    harness::MonoTime next_release() const noexcept;
    void rebind();
    void pump();
    void poll_into(pollfd *into) const;
private:
    struct Socket {
        UdpAddress addr;
        int fd = -1;
        Socket();
        ~Socket();
        std::uint16_t port() const;
    };
    Socket front_;
    std::unique_ptr<Socket> back_;
    UdpAddress server_, client_;
    std::string delayed_;
    std::deque<std::string> held_;
    struct Packet {
        harness::MonoTime release;
        std::string bytes;
    };
    std::array<std::deque<Packet>, 2> scheduled_;
    std::array<harness::MonoTime, 2> pace_{};
    bool shaped_ = false;
    unsigned faults_ = 0;
    static void send(int fd, const UdpAddress &addr, std::string_view bytes);
    void service(Socket &source, bool upstream);
};

inline UdpRelay::Socket::Socket() {
    sockaddr_in loop{};
    loop.sin_family = AF_INET;
    loop.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.assign(reinterpret_cast<sockaddr *>(&loop), sizeof(loop));
    fd = bind_udp(addr);
    require(fd >= 0, "bind relay fixture UDP");
}
inline UdpRelay::Socket::~Socket() { if (fd >= 0) close(fd); }
inline std::uint16_t UdpRelay::Socket::port() const { return ntohs(reinterpret_cast<const sockaddr_in *>(addr.addr())->sin_port); }

inline void UdpRelay::send(int fd, const UdpAddress &addr, std::string_view bytes) {
    require(sendto(fd, bytes.data(), bytes.size(), MSG_DONTWAIT, addr.addr(), addr.length) ==
            static_cast<ssize_t>(bytes.size()), "forward fixture UDP datagram");
}
inline void UdpRelay::service(Socket &source, bool upstream) {
    for (unsigned i = 0; i < 64; ++i) {
        std::array<char, 2048> buffer;
        UdpAddress from;
        from.length = sizeof(from.storage);
        const auto n = recvfrom(source.fd, buffer.data(), buffer.size(), MSG_DONTWAIT, from.addr(), &from.length);
        if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) break;
        if (n < 0 && errno == EINTR) continue;
        require(n > 0, "read fixture UDP datagram");
        if (cut || (!upstream && drop_downstream)) continue;
        const std::string_view packet(buffer.data(), n);
        if (shaped_) {
            if (upstream) client_ = from;
            if (!client_.length) continue;
            const auto dir = unsigned(upstream);
            auto &pending = scheduled_[dir];
            require(pending.size() < 4096, "shaped relay queue overflow");
            constexpr auto delay = 10 * NGTCP2_MILLISECONDS;
            pace_[dir] = std::max(pace_[dir], harness::monotonic_now() + delay) + 80 * packet.size();
            pending.push_back({pace_[dir], std::string(packet)});
            continue;
        }
        if (upstream) {
            client_ = from;
            if (drop_initial) { drop_initial = false; ++dropped; continue; }
            send(back_->fd, server_, packet);
            ++to_server;
        } else if (client_.length) {
            if (hold_downstream) {
                require(held_.size() < 32, "held relay packet limit");
                held_.emplace_back(packet);
                continue;
            }
            if (faults_ == 1) { ++faults_; ++dropped; continue; }
            if (faults_ == 2) { ++faults_; delayed_.assign(packet); continue; }
            send(front_.fd, client_, packet);
            if (std::exchange(duplicate_next_downstream, false)) {
                send(front_.fd, client_, packet);
                ++reordered_and_duplicated;
            }
            if (faults_ == 3) {
                send(front_.fd, client_, delayed_);
                send(front_.fd, client_, delayed_);
                delayed_.clear();
                faults_ = 0;
                ++reordered_and_duplicated;
            }
            ++from_server;
        }
    }
}

inline UdpRelay::UdpRelay(std::uint16_t target) : back_(std::make_unique<Socket>()) {
    require(!active, "only one fixture relay at a time");
    server_ = front_.addr;
    reinterpret_cast<sockaddr_in *>(server_.addr())->sin_port = htons(target);
    active = this;
}
inline UdpRelay::~UdpRelay() { active = nullptr; }
inline std::uint16_t UdpRelay::port() const { return front_.port(); }
inline void UdpRelay::rebind() { back_ = std::make_unique<Socket>(); }
inline void UdpRelay::release_held() {
    hold_downstream = false;
    for (const auto &packet : held_) {
        send(front_.fd, client_, packet);
        ++from_server;
    }
    held_.clear();
}
inline harness::MonoTime UdpRelay::next_release() const noexcept {
    auto due = std::numeric_limits<harness::MonoTime>::max();
    for (const auto &pending : scheduled_)
        if (!pending.empty()) due = std::min(due, pending.front().release);
    return due;
}
inline void UdpRelay::pump() {
    service(front_, true);
    service(*back_, false);
    if (!shaped_) return;
    const auto now = harness::monotonic_now();
    for (unsigned dir = 0; dir < scheduled_.size(); ++dir) {
        auto &pending = scheduled_[dir];
        while (!pending.empty() && pending.front().release <= now) {
            send(dir ? back_->fd : front_.fd, dir ? server_ : client_, pending.front().bytes);
            if (dir) ++to_server;
            else ++from_server;
            pending.pop_front();
        }
    }
}
inline void UdpRelay::poll_into(pollfd *into) const {
    into[0] = {front_.fd, POLLIN, 0};
    into[1] = {back_->fd, POLLIN, 0};
}

} // namespace relay_fixture
