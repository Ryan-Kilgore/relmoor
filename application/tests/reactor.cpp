#include "reactor.hpp"

#include <arpa/inet.h>
#include <dirent.h>
#include <net/if.h>
#include <fcntl.h>
#include <poll.h>
#include <sys/eventfd.h>
#include <unistd.h>

#include <cerrno>
#include <algorithm>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using namespace harness;
namespace {
constexpr MonoTime ms = 1000000;
void check(bool good, const char *message)
{
    if (!good) throw std::runtime_error(message);
}

struct Fd {
    explicit Fd(int value) : fd(value) { check(fd >= 0, "open fixture file descriptor"); }
    ~Fd() { close(fd); }
    Fd(const Fd &) = delete;
    Fd &operator=(const Fd &) = delete;
    int fd;
};

UdpAddress address(int family, const char *host, std::uint16_t port = 0)
{
    UdpAddress result;
    if (family == AF_INET) {
        sockaddr_in ip{};
        ip.sin_family = AF_INET;
        ip.sin_port = htons(port);
        check(inet_pton(AF_INET, host, &ip.sin_addr) == 1 && result.assign(reinterpret_cast<sockaddr *>(&ip), sizeof(ip)), "IPv4 address");
    } else {
        sockaddr_in6 ip{};
        ip.sin6_family = AF_INET6;
        ip.sin6_port = htons(port);
        check(inet_pton(AF_INET6, host, &ip.sin6_addr) == 1 && result.assign(reinterpret_cast<sockaddr *>(&ip), sizeof(ip)), "IPv6 address");
    }
    return result;
}

std::uint16_t port(const UdpAddress &value)
{
    return ntohs(value.family() == AF_INET ? reinterpret_cast<const sockaddr_in *>(value.addr())->sin_port :
                                            reinterpret_cast<const sockaddr_in6 *>(value.addr())->sin6_port);
}

bool same(const UdpAddress &left, const UdpAddress &right)
{
    if (left.family() != right.family() || port(left) != port(right)) return false;
    if (left.family() == AF_INET)
        return reinterpret_cast<const sockaddr_in *>(left.addr())->sin_addr.s_addr == reinterpret_cast<const sockaddr_in *>(right.addr())->sin_addr.s_addr;
    return std::memcmp(&reinterpret_cast<const sockaddr_in6 *>(left.addr())->sin6_addr,
                       &reinterpret_cast<const sockaddr_in6 *>(right.addr())->sin6_addr, sizeof(in6_addr)) == 0;
}

struct Captured {
    IoToken token;
    Reactor::Op op;
    int result;
    UdpPath path{};
    std::string bytes{};
    bool more = false;
};

struct Driver {
    Reactor io;
    std::vector<Captured> completed;
    unsigned biggest = 0;
    IoToken cancel_on_receive = 0;
    int rearm_fd = -1;
    UdpAddress rearm_bound;
    Driver() {
        const auto rc = io.initialize();
        if (rc < 0) throw std::runtime_error(std::string(io.failed_operation()) + ": " + std::strerror(-rc));
    }
    bool pump() {
        const auto before = completed.size();
        const bool more = io.pump(this, [](void *context, const Reactor::Completion &source) {
            auto &driver = *static_cast<Driver *>(context);
            Captured item{source.token, source.op, source.result};
            if (source.path) item.path = *source.path;
            if (!source.bytes.empty())
                item.bytes.assign(reinterpret_cast<const char *>(source.bytes.data()), source.bytes.size());
            item.more = source.more;
            driver.completed.push_back(std::move(item));
            if (source.op == Reactor::Op::receive && source.token == driver.cancel_on_receive) {
                driver.io.cancel(source.token);
                check(!driver.io.receive(driver.rearm_fd, driver.rearm_bound, 1, 128), "receive callback rearmed borrowed storage");
            }
        });
        check(io.failure() == 0, io.failed_operation());
        const auto batch = static_cast<unsigned>(completed.size() - before);
        if (batch > biggest) biggest = batch;
        check(batch <= Reactor::batch_limit, "escaped dispatch budget");
        return more;
    }
    bool wait(unsigned millis) {
        pollfd ready{io.event_fd(), POLLIN, 0};
        int rc;
        do { rc = poll(&ready, 1, millis); } while (rc < 0 && errno == EINTR);
        check(rc >= 0 && !(ready.revents & (POLLERR | POLLHUP | POLLNVAL)), "reactor eventfd wait");
        return rc > 0;
    }
    void take(std::size_t expected) {
        const auto until = monotonic_now() + 3000 * ms;
        while (completed.size() < expected && monotonic_now() < until) {
            const auto more = pump();
            if (completed.size() < expected && !more) wait(25);
        }
        check(completed.size() == expected, "unexpected completion count or timeout");
    }
};

void saturation(Driver &driver)
{
    Fd ready(eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC));
    const auto size = driver.completed.size();
    std::vector<IoToken> tokens;
    for (unsigned i = 0; i < Reactor::normal_limit; ++i) {
        const auto id = driver.io.poll(ready.fd, POLLIN);
        check(id && (tokens.empty() || id > tokens.back()), "missing or non-monotonic SQ slot");
        tokens.push_back(id);
    }
    check(!driver.io.poll(ready.fd, POLLIN), "normal capacity exceeded");
    driver.pump();
    check(!driver.wait(20), "unready polls woke the reactor");
    check(eventfd_write(ready.fd, 1) == 0, "make all polls ready");
    driver.take(size + tokens.size());
    for (std::size_t i = size; i < driver.completed.size(); ++i) {
        const auto &c = driver.completed[i];
        check(c.op == Reactor::Op::poll && (c.result & POLLIN), "invalid poll completion status");
        auto it = std::find(tokens.begin(), tokens.end(), c.token);
        check(it != tokens.end(), "missing or duplicate poll token");
        tokens.erase(it);
    }
    check(tokens.empty() && driver.biggest > 0, "CQ saturation did not complete all operations");
    std::printf("PASS: 96 ready operations reaped; max dispatch batch=%u\n", driver.biggest);
}

void cancellation(Driver &driver)
{
    for (unsigned i = 0; i < 100; ++i) {
        const auto before = driver.completed.size();
        int fd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        check(fd >= 0, "reusable descriptor");
        const auto old = driver.io.poll(fd, POLLIN);
        check(old, "old fd poll");
        driver.pump();
        // At this cut the old target has completed in the kernel, but the
        // application has not consumed its CQE. Cancel must suppress delivery;
        // the independent cancel SQE can now return ENOENT.
        check(eventfd_write(fd, 1) == 0 && driver.wait(100), "old readiness before cancel");
        driver.io.cancel(old);
        close(fd);
        Fd replacement(eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC));
        check(replacement.fd == fd, "fixture did not reuse descriptor number");
        const auto current = driver.io.poll(replacement.fd, POLLIN);
        check(current > old && eventfd_write(replacement.fd, 1) == 0, "new readiness after cancel");
        driver.take(before + 1);
        check(driver.completed.back().token == current, "stale readiness reached the replacement fd");
        driver.io.cancel(current);
    }
    std::puts("PASS: 100 completed-before-cancel cuts with numeric FD reuse and no stale dispatch");
}

void timers(Driver &driver)
{
    const auto before = driver.completed.size();
    check(driver.io.deadline(monotonic_now() + 1000 * ms), "arm deadline");
    driver.pump();
    check(!driver.wait(25), "future deadline woke early");
    const auto start = monotonic_now();
    check(driver.io.deadline(0), "replace with overdue deadline");
    driver.take(before + 1);
    check(driver.completed.back().op == Reactor::Op::deadline && driver.completed.back().result == -ETIME,
            "absolute timeout completion");
    std::printf("PASS: monotonic deadline replaced and reaped in %.3f ms\n", (monotonic_now() - start) / double(ms));
}

void datagrams(Driver &driver, int family)
{
    const char *const host = family == AF_INET ? "127.0.0.1" : "::1";
    auto wild = address(family, family == AF_INET ? "0.0.0.0" : "::");
    auto bound = address(family, host);
    Fd receiver(bind_udp(wild)), sender(bind_udp(bound));
    const auto destination = address(family, host, port(wild));
    const auto before = driver.completed.size();
    const auto rx = driver.io.receive(receiver.fd, wild);
    check(rx != 0 && !driver.io.receive(receiver.fd, wild), "only one receive may own the buffer");
    driver.pump();
    check(!driver.wait(20), "idle UDP receive woke without a packet");
    auto tx = driver.io.reserve_send(true);
    const std::string_view packet = "fixture UDP metadata";
    check(tx.token > rx, "send lease");
    std::memcpy(tx.bytes.data(), packet.data(), packet.size());
    check(driver.io.send(tx.token, sender.fd, {bound, destination}, packet.size()), "send exact UDP record");
    driver.take(before + 2);
    for (std::size_t n = before; n < driver.completed.size(); ++n) {
        const auto &got = driver.completed[n];
        check(got.result == static_cast<int>(packet.size()), "wrong datagram byte count");
        if (got.op == Reactor::Op::receive) {
            check(got.token == rx && got.bytes == packet && got.path.local.interface &&
                  same(got.path.local, destination) && same(got.path.remote, bound), "wildcard packet-info identity");
            auto echoed = driver.io.reserve_send(false);
            check(bool(echoed), "allocate reply");
            std::memcpy(echoed.bytes.data(), packet.data(), packet.size());
            check(driver.io.send(echoed.token, receiver.fd, got.path, packet.size()), "send from received local address");
        } else check(got.op == Reactor::Op::send && got.token == tx.token, "wrong send token");
    }
    check(driver.io.receive(sender.fd, bound) != 0, "arm reply receive");
    driver.take(before + 4);
    const auto match = std::find_if(driver.completed.begin() + before + 2, driver.completed.end(), [](const auto &c) {
        return c.op == Reactor::Op::receive;
    });
    check(match != driver.completed.end() && match->bytes == packet && same(match->path.remote, destination), "wildcard reply selected wrong source");
    std::printf("PASS: IPv%d UDP exact payload, local and remote addresses plus interface via pktinfo\n", family == AF_INET ? 4 : 6);
}

void segmented_sends(Driver &driver, int family, bool disable_checksum = false)
{
    const char *host = family == AF_INET ? "127.0.0.1" : "::1";
    auto local = address(family, host), peer = address(family, host);
    Fd sender(bind_udp(local)), receiver(bind_udp(peer));
    if (disable_checksum) {
        const int enabled = 1;
        check(setsockopt(sender.fd, SOL_SOCKET, SO_NO_CHECK, &enabled, sizeof(enabled)) == 0,
              "could not force IPv4 segmentation fallback");
    }
    Fd idle(eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC));
    constexpr unsigned segments = 8, segment = 1232;
    for (bool cancel : {false, true}) {
        if (disable_checksum && !cancel) continue; // Cancel the leader on the first GSO rejection.
        const auto start = driver.completed.size();
        std::array<IoToken, segments + 1> tokens{};
        std::array<IoToken, segments - 1> polls;
        const auto enqueue = [&](unsigned index, unsigned length) {
            auto lease = driver.io.reserve_send(false);
            check(bool(lease), "missing segmented send lease");
            tokens[index] = lease.token;
            std::fill_n(lease.bytes.begin(), length, static_cast<std::uint8_t>(index + 1));
            check(driver.io.send(lease.token, sender.fd, {local, peer}, length), "segmented send rejected");
        };
        const auto length = [](unsigned index) { return index < segments - 1 ? segment : 127U; };
        for (unsigned i = 0; i < segments; ++i) {
            enqueue(i, length(i));
            if (i == segments - 1) break;
            polls[i] = driver.io.poll(idle.fd, POLLIN);
            check(polls[i] != 0, "stage unrelated operation between sends");
            if (i == 2) check(driver.io.deadline(monotonic_now() + 30000 * ms), "stage interleaved deadline");
        }
        for (auto token : polls) driver.io.cancel(token);
        check(driver.io.deadline(std::nullopt), "cancel interleaved deadline");
#ifdef HARNESS_TRANSPORT_METRICS
        const auto before = driver.io.metrics();
#endif
        driver.io.flush();
#ifdef HARNESS_TRANSPORT_METRICS
        check(driver.io.metrics().send_sqes == before.send_sqes + 1, "interleaved operation slots fragmented one send group");
#endif
        const unsigned drop = disable_checksum ? 0U : cancel ? 2U : segments + 1;
        if (cancel) driver.io.cancel(tokens[drop]);
        if (disable_checksum) enqueue(segments, length(segments)); // Pending behind rejected members.
        const auto queued = segments + static_cast<unsigned>(disable_checksum);
        driver.take(start + queued - static_cast<unsigned>(cancel));
        for (const auto &c : std::span(driver.completed).subspan(start)) {
            const auto it = std::find(tokens.begin(), tokens.end(), c.token);
            check(it != tokens.end() && it != tokens.begin() + std::min(drop, segments + 1), "invalid segment callback token");
            check(c.op == Reactor::Op::send && c.result == static_cast<int>(length(it - tokens.begin())),
                  "incorrect logical segment size");
            *it = 0;
        }
#ifdef HARNESS_TRANSPORT_METRICS
        if (disable_checksum)
            check(driver.io.metrics().send_sqes == before.send_sqes + queued, "valid followers did not retry individually");
        else
            check(driver.io.metrics().send_groups[segments] == before.send_groups[segments] + 1,
                  "ordinary cut did not deliver a multi-segment SQE");
#endif
        std::array<unsigned char, segment + 1> packet;
        for (unsigned i = disable_checksum ? 1U : 0U; i < queued; ++i) {
            const auto n = recv(receiver.fd, packet.data(), packet.size(), MSG_DONTWAIT);
            check(n == static_cast<ssize_t>(length(i)) &&
                  std::all_of(packet.begin(), packet.begin() + n, [&](auto v) { return v == i + 1; }),
                  "UDP segment boundary, bytes or FIFO order changed");
        }
        check(recv(receiver.fd, packet.data(), packet.size(), MSG_DONTWAIT) < 0 && (errno == EAGAIN || errno == EWOULDBLOCK),
              "unexpected extra UDP datagram");
        std::array<IoToken, Reactor::send_limit> reusable;
        for (auto &token : reusable) {
            token = driver.io.reserve_send(true).token;
            check(token != 0, "completed or rejected group stranded a lease");
        }
        for (auto token : reusable) driver.io.cancel(token);
    }
    std::printf("PASS: segmented sends preserve UDP records and cancellation on IPv%d\n", family == AF_INET ? 4 : 6);
}

void mixed_send_paths(Driver &driver)
{
    auto wildcard = address(AF_INET, "0.0.0.0");
    auto a = address(AF_INET, "127.0.0.1"), b = address(AF_INET, "127.0.0.2");
    Fd sender(bind_udp(wildcard)), first(bind_udp(a)), second(bind_udp(b));
    auto local_a = address(AF_INET, "127.0.0.1", port(wildcard));
    auto local_b = address(AF_INET, "127.0.0.2", port(wildcard));
    local_b.interface = if_nametoindex("lo");
    check(local_b.interface != 0, "loopback interface index");
    const std::array<UdpPath, 6> paths{{{local_a, a}, {local_a, a},
        {local_a, b}, {local_a, b}, {local_b, b}, {local_b, b}}};
    constexpr std::array<std::size_t, paths.size()> sizes{1452, 73, 1452, 1452, 1452, 97};
    std::array<IoToken, paths.size()> tokens{};
    const auto start = driver.completed.size();
    for (std::size_t i = 0; i < paths.size(); ++i) {
        auto lease = driver.io.reserve_send(false);
        check(bool(lease), "reserve mixed send");
        tokens[i] = lease.token;
        std::fill_n(lease.bytes.begin(), sizes[i], static_cast<std::uint8_t>(i + 1));
        check(driver.io.send(lease.token, sender.fd, paths[i], sizes[i]), "stage mixed send");
    }
    driver.take(start + paths.size());
    for (auto &c : std::span(driver.completed).subspan(start)) {
        const auto it = std::find(tokens.begin(), tokens.end(), c.token);
        check(it != tokens.end() && c.op == Reactor::Op::send &&
              c.result == static_cast<int>(sizes[it - tokens.begin()]), "wrong logical mixed send completion");
        *it = 0;
    }
    std::array<std::uint8_t, 1453> data;
    for (unsigned i = 0; i < paths.size(); ++i) {
        const auto fd = i < 2 ? first.fd : second.fd;
        UdpAddress from;
        from.length = sizeof(from.storage);
        const auto n = recvfrom(fd, data.data(), data.size(), MSG_DONTWAIT, from.addr(), &from.length);
        check(n == static_cast<ssize_t>(sizes[i]) && same(from, paths[i].local) &&
              std::all_of(data.begin(), data.begin() + n, [i](auto v) { return v == i + 1; }),
              "group crossed a UDP source/destination change or reordered a segment");
    }
    std::puts("PASS: segmented sends split on UDP path changes and short tails");
}

void datagram_batch(Driver &driver)
{
    auto local = address(AF_INET, "0.0.0.0");
    auto remote = address(AF_INET, "127.0.0.1");
    Fd receiver(bind_udp(local)), sender(bind_udp(remote));
    const auto destination = address(AF_INET, "127.0.0.1", port(local));
    auto put = [&](std::string_view bytes) {
        check(sendto(sender.fd, bytes.data(), bytes.size(), 0, destination.addr(), destination.length) ==
              static_cast<ssize_t>(bytes.size()), "queue datagram batch fixture");
    };
    const auto start = driver.completed.size();
    constexpr auto depth = Reactor::receive_limit;
    auto batch = driver.io.receive(receiver.fd, local, depth);
    check(batch, "arm batched receive");
    driver.pump();
    const std::string large(4096, 'a');
    put(large);
    for (unsigned i = 1; i < depth + 2; ++i) put(std::to_string(i));
    driver.take(start + depth);
    for (unsigned i = 0; i < depth; ++i) {
        const auto &got = driver.completed[start + i];
        check(got.token == batch && got.op == Reactor::Op::receive &&
              got.more == (i + 1 < depth) && got.bytes == (i ? std::to_string(i) : large) &&
              got.path.local.interface && same(got.path.local, destination) && same(got.path.remote, remote),
              "batched UDP order, payload or packet-info mismatch");
    }
    batch = driver.io.receive(receiver.fd, local, depth);
    check(batch, "rearm after full batch");
    driver.cancel_on_receive = batch;
    driver.rearm_fd = receiver.fd;
    driver.rearm_bound = local;
    driver.take(start + depth + 1);
    check(driver.completed.back().token == batch && driver.completed.back().more &&
          driver.completed.back().bytes == std::to_string(depth), "cancel during receive batch");
    driver.cancel_on_receive = 0;

    batch = driver.io.receive(receiver.fd, local, depth);
    check(batch, "rearm after cancel from callback");
    driver.pump();
    put("not drained by canceled readiness");
    check(driver.wait(100), "receive ready before cancel");
    driver.io.cancel(batch);
    IoToken replacement = 0;
    for (unsigned i = 0; i < 10 && !replacement; ++i) {
        driver.pump();
        replacement = driver.io.receive(receiver.fd, local, depth);
        if (!replacement) driver.wait(20);
    }
    check(replacement > batch, "canceled receive did not retire its readiness token");
    driver.take(start + depth + 2);
    check(driver.completed.back().token == replacement &&
          driver.completed.back().bytes == "not drained by canceled readiness" &&
          !driver.completed.back().more, "canceled readiness drained a packet");
    std::puts("PASS: bounded UDP burst and cancel before/during batched callback delivery");
}

void narrow_datagrams(Driver &driver, int family)
{
    const auto *host = family == AF_INET ? "127.0.0.1" : "::1";
    auto local = address(family, host), remote = address(family, host);
    Fd receiver(bind_udp(local)), sender(bind_udp(remote));
    const auto start = driver.completed.size();
    std::array<char, 2049> data;
    std::fill(data.begin(), data.end(), 'x');
    const auto put = [&](std::size_t n) {
        check(sendto(sender.fd, data.data(), n, 0, local.addr(), local.length) == static_cast<ssize_t>(n),
              "send narrow receive fixture datagram");
    };
    const auto arm = [&] {
        const auto token = driver.io.receive(receiver.fd, local, Reactor::receive_limit, 2048);
        check(token, "arm narrow receive");
        return token;
    };
    const auto drop = [](const Captured &c, IoToken token) {
        check(c.token == token && c.op == Reactor::Op::receive && c.result == -EMSGSIZE &&
              c.bytes.empty() && !c.path.local.length, "truncated input escaped receive completion");
    };
    auto token = arm();
    put(1200);
    put(2049);
    put(1452);
    driver.take(start + 3);
    drop(driver.completed[start + 1], token);
    for (const auto i : {0, 2}) {
        const auto &c = driver.completed[start + i];
        const auto n = i ? 1452 : 1200;
        check(c.token == token && c.result == n && c.bytes == std::string_view(data.data(), n) &&
              same(c.path.local, local) && same(c.path.remote, remote), "narrow batch changed UDP data/path");
    }
    const auto level = family == AF_INET ? IPPROTO_IP : IPPROTO_IPV6;
    const auto option = family == AF_INET ? IP_RECVTTL : IPV6_RECVHOPLIMIT;
    int on = 1;
    check(setsockopt(receiver.fd, level, option, &on, sizeof(on)) == 0, "enable additional metadata");
    token = arm();
    put(1200);
    driver.take(start + 4);
    drop(driver.completed[start + 3], token);
    on = 0;
    check(setsockopt(receiver.fd, level, option, &on, sizeof(on)) == 0, "disable additional metadata");
    token = arm();
    put(1452);
    driver.take(start + 5);
    check(driver.completed.back().token == token && driver.completed.back().result == 1452,
          "truncation poisoned next valid receive");
    std::printf("PASS: IPv%d narrow receives accept 1200/1452 bytes and drop truncated data and metadata\n",
                family == AF_INET ? 4 : 6);
}

unsigned fds()
{
    DIR *directory = opendir("/proc/self/fd");
    check(directory, "enumerate owned fds");
    unsigned result = 0;
    while (readdir(directory)) ++result;
    closedir(directory);
    return result;
}

void shutdown()
{
    Fd ready(eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC));
    auto bound = address(AF_INET, "127.0.0.1");
    Fd receiver(bind_udp(bound));
    const auto before = fds();
    const auto start = monotonic_now();
    for (unsigned times = 0; times < 12; ++times) {
        Driver d;
        check(d.io.receive(receiver.fd, bound) && d.io.poll(ready.fd, POLLIN) && d.io.deadline(monotonic_now() + 30000 * ms),
              "arm UDP, poll and timer before destroying ring");
        d.pump();
        check(d.completed.empty(), "unexpected armed shutdown completion");
    }
    check(fds() == before, "reactor shutdown leaked owned descriptors");
    std::printf("PASS: 12 rings canceled and reaped armed receive/poll/timer in %.3f ms, no FD change\n", (monotonic_now() - start) / double(ms));
}
} // namespace

int main()
{
    try {
        Driver d;
        saturation(d);
        cancellation(d);
        timers(d);
        datagrams(d, AF_INET);
        datagrams(d, AF_INET6);
        segmented_sends(d, AF_INET);
        segmented_sends(d, AF_INET6);
        mixed_send_paths(d);
        Driver fallback;
        segmented_sends(fallback, AF_INET, true);
#ifdef HARNESS_TRANSPORT_METRICS
        check(fallback.io.metrics().gso_rejections == 1, "fixture did not exercise one GSO rejection");
#endif
        narrow_datagrams(d, AF_INET);
        narrow_datagrams(d, AF_INET6);
        datagram_batch(d);
        shutdown();
        return 0;
    } catch (const std::exception &error) {
        std::fprintf(stderr, "reactor: %s\n", error.what());
        return 1;
    }
}
