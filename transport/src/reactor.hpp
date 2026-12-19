#pragma once

#include "time.hpp"

#include <sys/socket.h>

#include <cstddef>
#include <cstdint>
#include <array>
#include <memory_resource>
#include <optional>
#include <span>

namespace harness {
using IoToken = std::uint64_t;

struct UdpAddress {
    sockaddr_storage storage{};
    socklen_t length = 0;
    unsigned interface = 0;

    sockaddr *addr() noexcept { return reinterpret_cast<sockaddr *>(&storage); }
    const sockaddr *addr() const noexcept { return reinterpret_cast<const sockaddr *>(&storage); }
    sa_family_t family() const noexcept { return storage.ss_family; }
    bool assign(const sockaddr *, socklen_t) noexcept;
};

struct UdpPath { UdpAddress local, remote; };

// Bind a nonblocking UDP socket with packet info enabled; the caller owns it.
// Returns the descriptor or negative errno. A port of zero is resolved here.
int bind_udp(UdpAddress &) noexcept;

class Reactor {
public:
    static constexpr unsigned normal_limit = 96;
    static constexpr unsigned batch_limit = 64;
    static constexpr unsigned send_limit = 32;
    static constexpr unsigned receive_limit = 8;
    static constexpr std::size_t udp_payload_capacity = 65536;

    enum class Op { receive, send, poll, deadline };
    struct Completion {
        IoToken token;
        Op op;
        int result; // Kernel result or negative errno. Short UDP sends are -EIO.
        const UdpPath *path;
        std::span<const std::uint8_t> bytes;
        bool more = false; // More datagrams for this receive token in this reap.
    };
    struct SendLease {
        IoToken token = 0;
        std::span<std::uint8_t> bytes{};
        explicit operator bool() const noexcept { return token != 0; }
    };
    using Notify = void (*)(void *, const Completion &);

    Reactor() noexcept;
    ~Reactor();
    Reactor(const Reactor &) = delete;
    Reactor &operator=(const Reactor &) = delete;

    int initialize() noexcept;
    // A failed ring may retain kernel-visible buffers until process exit.
    int initialize(std::pmr::memory_resource &) noexcept;
    int event_fd() const noexcept;
    int failure() const noexcept;
    const char *failed_operation() const noexcept;

#ifdef HARNESS_TRANSPORT_METRICS
    struct Metrics {
        std::uint64_t sqes = 0, cqes = 0, send_sqes = 0, send_packets = 0, gso_rejections = 0;
        std::uint64_t payload_truncations = 0, metadata_truncations = 0;
        std::array<std::uint64_t, 9> send_groups{};
        std::array<std::uint64_t, receive_limit + 1> receive_drain{};
        std::array<std::uint64_t, 18> packet_sizes{}; // std::bit_width(payload bytes)
    };
    const Metrics &metrics() const noexcept;
#endif

    // One readiness token owns the batch through the entire reap callback
    // chain, even after cancel from a callback. receive() within that chain
    // returns zero; rearm only after reap returns.
    IoToken receive(int fd, const UdpAddress &bound, unsigned max_datagrams = 1,
                    std::size_t packet_capacity = udp_payload_capacity) noexcept;
    SendLease reserve_send(bool priority) noexcept;
    bool send(IoToken, int fd, const UdpPath &, std::size_t) noexcept;
    IoToken poll(int fd, unsigned interest) noexcept;
    void cancel(IoToken) noexcept;
    bool deadline(std::optional<MonoTime>) noexcept;

    // Owner thread only; completion data is borrowed for the callback.
    // reap does not submit follow-ups. pump is the legacy drain/submit turn.
    bool reap(void *, Notify);
    bool pump(void *, Notify);
    bool flush() noexcept; // Submit staged operations without dispatching another batch.

private:
    struct Impl;
    Impl *impl_ = nullptr;
    std::pmr::memory_resource *memory_ = nullptr;
};
} // namespace harness
