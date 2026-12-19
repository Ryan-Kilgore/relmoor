#pragma once

#include "owned_handle.hpp"
#include "reactor.hpp"

#include <curl/curl.h>

#include <array>

namespace harness {
// Common policy for production transfers and the HTTPS fixture. Explicit CA
// and shorter deadlines are injected only by the standalone test driver.
bool configure_http(CURL *, const char *url, const char *protocols, long connect_ms, long request_ms,
                    const char *ca = nullptr) noexcept;

class CurlSockets {
public:
    explicit CurlSockets(Reactor &reactor) noexcept : reactor_(reactor) {}
    ~CurlSockets();
    CurlSockets(const CurlSockets &) = delete;
    CurlSockets &operator=(const CurlSockets &) = delete;

    const char *initialize() noexcept;
    void close_multi() noexcept;

    CURLMcode add(CURL *) noexcept;
    CURLMcode remove(CURL *) noexcept;
    CURLcode resume(CURL *) noexcept;
    const CURLMsg *info() noexcept;

    void complete(const Reactor::Completion &) noexcept;
    bool step(MonoTime) noexcept; // One socket or timer action; drain messages/deltas afterwards.
    void arm() noexcept;
    bool ready(MonoTime) const noexcept;
    bool failed() const noexcept { return failed_; }
    std::optional<MonoTime> deadline() const noexcept { return deadline_; }

private:
    friend struct CurlSocketsTestAccess;
    // 12 pool connections plus DNS, connect races and auxiliary wake fds.
    // Even at this limit 32 UDP sends, one receive and timers fit the ring.
    struct Interest {
        curl_socket_t fd = CURL_SOCKET_BAD;
        IoToken token = 0;
        std::uint64_t generation = 0;
        unsigned poll = 0;
        int events = 0;
    };
    Reactor &reactor_;
    OwnedHandle<CURLM, curl_multi_cleanup> multi_;
    std::array<Interest, 48> sockets_{};
    std::size_t ready_count_ = 0;
    bool interests_changed_ = false;
    std::size_t cursor_ = 0;
    std::optional<MonoTime> deadline_;
    bool global_ = false;
    bool failed_ = false;

    void invalidate(Interest &) noexcept;
    int interest(curl_socket_t, int) noexcept;
    void timer(long) noexcept;
    static int on_socket(CURL *, curl_socket_t, int, void *, void *) noexcept;
    static int on_timer(CURLM *, long, void *) noexcept;
};
} // namespace harness
