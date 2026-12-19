#include "provider/http.hpp"
#include "provider/signal.hpp"

#include <poll.h>

#include <algorithm>
#include <cerrno>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <utility>

namespace harness {
bool configure_http(CURL *easy, const char *url, const char *protocols, long connect_ms, long request_ms,
                    const char *ca) noexcept
{
    const auto set = [easy](CURLoption option, auto value) { return curl_easy_setopt(easy, option, value) == CURLE_OK; };
    return set(CURLOPT_URL, url) && set(CURLOPT_PROTOCOLS_STR, protocols) && set(CURLOPT_FOLLOWLOCATION, 0L) &&
           set(CURLOPT_PROXY, "") && set(CURLOPT_NOSIGNAL, 1L) && set(CURLOPT_NETRC, CURL_NETRC_IGNORED) &&
           set(CURLOPT_SSL_VERIFYPEER, 1L) && set(CURLOPT_SSL_VERIFYHOST, 2L) &&
           (!ca || set(CURLOPT_CAINFO, ca)) && set(CURLOPT_CONNECTTIMEOUT_MS, connect_ms) &&
           set(CURLOPT_TIMEOUT_MS, request_ms) && set(CURLOPT_USERAGENT, "RELMOOR/" RELMOOR_MODULE_VERSION) &&
           set(CURLOPT_ACCEPT_ENCODING, "");
}

const char *CurlSockets::initialize() noexcept
{
    if (curl_global_init(CURL_GLOBAL_DEFAULT) != CURLE_OK)
        return "provider libcurl initialization failed";
    global_ = true;
    const auto *info = curl_version_info(CURLVERSION_NOW);
    constexpr int features = CURL_VERSION_ASYNCHDNS | CURL_VERSION_HTTP2 | CURL_VERSION_SSL;
    const bool compatible = info && info->version_num == LIBCURL_VERSION_NUM && (info->features & features) == features &&
                            info->ssl_version && std::string_view(info->ssl_version).starts_with("OpenSSL/3.");
    if (!compatible)
        return "provider requires pinned libcurl with OpenSSL 3, HTTP/2 and asynchronous DNS";
    multi_.reset(curl_multi_init());
    if (!multi_ || curl_multi_setopt(multi_.get(), CURLMOPT_MAX_TOTAL_CONNECTIONS, 12L) != CURLM_OK ||
        curl_multi_setopt(multi_.get(), CURLMOPT_SOCKETFUNCTION, &CurlSockets::on_socket) != CURLM_OK ||
        curl_multi_setopt(multi_.get(), CURLMOPT_SOCKETDATA, this) != CURLM_OK ||
        curl_multi_setopt(multi_.get(), CURLMOPT_TIMERFUNCTION, &CurlSockets::on_timer) != CURLM_OK ||
        curl_multi_setopt(multi_.get(), CURLMOPT_TIMERDATA, this) != CURLM_OK)
        return "provider HTTP connection pool setup failed";
    return nullptr;
}

CurlSockets::~CurlSockets()
{
    close_multi();
    if (global_) curl_global_cleanup();
}

void CurlSockets::close_multi() noexcept
{
    if (!multi_) return;
    curl_multi_setopt(multi_.get(), CURLMOPT_SOCKETFUNCTION, static_cast<curl_socket_callback>(nullptr));
    curl_multi_setopt(multi_.get(), CURLMOPT_TIMERFUNCTION, static_cast<curl_multi_timer_callback>(nullptr));
    for (auto &slot : sockets_) invalidate(slot);
    deadline_.reset();
    multi_.reset();
}

CURLMcode CurlSockets::add(CURL *easy) noexcept
{
    const WorkerSignalBlock signals;
    if (!multi_ || failed_ || !signals.active()) return CURLM_INTERNAL_ERROR;
    return curl_multi_add_handle(multi_.get(), easy);
}
CURLMcode CurlSockets::remove(CURL *easy) noexcept
{
    const auto result = curl_multi_remove_handle(multi_.get(), easy);
    if (result != CURLM_OK) failed_ = true;
    return result;
}
CURLcode CurlSockets::resume(CURL *easy) noexcept
{
    const WorkerSignalBlock signals;
    return !failed_ && signals.active() ? curl_easy_pause(easy, CURLPAUSE_CONT) : CURLE_FAILED_INIT;
}
const CURLMsg *CurlSockets::info() noexcept
{
    int remaining = 0;
    return curl_multi_info_read(multi_.get(), &remaining);
}

void CurlSockets::invalidate(Interest &slot) noexcept
{
    const auto token = slot.token;
    const auto generation = slot.generation + 1;
    ready_count_ -= slot.events != 0;
    slot = {};
    slot.generation = generation;
    reactor_.cancel(token);
}

int CurlSockets::interest(curl_socket_t fd, int action) noexcept
{
    const auto found = std::find_if(sockets_.begin(), sockets_.end(), [fd](const auto &s) { return s.fd == fd; });
    if (action == CURL_POLL_REMOVE || action == CURL_POLL_NONE) {
        if (found != sockets_.end()) invalidate(*found);
        return 0;
    }
    const unsigned mask = action == CURL_POLL_IN ? POLLIN : action == CURL_POLL_OUT ? POLLOUT :
                          action == CURL_POLL_INOUT ? POLLIN | POLLOUT : 0;
    if (!mask || fd == CURL_SOCKET_BAD) { failed_ = true; return -1; }
    if (found != sockets_.end()) {
        if (found->poll == mask) return 0;
        invalidate(*found);
        found->fd = fd;
        found->poll = mask;
        interests_changed_ = true;
        return 0;
    }
    const auto free = std::find_if(sockets_.begin(), sockets_.end(), [](const auto &s) { return s.fd == CURL_SOCKET_BAD; });
    if (free == sockets_.end()) { failed_ = true; return -1; }
    free->fd = fd;
    free->poll = mask;
    interests_changed_ = true;
    return 0;
}

void CurlSockets::timer(long ms) noexcept
{
    if (ms < 0) { deadline_.reset(); return; }
    constexpr MonoTime ns_per_ms = 1'000'000;
    const auto now = monotonic_now();
    deadline_ = now + std::min<MonoTime>(ms, (std::numeric_limits<MonoTime>::max() - 1 - now) / ns_per_ms) * ns_per_ms;
}

int CurlSockets::on_socket(CURL *, curl_socket_t fd, int action, void *opaque, void *) noexcept
{
    return static_cast<CurlSockets *>(opaque)->interest(fd, action);
}
int CurlSockets::on_timer(CURLM *, long ms, void *opaque) noexcept
{
    static_cast<CurlSockets *>(opaque)->timer(ms);
    return 0;
}

void CurlSockets::complete(const Reactor::Completion &c) noexcept
{
    if (c.op != Reactor::Op::poll || failed_) return;
    for (auto &slot : sockets_) {
        if (slot.token != c.token) continue;
        slot.token = 0;
        interests_changed_ = true;
        if (c.result < 0) {
            if (c.result != -EINTR) failed_ = true;
            return;
        }
        if (c.result & (POLLIN | POLLPRI)) slot.events |= CURL_CSELECT_IN;
        if (c.result & POLLOUT) slot.events |= CURL_CSELECT_OUT;
        if (c.result & (POLLERR | POLLHUP | POLLNVAL)) slot.events |= CURL_CSELECT_ERR;
        ready_count_ += slot.events != 0;
        return;
    }
}

bool CurlSockets::step(MonoTime now) noexcept
{
    if (!ready(now)) return false;
    curl_socket_t fd = CURL_SOCKET_TIMEOUT;
    std::uint64_t generation = 0;
    int events = 0;
    Interest *current = nullptr;
    bool timeout = false;
    // The timer participates in the same round-robin as ready sockets.
    // Repeated zero callbacks cannot starve an already-ready peer.
    const auto count = sockets_.size() + 1;
    for (std::size_t n = 0; n < count; ++n) {
        const auto i = cursor_++ % count;
        if (i == sockets_.size()) {
            if (!deadline_ || now < *deadline_) continue;
            deadline_.reset();
            timeout = true;
            break;
        }
        auto &slot = sockets_[i];
        if (!slot.events) continue;
        current = &slot;
        fd = slot.fd;
        generation = slot.generation;
        events = std::exchange(slot.events, 0);
        --ready_count_;
        interests_changed_ = true;
        break;
    }
    if (!current && !timeout) return false;
    int running = 0;
    const WorkerSignalBlock signals;
    const auto status = signals.active() ? curl_multi_socket_action(multi_.get(), fd, events, &running) : CURLM_INTERNAL_ERROR;
    if (status == CURLM_BAD_SOCKET && current) {
        if (current->fd == fd && current->generation == generation) invalidate(*current);
    } else if (status != CURLM_OK) failed_ = true;
    return true;
}

void CurlSockets::arm() noexcept
{
    if (failed_) {
        for (auto &slot : sockets_) if (slot.fd != CURL_SOCKET_BAD) invalidate(slot);
        interests_changed_ = false;
        deadline_.reset();
        return;
    }
    if (!std::exchange(interests_changed_, false)) return;
    for (auto &slot : sockets_) if (slot.fd != CURL_SOCKET_BAD && !slot.token && !slot.events) {
        slot.token = reactor_.poll(slot.fd, slot.poll);
        interests_changed_ |= !slot.token;
    }
}

bool CurlSockets::ready(MonoTime now) const noexcept
{
    return !failed_ && (ready_count_ || (deadline_ && now >= *deadline_));
}
} // namespace harness
