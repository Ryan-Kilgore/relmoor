#include "provider/http.hpp"

#include <arpa/inet.h>
#include <poll.h>
#include <sys/socket.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <cstdio>
#include <memory>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace harness {
// Read-only access to the adapter's actual kernel-poll token. No test hook is
// executed by the production adapter.
struct CurlSocketsTestAccess {
    struct Socket { curl_socket_t fd = CURL_SOCKET_BAD; IoToken token = 0; unsigned poll = 0; unsigned count = 0; };
    static Socket socket(const CurlSockets &sockets) {
        Socket result;
        for (const auto &slot : sockets.sockets_) {
            if (slot.fd == CURL_SOCKET_BAD) continue;
            result.fd = slot.fd;
            result.token = slot.token;
            result.poll = slot.poll;
            ++result.count;
        }
        return result;
    }
};
}

namespace {
using namespace harness;
constexpr MonoTime ms = 1'000'000;
constexpr std::size_t body_limit = 128 * 1024;

void require(bool condition, const char *detail)
{
    if (!condition) throw std::runtime_error(detail);
}

// The application may create interests; arm must see them before this turn's
// flush. The early-arm variant below deliberately violates that ordering.
void application_then_arm(auto application, auto arm, bool early_arm = false)
{
    if (early_arm) arm();
    application();
    if (!early_arm) arm();
}

bool socket_phase_gate(bool early_arm)
{
    struct Listener {
        int fd = -1;
        ~Listener() { if (fd >= 0) close(fd); }
    } listener;
    listener.fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    require(listener.fd >= 0, "create phase gate listener");
    sockaddr_in address{};
    address.sin_family = AF_INET;
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    require(bind(listener.fd, reinterpret_cast<sockaddr *>(&address), sizeof(address)) == 0 &&
            listen(listener.fd, 4) == 0, "bind phase gate listener");
    socklen_t address_size = sizeof(address);
    require(getsockname(listener.fd, reinterpret_cast<sockaddr *>(&address), &address_size) == 0,
            "read phase gate listener address");
    const auto url = "http://127.0.0.1:" + std::to_string(ntohs(address.sin_port)) + "/";

    Reactor reactor;
    require(reactor.initialize() == 0, reactor.failed_operation());
    using Easy = std::unique_ptr<CURL, decltype(&curl_easy_cleanup)>;
    Easy previous(curl_easy_init(), curl_easy_cleanup), replacement(curl_easy_init(), curl_easy_cleanup);
    require(previous && replacement && configure_http(previous.get(), url.c_str(), "http", 3000, 4000) &&
            configure_http(replacement.get(), url.c_str(), "http", 3000, 4000), "configure phase gate transfers");
    CurlSockets sockets(reactor);
    const auto *fault = sockets.initialize();
    require(!fault, fault);
    require(sockets.add(previous.get()) == CURLM_OK, "add phase gate previous transfer");

    application_then_arm([&] {
        require(sockets.remove(previous.get()) == CURLM_OK, "remove phase gate previous transfer");
        require(sockets.add(replacement.get()) == CURLM_OK, "add phase gate replacement");
        // Drive curl's staged timer inside the application phase so its real
        // replacement connect socket exists before the turn's arm and flush.
        require(sockets.step(monotonic_now()), "start phase gate replacement socket");
        require(!sockets.failed(), "phase gate curl failure");
    }, [&] { sockets.arm(); }, early_arm);

    const auto armed = CurlSocketsTestAccess::socket(sockets);
    require(armed.count == 1 && armed.fd != CURL_SOCKET_BAD && (armed.poll & POLLOUT),
            "replacement did not publish one connect socket");
    require(early_arm ? armed.token == 0 : armed.token != 0, "wrong replacement socket arm phase");
    pollfd connect_event{armed.fd, POLLOUT, 0};
    require(poll(&connect_event, 1, 5000) > 0 && (connect_event.revents & POLLOUT),
            "replacement connect socket did not become writable");
    reactor.flush();
    require(!reactor.failure(), "flush phase gate reactor");
    if (!early_arm) {
        pollfd event{reactor.event_fd(), POLLIN, 0};
        require(poll(&event, 1, 5000) > 0, "replacement socket did not wake reactor");
    }
    struct Observation { CurlSockets *sockets; IoToken expected; bool matched = false; unsigned count = 0; }
        observation{&sockets, armed.token};
    reactor.reap(&observation, [](void *opaque, const Reactor::Completion &completion) {
        auto &seen = *static_cast<Observation *>(opaque);
        ++seen.count;
        seen.matched |= completion.token == seen.expected && completion.op == Reactor::Op::poll &&
                        completion.result > 0 && (completion.result & POLLOUT) != 0;
        seen.sockets->complete(completion);
    });
    require(!reactor.failure(), "reap phase gate reactor");
    // No reactor timer or previous socket was armed: the only possible first
    // completion is this replacement's token, not an old wake or timeout.
    if (early_arm) require(observation.count == 0, "early arm submitted an unexpected operation");
    require(sockets.remove(replacement.get()) == CURLM_OK, "remove phase gate replacement");
    return armed.token != 0 && observation.count == 1 && observation.matched;
}

struct Request {
    CURL *easy = curl_easy_init();
    curl_slist *resolve = nullptr;
    bool active = false, completed = false, canceled = false;
    bool allow_pause = false, paused_once = false, paused = false;
    CURLcode result = CURLE_FAILED_INIT;
    std::string body, connection, tls, retry;
    long status = 0, version = 0;
    std::size_t max_callback = 0;

    ~Request() {
        if (easy) curl_easy_cleanup(easy);
        curl_slist_free_all(resolve);
    }
    static std::size_t write(char *data, std::size_t size, std::size_t count, void *opaque) noexcept {
        auto &self = *static_cast<Request *>(opaque);
        const auto n = size * count;
        if (self.allow_pause && !self.paused_once && !self.body.empty()) {
            self.paused = self.paused_once = true;
            return CURL_WRITEFUNC_PAUSE;
        }
        if (n > body_limit - self.body.size()) return 0;
        try {
            self.body.append(data, n);
            self.max_callback = std::max(self.max_callback, n);
            return n;
        } catch (...) { return 0; }
    }
    static std::size_t header(char *data, std::size_t size, std::size_t count, void *opaque) noexcept {
        auto &self = *static_cast<Request *>(opaque);
        const auto n = size * count;
        std::string_view line(data, n);
        constexpr std::array<std::string_view, 3> names{"x-fixture-connection: ", "x-fixture-tls: ", "retry-after: "};
        const std::array<std::string *, 3> values{&self.connection, &self.tls, &self.retry};
        try {
            for (std::size_t i = 0; i < names.size(); ++i) if (line.starts_with(names[i]) && line.ends_with("\r\n"))
                *values[i] = line.substr(names[i].size(), line.size() - names[i].size() - 2);
            return n;
        } catch (...) { return 0; }
    }
};

class Driver {
public:
    Driver() : sockets(reactor) {
        require(reactor.initialize() == 0, reactor.failed_operation());
        const auto *fault = sockets.initialize();
        require(!fault, fault);
    }
    ~Driver() {
        for (auto &r : requests) if (r->active && sockets.remove(r->easy) != CURLM_OK) break;
        sockets.close_multi();
    }
    Request &start(const std::string &url, const char *ca, long duration = 4000,
                   bool pause = false, const char *local_route = nullptr) {
        auto &request = *requests.emplace_back(std::make_unique<Request>());
        require(request.easy && configure_http(request.easy, url.c_str(), "https", 3000, duration, ca),
                "configure HTTPS fixture easy handle");
        auto set = [&](CURLoption option, auto val) { return curl_easy_setopt(request.easy, option, val) == CURLE_OK; };
        require(set(CURLOPT_WRITEDATA, &request) && set(CURLOPT_WRITEFUNCTION, &Request::write) &&
                set(CURLOPT_HEADERDATA, &request) && set(CURLOPT_HEADERFUNCTION, &Request::header), "fixture callbacks");
        if (local_route) {
            request.resolve = curl_slist_append(nullptr, local_route);
            require(request.resolve && set(CURLOPT_RESOLVE, request.resolve), "route wrong identity to loopback");
        }
        request.allow_pause = pause;
        require(sockets.add(request.easy) == CURLM_OK, "add HTTPS fixture transfer");
        request.active = true;
        return request;
    }
    void cancel(Request &r) {
        require(r.active && !r.completed, "cancel requires active transfer");
        require(sockets.remove(r.easy) == CURLM_OK, "cannot detach canceled HTTP fixture transfer");
        r.active = false;
        r.canceled = true;
    }
    void resume(Request &r) {
        require(r.active && r.paused, "resume requires active paused transfer");
        r.paused = false;
        require(sockets.resume(r.easy) == CURLE_OK, "resume streaming HTTP/2 transfer");
        drain();
    }
    void wait(auto condition, const char *detail) {
        const auto end = monotonic_now() + 5000 * ms;
        while (!condition()) {
            const bool more = turn(end, [] {});
            if (condition() || more || sockets.ready(monotonic_now())) continue;
            pollfd event{reactor.event_fd(), POLLIN, 0};
            require(poll(&event, 1, 5000) > 0, detail);
        }
    }

    Request &replace_in_application(Request &previous, const std::string &url, const char *ca) {
        require(socket_phase_gate(false), "application-phase socket missed first flush/reap");
        require(!socket_phase_gate(true), "early socket arm unexpectedly passed phase gate");
        const auto before = poll_completions;
        const auto end = monotonic_now() + 5000 * ms;
        Request *replacement = nullptr;
        turn(end, [&] {
            cancel(previous);
            replacement = &start(url, ca);
            require(sockets.deadline().has_value(), "adding a transfer did not stage a curl deadline");
        });
        pollfd event{reactor.event_fd(), POLLIN, 0};
        require(poll(&event, 1, 5000) > 0, "application-phase replacement did not wake the submitted turn");
        wait([&] { return replacement->completed; }, "replacement HTTP/2 request did not complete");
        require(poll_completions > before, "replacement made no progress through real socket readiness");
        return *replacement;
    }
private:
    Reactor reactor;
    CurlSockets sockets;
    std::vector<std::unique_ptr<Request>> requests;
    unsigned poll_completions = 0;

    bool turn(MonoTime end, auto application) {
        auto now = monotonic_now();
        require(now < end, "curl fixture turn deadline");
        const bool more = reactor.reap(this, [](void *self, const Reactor::Completion &c) {
            auto &driver = *static_cast<Driver *>(self);
            if (c.op == Reactor::Op::poll && c.result > 0) ++driver.poll_completions;
            driver.sockets.complete(c);
        });
        for (unsigned i = 0; i < 8 && sockets.step(now); ++i) { drain(); now = monotonic_now(); }
        require(!reactor.failure() && !sockets.failed(), "curl reactor structural failure");
        application_then_arm(application, [&] { sockets.arm(); });
        require(reactor.deadline(std::min(end, sockets.deadline().value_or(end))), "curl fixture timer");
        return reactor.flush() || more;
    }

    void drain() {
        while (const auto *message = sockets.info()) {
            if (message->msg != CURLMSG_DONE) continue;
            auto found = std::find_if(requests.begin(), requests.end(), [&](const auto &r) {
                return r->active && r->easy == message->easy_handle;
            });
            require(found != requests.end(), "completion for a retired HTTPS transfer");
            auto &r = **found;
            r.result = message->data.result;
            require(curl_easy_getinfo(r.easy, CURLINFO_RESPONSE_CODE, &r.status) == CURLE_OK &&
                    curl_easy_getinfo(r.easy, CURLINFO_HTTP_VERSION, &r.version) == CURLE_OK, "curl response metadata");
            require(sockets.remove(r.easy) == CURLM_OK, "cannot detach completed HTTP fixture transfer");
            r.active = false;
            r.completed = true;
        }
    }
};

void successful(const Request &request, long status, const std::string &connection)
{
    require(request.completed && request.result == CURLE_OK, curl_easy_strerror(request.result));
    require(request.status == status && request.version == CURL_HTTP_VERSION_2_0 && request.tls == "TLSv1.3" &&
            !connection.empty() && request.connection == connection, "wrong HTTP status, ALPN, TLS or connection reuse");
}

void exercise(const std::string &port, const char *ca, const char *wrong_ca)
{
    Driver driver;
    const std::string base = "https://localhost:" + port;
    auto &first = driver.start(base + "/id", ca);
    driver.wait([&] { return first.completed; }, "initial HTTP/2 request");
    successful(first, 200, first.connection);
    require(first.body == "fixture-id", "initial HTTP/2 body");

    auto &hold = driver.start(base + "/hold", ca);
    auto &stream = driver.start(base + "/stream", ca, 4000, true);
    driver.wait([&] { return hold.body == "ready" && stream.paused; }, "did not multiplex hold and paused streaming");
    const auto received_before_pause = stream.body.size();
    require(received_before_pause < body_limit && hold.connection == first.connection && stream.connection == first.connection,
            "paused and held transfers did not share HTTP/2 association");
    auto &replacement = driver.replace_in_application(hold, base + "/turn", ca);
    successful(replacement, 200, first.connection);
    require(replacement.body == first.body, "replacement request lost its first response");
    driver.resume(stream);
    driver.wait([&] { return stream.completed; }, "paused HTTP/2 transfer did not finish after sibling cancel");
    successful(stream, 200, first.connection);
    require(hold.canceled && !hold.completed && stream.body.size() == body_limit &&
            stream.max_callback <= CURL_MAX_WRITE_SIZE, "bad bounded streaming or canceled transfer completion");
    for (std::size_t n = 0; n < stream.body.size(); ++n)
        require(static_cast<unsigned char>(stream.body[n]) == n % 256, "paused transfer duplicated or lost data");

    const auto started = monotonic_now();
    auto &slow = driver.start(base + "/slow", ca, 250);
    auto &retry = driver.start(base + "/retry", ca);
    driver.wait([&] { return slow.completed && retry.completed; }, "HTTP/2 deadline or retry response missing");
    successful(retry, 429, first.connection);
    require(retry.retry == "2" && retry.body == "{\"error\":\"fixture_rate_limit\"}" &&
            slow.result == CURLE_OPERATION_TIMEDOUT && slow.body == "ready" && monotonic_now() - started >= 200 * ms,
            "timeout fired early or Retry-After was lost/consumed");
    auto &again = driver.start(base + "/id", ca);
    driver.wait([&] { return again.completed; }, "HTTPS connection reuse after cancellation");
    successful(again, 200, first.connection);
    require(again.body == first.body, "wrong reused connection body");

    const auto name = "wrong-cert.invalid:" + port;
    const auto route = name + ":127.0.0.1";
    auto &untrusted = driver.start(base + "/id", wrong_ca);
    auto &mismatch = driver.start("https://" + name + "/id", ca, 4000, false, route.c_str());
    auto &dns = driver.start("https://relmoor-does-not-resolve.invalid/", ca);
    driver.wait([&] { return untrusted.completed && mismatch.completed && dns.completed; }, "TLS/DNS error deadline");
    require(untrusted.result == CURLE_PEER_FAILED_VERIFICATION && mismatch.result == CURLE_PEER_FAILED_VERIFICATION &&
            dns.result == CURLE_COULDNT_RESOLVE_HOST && !untrusted.status && !mismatch.status && !dns.status,
            "wrong trust, hostname or asynchronous DNS error");
    std::puts("PASS: shared curl reactor TLS 1.3/H2, exact 128 KiB after pause, independent cancel, deadline, Retry-After, TLS/DNS negatives");
}
} // namespace

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    try { exercise(argv[1], argv[2], argv[3]); }
    catch (const std::exception &error) {
        std::fprintf(stderr, "curl HTTP/2 fixture: %s\n", error.what());
        return 1;
    }
}
