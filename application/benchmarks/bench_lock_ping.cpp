// Native RELMOOR held-row-lock control-ping cut. The same authenticated SDK
// association submits the headless Prompt and all pings.
//
// bench_lock_ping HOST PORT CA PAIRING_FILE WORKSPACE PROMPT WARM_COUNT COUNT TIMEOUT_MS
// The probe opens its own session before the caller acquires the row lock. Numeric
// limits: warm 1..100000, count 1..100000, timeout 1..600000 ms. All stdout
// records are flushed; stdin is an exact, newline-terminated command pipe.
// Protocol (each input is sent only after the preceding output is read):
//   READY SESSION             session opened and warm authenticated pings completed
//   ARM                       caller has acquired SESSION's row lock
//   ARMED                     prompt queued; caller verifies the worker is
//                             waiting on that lock and prompt is not admitted
//   START                     caller has verified the lock wait
//   DONE n                    n samples follow, then SAMPLES_END
//   sample,index,start_ns,end_ns,status,value_ns
//   RELEASE                   caller has reverified the worker is still blocked
//   RELEASE_ACK               caller may now release its transaction
//   COMPLETE prompt_id execution_id [late_pong_ns|-]
// start/end are CLOCK_MONOTONIC; a censored value is the timeout threshold,
// not a measured latency. Stop at the first censor. COMPLETE requires a
// committed admission after the release barrier; a lost Pong is not retried.
// The caller must release promptly after RELEASE_ACK and clean up the lock on
// every failure. The timed loop has no subprocess, DB query or output.
#include "bench_v2.hpp"

#include <unistd.h>

#include <charconv>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace {
using namespace bench_v2;
using namespace std::chrono;
using namespace std::chrono_literals;
using Time = Clock::time_point;

unsigned number(const char *text, unsigned max)
{
    unsigned n;
    const auto end = text + std::strlen(text);
    const auto [p, ec] = std::from_chars(text, end, n);
    if (ec != std::errc{} || p != end || !n || n > max)
        throw std::runtime_error("invalid numeric argument");
    return n;
}

std::uint64_t ns(Clock::duration value)
{
    return duration_cast<nanoseconds>(value).count();
}

void output(const std::string &line)
{
    if (std::fputs(line.c_str(), stdout) == EOF || std::fputc('\n', stdout) == EOF || std::fflush(stdout))
        throw std::runtime_error("stdout write failed");
}

std::string_view view(const Id &id)
{
    return {reinterpret_cast<const char *>(id.data()), id.size()};
}

struct Sample { std::uint64_t start, end, value; bool censored; };

struct LockProbe {
    std::string open_id, prompt_id, session;
    v2::ControlRequest ping;
    Id ping_id{};
    std::uint64_t execution = 0;
    std::optional<Time> pong;
    bool waiting_ping = false, releasing = false;

    static void notice(void *opaque, const Notice &n)
    {
        auto &self = *static_cast<LockProbe *>(opaque);
        if (std::holds_alternative<events::Ready>(n)) return;
        check_connection(n);
        if (const auto *pong = std::get_if<events::Pong>(&n)) {
            if (!self.waiting_ping || pong->request != self.ping_id) throw std::runtime_error("unexpected Pong");
            self.pong = Clock::now();
            self.waiting_ping = false;
            return;
        }
        if (const auto *timeout = std::get_if<events::PingTimeout>(&n)) {
            if (!self.waiting_ping || timeout->request != self.ping_id) throw std::runtime_error("unexpected Ping timeout");
            self.waiting_ping = false;
            return;
        }
        const auto *event = std::get_if<events::Receipt>(&n);
        if (!event || event->reply.has_failure()) {
            const auto detail = event ? event->reply.failure().detail() : "missing control receipt";
            throw std::runtime_error("unexpected or failed RELMOOR reply: " + detail);
        }
        const auto &r = event->reply;
        if (!self.open_id.empty() && view(event->request) == self.open_id && r.has_session()) {
            const auto &opened = r.session();
            if (!self.session.empty() || opened.session_id().size() != Id{}.size() ||
                !opened.attachment_id().empty() || opened.after_sequence() || opened.latest_sequence())
                throw std::runtime_error("invalid new session");
            self.session = opened.session_id();
        } else if (!self.prompt_id.empty() && view(event->request) == self.prompt_id && r.has_admitted()) {
            if (!self.releasing) throw std::runtime_error("prompt admitted before release barrier");
            if (self.execution || !r.admitted().execution_id() || r.admitted().session_id() != self.session)
                throw std::runtime_error("duplicate or invalid admission");
            self.execution = r.admitted().execution_id();
        } else throw std::runtime_error("unexpected RELMOOR receipt");
    }

    Time start_ping(Backend &backend, PingBurst &burst, unsigned sequence)
    {
        if (waiting_ping) throw std::runtime_error("more than one outstanding Pong");
        ping_id = coordinate(0x50, sequence);
        ping.set_request_id(ping_id.data(), ping_id.size());
        pong.reset();
        waiting_ping = true;
        const auto start = Clock::now();
        burst.offered(start);
        if (backend.submit(ping) != Submit::queued) throw std::runtime_error("control send blocked");
        return start;
    }
};

// Keep servicing SDK callbacks and its timers while the caller verifies SQL.
// Read one byte only after readiness, so buffered stdio cannot hide input.
void command(Backend &backend, std::string_view expected)
{
    std::string line;
    for (;;) {
        backend.pump();
        int timeout = -1;
        if (const auto expiry = backend.deadline()) {
            const auto delay = ceil<milliseconds>(std::max(*expiry - Clock::now(), Clock::duration::zero()));
            timeout = static_cast<int>(std::min<std::int64_t>(delay.count(), INT32_MAX));
        }
        pollfd fds[]{{backend.event_fd(), POLLIN, 0}, {STDIN_FILENO, POLLIN, 0}};
        const auto rc = poll(fds, 2, timeout);
        if (rc < 0 && errno == EINTR) continue;
        if (rc < 0 || (fds[0].revents & (POLLERR | POLLHUP | POLLNVAL)))
            throw std::runtime_error("reactor wait failed");
        if (fds[1].revents & (POLLERR | POLLNVAL)) throw std::runtime_error("command pipe failed");
        if (!(fds[1].revents & (POLLIN | POLLHUP))) continue;
        char ch;
        const auto n = ::read(STDIN_FILENO, &ch, 1);
        if (n < 0 && errno == EINTR) continue;
        if (n != 1) throw std::runtime_error("command pipe closed");
        if (ch == '\n') {
            if (line != expected) throw std::runtime_error("unexpected barrier command: " + line);
            return;
        }
        if (line.size() >= 32) throw std::runtime_error("barrier command too long");
        line.push_back(ch);
    }
}
} // namespace

int main(int argc, char **argv)
{
    using namespace bench_v2;
    using namespace std::chrono;
    using namespace std::chrono_literals;
    std::signal(SIGPIPE, SIG_IGN);
    try {
        if (argc != 10) throw std::runtime_error("usage: bench_lock_ping HOST PORT CA PAIRING_FILE WORKSPACE PROMPT WARM_COUNT COUNT TIMEOUT_MS");
        const auto port = number(argv[2], 65535), warm = number(argv[7], 100000);
        const auto count = number(argv[8], 100000);
        const auto timeout = milliseconds(number(argv[9], 600000));
        if (!*argv[5] || !*argv[6]) throw std::runtime_error("empty workspace or prompt");
        auto pairing = key(argv[4]);
        auto cfg = config(argv[1], port, argv[3]);
        cfg.reconnect = false;
        // A measured stall is not an SDK request failure. Let the same Ping
        // and Prompt survive the censor and the external release barriers.
        cfg.request_timeout = timeout + 120s;
        LockProbe probe;
        probe.ping.mutable_ping();
        Backend backend(std::move(cfg), *pairing, LockProbe::notice, &probe);
        Backend *peers[]{&backend};
        if (!drive(peers, Clock::now() + 10s, [&] { return backend.welcome() != nullptr; }))
            throw std::runtime_error("pairing timed out");
        v2::ControlRequest open;
        probe.open_id = request_id();
        open.set_request_id(probe.open_id);
        open.mutable_open_session();
        if (backend.submit(open) != Submit::queued ||
            !drive(peers, Clock::now() + 10s, [&] { return !probe.session.empty(); }))
            throw std::runtime_error("open session failed or timed out");
        probe.open_id.clear();
        PingBurst burst;
        for (unsigned i = 0; i < warm; ++i) {
            burst.wait();
            const auto deadline = probe.start_ping(backend, burst, i) + 10s;
            if (!drive(peers, deadline, [&] { return !probe.waiting_ping; }) || !probe.pong || *probe.pong >= deadline)
                throw std::runtime_error("warm ping timed out");
        }

        std::vector<Sample> samples;
        samples.reserve(count);
        output("READY " + uuid(probe.session));
        command(backend, "ARM");
        v2::ControlRequest prompt;
        probe.prompt_id = request_id();
        prompt.set_request_id(probe.prompt_id);
        prompt.mutable_prompt()->set_session_id(probe.session);
        prompt.mutable_prompt()->set_text(argv[6]);
        if (backend.submit(prompt) != Submit::queued) throw std::runtime_error("prompt send blocked");
        output("ARMED");
        command(backend, "START");
        burst.restart();
        Time final_start;
        for (unsigned i = 0; i < count; ++i) {
            burst.wait();
            const auto start = probe.start_ping(backend, burst, warm + i);
            const auto deadline = start + timeout;
            const bool got_pong = drive(peers, deadline, [&] { return !probe.waiting_ping; }) && probe.pong.has_value();
            const auto at = got_pong ? *probe.pong : Clock::now();
            const bool censored = !got_pong || at >= deadline;
            samples.push_back({ns(start.time_since_epoch()), ns(at.time_since_epoch()),
                               ns(censored ? timeout : at - start), censored});
            if (censored) { final_start = start; break; }
        }
        output("DONE " + std::to_string(samples.size()));
        for (std::size_t i = 0; i < samples.size(); ++i) {
            const auto &s = samples[i];
            output("sample," + std::to_string(i) + "," + std::to_string(s.start) + "," + std::to_string(s.end) + "," +
                   (s.censored ? "censored," : "pong,") + std::to_string(s.value));
        }
        output("SAMPLES_END");
        command(backend, "RELEASE");
        probe.releasing = true;
        output("RELEASE_ACK");
        if (!drive(peers, Clock::now() + 30s, [&] { return probe.execution != 0; }))
            throw std::runtime_error("post-release response timed out");
        const std::string late = samples.back().censored && probe.pong ? std::to_string(ns(*probe.pong - final_start)) : "-";
        output("COMPLETE " + uuid(probe.prompt_id) + " " + std::to_string(probe.execution) + " " + late);
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "bench_lock_ping: %s\n", e.what());
        return 1;
    }
}
