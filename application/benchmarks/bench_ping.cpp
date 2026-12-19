// Direct native RELMOOR control-plane ping probe. No bridge or subprocess in
// the measurement loop. This is an idle-ping building block, not the full suite.
#include "bench_v2.hpp"

#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <optional>
#include <vector>

namespace {
using namespace bench_v2;
using namespace std::chrono;
using namespace std::chrono_literals;

unsigned number(const char *text, unsigned max)
{
    const auto end = text + std::strlen(text);
    unsigned n;
    const auto [p, ec] = std::from_chars(text, end, n);
    if (ec != std::errc{} || p != end || !n || n > max)
        throw std::runtime_error("invalid numeric argument");
    return n;
}

struct Ping {
    Id request{};
    std::optional<Clock::time_point> received;
    bool pending = false, timed_out = false;

    static void notice(void *opaque, const Notice &n)
    {
        auto &self = *static_cast<Ping *>(opaque);
        if (std::holds_alternative<events::Ready>(n)) return;
        check_connection(n);
        if (const auto *event = std::get_if<events::Pong>(&n)) {
            if (!self.pending || event->request != self.request) throw std::runtime_error("unexpected Pong");
            self.received = Clock::now();
        } else if (const auto *event = std::get_if<events::PingTimeout>(&n)) {
            if (!self.pending || event->request != self.request) throw std::runtime_error("unexpected Ping timeout");
            self.timed_out = true;
        } else throw std::runtime_error("expected correlated Pong or timeout");
        self.pending = false;
    }
};

unsigned long long ns(Clock::duration value)
{
    return static_cast<unsigned long long>(duration_cast<nanoseconds>(value).count());
}
} // namespace

int main(int argc, char **argv)
{
    using namespace bench_v2;
    using namespace std::chrono;
    using namespace std::chrono_literals;
    try {
        if (argc != 9) throw std::runtime_error("usage: bench_ping HOST PORT CA PAIRING_FILE WORKSPACE WARMUP_SECONDS EPOCH_SECONDS EPOCHS");
        const auto port = number(argv[2], 65535);
        const auto warm = seconds(number(argv[6], 3600)), duration = seconds(number(argv[7], 3600));
        const auto epochs = number(argv[8], 1000);
        auto pairing = key(argv[4]);
        auto cfg = config(argv[1], port, argv[3]); // WORKSPACE is the fixture label, not a wire ID.
        cfg.reconnect = false;
        cfg.request_timeout = 10s;
        Ping result;
        Backend backend(std::move(cfg), *pairing, Ping::notice, &result);
        Backend *peers[]{&backend};
        if (!drive(peers, Clock::now() + 10s, [&] { return backend.welcome() != nullptr; }))
            throw std::runtime_error("pairing timed out");

        struct Sample { unsigned epoch; bool wake, adjacent; unsigned long long latency; };
        constexpr std::size_t max_samples = 8 * 1024 * 1024;
        std::vector<Sample> samples;
        std::vector<unsigned long long> censored(epochs);
        samples.reserve(max_samples);
        v2::ControlRequest ping;
        ping.mutable_ping();
        result.request = coordinate(0x50, 0);
        std::uint64_t sequence = 0;
        const auto measured = Clock::now() + warm;
        const auto end = measured + duration * epochs;
        PingBurst burst;
        bool previous_hot = false;
        while (Clock::now() < end) {
            burst.wait();
            ++sequence;
            for (unsigned i = 0; i < 8; ++i)
                result.request[15 - i] = static_cast<std::uint8_t>(sequence >> (8 * i));
            ping.set_request_id(result.request.data(), result.request.size());
            result.received.reset();
            result.timed_out = false;
            const auto start = Clock::now();
            if (start >= end) break;
            const bool wake = burst.offered(start);
            result.pending = true;
            if (backend.submit(ping) != Submit::queued) throw std::runtime_error("control send blocked");
            const auto deadline = start + 10s;
            if (!drive(peers, deadline + 1s, [&] { return !result.pending; }) || result.timed_out ||
                !result.received || *result.received >= deadline) {
                previous_hot = false;
                if (start >= measured)
                    ++censored[static_cast<unsigned>((start - measured) / duration)];
                if (result.pending) throw std::runtime_error("Pong deadline expired before SDK timeout");
                continue;
            }
            const auto received = *result.received;
            if (start >= measured) {
                const auto epoch = static_cast<unsigned>((start - measured) / duration);
                if (samples.size() == max_samples) throw std::runtime_error("ping sample capacity exceeded");
                const bool adjacent = !wake && previous_hot && samples.back().epoch == epoch;
                samples.push_back({epoch, wake, adjacent, ns(received - start)});
                previous_hot = !wake;
            }
        }
        if (samples.empty() && std::ranges::all_of(censored, [](auto count) { return count == 0; }))
            throw std::runtime_error("no samples");
        std::puts("kind,epoch,value");
        for (unsigned i = 0; i < epochs; ++i) {
            std::printf("epoch_start_ns,%u,%llu\n", i, ns((measured + i * duration).time_since_epoch()));
            std::printf("epoch_end_ns,%u,%llu\n", i, ns((measured + (i + 1) * duration).time_since_epoch()));
            std::printf("ping_censored,%u,%llu\n", i, censored[i]);
        }
        unsigned long long previous = 0;
        for (const auto &sample : samples) {
            std::printf("%s,%u,%llu\n", sample.wake ? "wake_latency_ns" : "latency_ns", sample.epoch, sample.latency);
            if (sample.adjacent)
                std::printf("ping_jitter_ns,%u,%llu\n", sample.epoch,
                            std::max(previous, sample.latency) - std::min(previous, sample.latency));
            previous = sample.latency;
        }
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "bench_ping: %s\n", e.what());
        return 1;
    }
}
