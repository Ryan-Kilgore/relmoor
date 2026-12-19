// One native CLIENT+RUNNER association. Stream-only and sealed read turns
// alternate; Preview delivery and durable final delivery are measured separately.
#include "mixed_probe.hpp"

namespace {
using namespace bench_turn_v2;
constexpr auto ping_interval = 100ms;
constexpr auto fast_ping_interval = 2500us;
constexpr std::size_t max_latency_samples = 8'000'000, max_records = 1'000'000;

struct Sample { const char *kind; unsigned epoch, session; std::uint64_t value; };
struct Epoch {
    std::uint64_t stream_bytes = 0, tool_bytes = 0, events = 0, stream_completions = 0, tool_completions = 0, pings = 0;
    std::uint64_t preview_events = 0, preview_bytes = 0, preview_interdelta_samples = 0;
    std::uint64_t mixed_stream_previews = 0, mixed_tool_settlements = 0, mixed_pings = 0, ping_sent = 0, ping_censored = 0;
    std::uint64_t prompts = 0, prompt_bytes = 0;
};

struct Results {
    const Time begin = Clock::now(), measured, end;
    const std::chrono::seconds epoch_length;
    std::vector<Epoch> epochs;
    std::deque<Sample> samples;
    std::deque<Record> records;
    std::array<std::uint64_t, 2> warm{};
    std::uint64_t drain = 0, reconnects = 0, reconnect_ns = 0, reconnect_drain_ns = 0;
    unsigned peak = 0;

    Results(unsigned warm_seconds, unsigned seconds, unsigned count)
        : measured(begin + std::chrono::seconds(warm_seconds)), end(measured + std::chrono::seconds(seconds * count)),
          epoch_length(seconds), epochs(count) {}

    unsigned epoch(Time t) const
    {
        return t < measured || t >= end ? no_epoch : static_cast<unsigned>((t - measured) / epoch_length);
    }

    bool sample(const char *kind, unsigned ep, unsigned session, Time from, Time to)
    {
        if (ep == no_epoch || from < measured) return false;
        expect(to >= from && samples.size() < max_latency_samples, "invalid or oversized mixed latency sample set");
        samples.push_back({kind, ep, session, ns(from, to)});
        return true;
    }

    void print(bool churn) const
    {
        std::puts("kind,epoch,session,value");
        const auto total = [](const char *name, std::uint64_t value) {
            std::printf("%s,-,-,%llu\n", name, static_cast<unsigned long long>(value));
        };
        total("warm_completions", warm[0] + warm[1]);
        total("drain_completions", drain);
        total("peak_active", peak);
        if (reconnects) {
            total("reconnects", reconnects);
            total("reconnect_total_ns", reconnect_ns);
            total("reconnect_drain_ns", reconnect_drain_ns);
        }
        if (churn) {
            total("measured_begin_monotonic_ns", ns(measured));
            total("measured_end_monotonic_ns", ns(end));
        }
        for (unsigned i = 0; i < epochs.size(); ++i) {
            const auto &e = epochs[i];
            const auto row = [i](const char *name, std::uint64_t value) {
                std::printf("%s,%u,-,%llu\n", name, i, static_cast<unsigned long long>(value));
            };
            row("epoch_seconds", epoch_length.count());
            row("epoch_start_ns", ns(measured + i * epoch_length));
            row("epoch_end_ns", ns(measured + (i + 1) * epoch_length));
            row("bytes", e.stream_bytes + e.tool_bytes);
            row("events", e.events);
            row("completions", e.stream_completions + e.tool_completions);
            row("stream_bytes", e.stream_bytes);
            row("tool_bytes", e.tool_bytes);
            row("stream_completions", e.stream_completions);
            row("tool_completions", e.tool_completions);
            row("pings", e.pings);
            row("ping_sent", e.ping_sent);
            row("ping_censored", e.ping_censored);
            row("preview_events", e.preview_events);
            row("preview_bytes", e.preview_bytes);
            row("preview_interdelta_samples", e.preview_interdelta_samples);
            row("mixed_stream_previews", e.mixed_stream_previews);
            row("mixed_tool_settlements", e.mixed_tool_settlements);
            row("mixed_pings", e.mixed_pings);
            if (churn) {
                row("prompt_submissions", e.prompts);
                row("prompt_bytes_submitted", e.prompt_bytes);
            }
        }
        for (const auto &s : samples) {
            if (s.session == no_epoch)
                std::printf("%s,%u,-,%llu\n", s.kind, s.epoch, static_cast<unsigned long long>(s.value));
            else
                std::printf("%s,%u,%u,%llu\n", s.kind, s.epoch, s.session, static_cast<unsigned long long>(s.value));
        }
        expect(std::fflush(stdout) == 0 && !std::ferror(stdout), "cannot write benchmark output");
    }
};

// The SDK uses one deadline for all requests. Expire a lost probe at
// the same point we censor it. A whole turn retains its own longer limit.
std::unique_ptr<Peer> mixed_peer(const char *host, unsigned port, const char *ca, const char *pairing)
{
    return std::make_unique<Peer>(host, port, ca, pairing, true, 0, Id{}, control_timeout);
}

struct Workload {
    const char *host, *ca, *pairing;
    unsigned port, expected, prompt_bytes;
    bool fast_ping, reconnect;
    Fixture &fixture;
    std::vector<Session> &sessions;
    Capture &capture;
    Results &results;
    std::unique_ptr<Peer> peer;
    Acks acks;
    std::uint64_t sequence = 0;
    std::array<unsigned, 2> active{};
    struct Probe { Id request; Time sent; };
    Time ping_due = results.begin;
    std::string ping_request;
    std::deque<Probe> probes{};

    bool probe_room() const
    {
        // Keep the continuous latency test serialized. Periodic probes
        // may overlap up to the negotiated protocol's eight-slot limit.
        return fast_ping ? probes.empty() : probes.size() < 8;
    }

    void listen()
    {
        peer->context = this;
        peer->callback = [](void *ctx, const Notice &n) { static_cast<Workload *>(ctx)->notice(n); };
    }

    bool ping()
    {
        if (ping_request.empty()) ping_request = request_id();
        v2::ControlRequest r;
        r.set_request_id(ping_request);
        r.mutable_ping();
        const auto at = Clock::now();
        if (at >= results.end || !queued(peer->backend->submit(r))) return false;
        results.sample("ping_queue_ns", results.epoch(at), no_epoch, ping_due, at);
        probes.push_back({id(ping_request), at});
        if (const auto ep = results.epoch(at); ep != no_epoch) ++results.epochs[ep].ping_sent;
        ping_request.clear();
        if (!fast_ping) ping_due += ((at - ping_due) / ping_interval + 1) * ping_interval;
        return true;
    }

    Time finish_probe(const Id &request, Time at)
    {
        const auto it = std::ranges::find(probes, request, &Probe::request);
        expect(it != probes.end(), "unexpected Ping outcome");
        const auto sent = it->sent;
        probes.erase(it);
        if (fast_ping) ping_due = std::max(at, sent + fast_ping_interval);
        return sent;
    }

    void notice(const Notice &n)
    {
        const auto at = Clock::now();
        const auto ep = results.epoch(at);
        auto *e = ep == no_epoch ? nullptr : &results.epochs[ep];
        if (acks.receive(n)) return;
        if (const auto *event = std::get_if<events::Pong>(&n)) {
            const auto sent = finish_probe(event->request, at);
            const auto outcome = classify_probe(results.measured, results.end, results.epoch_length, sent, at, false);
            if (outcome.epoch != no_epoch) {
                auto &counts = results.epochs[outcome.epoch];
                if (outcome.censored) ++counts.ping_censored;
                else {
                    ++counts.pings;
                    if (outcome.during_measurement && active[0] && active[1]) ++counts.mixed_pings;
                    results.sample("ping_ns", outcome.epoch, no_epoch, sent, at);
                }
            }
            return;
        }
        if (const auto *event = std::get_if<events::PingTimeout>(&n)) {
            const auto sent = finish_probe(event->request, at);
            const auto outcome = classify_probe(results.measured, results.end, results.epoch_length, sent, at, true);
            if (outcome.epoch != no_epoch) ++results.epochs[outcome.epoch].ping_censored;
            return;
        }
        const auto index = static_cast<unsigned>(find_session(sessions, addressed_session(n)));
        auto &s = sessions[index];
        auto &t = s.turn;
        const bool tool = bool(s.job);
        if (const auto *event = std::get_if<events::Durable>(&n)) {
            expect(event->attachment == s.attachment, "mixed durable record on wrong attachment");
            durable(s, event->durable, at, expected, &fixture, &capture);
            if (e) {
                ++e->events;
                if (event->durable.has_tool_output()) e->tool_bytes += event->durable.tool_output().data().size();
                if (!tool && event->durable.has_assistant_message()) e->stream_bytes += event->durable.assistant_message().display_text().size();
            }
            if (event->durable.has_assistant_message())
                results.sample(tool ? "tool_final_ns" : "stream_final_ns", ep, index, t.start, at);
        } else if (const auto *event = std::get_if<events::Preview>(&n)) {
            expect(event->attachment == s.attachment, "mixed preview on wrong attachment");
            if (!preview(s, event->preview)) return;
            if (e) {
                ++e->preview_events;
                e->preview_bytes += event->preview.text.size();
                if (!tool && active[1]) ++e->mixed_stream_previews;
            }
            if (t.first_preview == Time{}) {
                t.first_preview = at;
                results.sample(tool ? "tool_preview_ttft_ns" : "preview_ttft_ns", ep, index, t.start, at);
            } else if (!tool && results.sample("preview_interdelta_ns", ep, index, t.last_preview, at))
                ++e->preview_interdelta_samples;
            t.last_preview = at;
        } else if (!admitted(s, n, at)) {
            tool_notice(*peer, s, fixture, n, at);
            if (std::holds_alternative<events::ToolRecord>(n)) results.sample("dispatch_ns", ep, index, t.start, at);
            else if (const auto *event = std::get_if<events::ToolSettled>(&n)) {
                if (e && active[0]) ++e->mixed_tool_settlements;
                results.sample("settlement_ns", ep, index, t.submitted, at);
                results.sample("tool_ns", ep, index, t.dispatch, at);
            }
        }
        if (!complete(s)) return;
        const auto end = finished(s);
        const auto end_ep = results.epoch(end);
        if (tool) {
            expect(results.records.size() < max_records, "signed mixed metadata capacity exceeded");
            results.records.push_back(record(s, index));
        }
        results.sample(tool ? "turn_ns" : "stream_turn_ns", end_ep, index, t.start, end);
        --active[tool];
        if (end_ep != no_epoch) {
            auto &counts = results.epochs[end_ep];
            ++(tool ? counts.tool_completions : counts.stream_completions);
        } else if (end < results.measured) ++results.warm[tool];
        else ++results.drain;
        retire(s);
    }

    void replace(Time started)
    {
        expect(acks.pending.empty() && probes.empty() && !active[0] && !active[1], "reconnect before full quiescence");
        for (auto &s : sessions) peer->detach(s);
        results.reconnect_drain_ns = ns(started, Clock::now());
        peer.reset();
        peer = mixed_peer(host, port, ca, pairing);
        listen();
        for (auto &s : sessions) {
            expect(s.cursor && s.ack_confirmed == s.cursor, "reconnect without positive, confirmed cursor");
            s.attachment = {};
            peer->bind(s, s.id, s.cursor);
        }
        const auto end = Clock::now();
        expect(end < results.end, "reconnect exhausted measured window");
        results.reconnect_ns = ns(started, end);
        ++results.reconnects;
        ping_request.clear();
        ping_due = end;
    }

    void run()
    {
        listen();
        unsigned first = 0;
        const auto reconnect_at = results.measured + (results.end - results.measured) / 2;
        Time reconnect_started{};
        bool resumed = false;
        for (;;) {
            const auto now = Clock::now();
            if (reconnect && reconnect_started == Time{} && now >= reconnect_at) reconnect_started = now;
            const bool draining_reconnect = reconnect_started != Time{} && !results.reconnects;
            const bool launching = now < results.end && !draining_reconnect;
            auto deadline = now < results.end ? results.end : results.end + turn_timeout;
            if (reconnect && reconnect_started == Time{}) deadline = std::min(deadline, reconnect_at);
            bool pressure = false, quiescent = true;
            for (unsigned i = 0; i < sessions.size(); ++i) {
                const auto index = (first + i) % sessions.size();
                auto &s = sessions[index];
                const bool tool = bool(s.job);
                pressure |= !acks.normal(*peer, s);
                quiescent &= s.cursor == s.ack_confirmed && !s.ack_pending;
                if (launching && s.turn.start == Time{} && s.ack_sent == s.cursor) {
                    if (launch(*peer, s, sequence, prompt_bytes, results.end)) {
                        if (results.reconnects) resumed = true;
                        const auto ep = results.epoch(s.turn.start);
                        if (ep != no_epoch) {
                            auto &e = results.epochs[ep];
                            ++e.prompts;
                            e.prompt_bytes += s.turn.prompt.size();
                        }
                        ++active[tool];
                        results.peak = std::max(results.peak, active[0] + active[1]);
                    } else pressure = true;
                }
                if (s.turn.start != Time{}) deadline = std::min(deadline, s.turn.start + turn_timeout);
            }
            // One output per session per round; do not slide past control/ping work.
            if (probe_room() && launching && now >= ping_due) {
                expect(now < ping_due + control_timeout, "cannot queue periodic Ping");
                pressure |= !ping();
            }
            if (!probes.empty()) deadline = std::min(deadline, probes.front().sent + control_timeout + 1s);
            if (launching && probe_room() && now < ping_due) deadline = std::min(deadline, ping_due);
            for (unsigned round = 0; round < max_chunks + 2; ++round) {
                bool progress = false;
                for (unsigned i = 0; i < sessions.size(); ++i) {
                    auto &s = sessions[(first + i) % sessions.size()];
                    if (!s.job || !s.job->reply.size() || s.turn.submitted != Time{}) continue;
                    if (advance_tool(*peer, s)) progress = true;
                    else pressure = true;
                }
                if (!progress) break;
            }
            first = (first + 1) % sessions.size();
            if (quiescent && !active[0] && !active[1] && probes.empty()) {
                if (draining_reconnect) { replace(reconnect_started); continue; }
                if (now >= results.end) break;
            }
            expect(now < deadline, "mixed turn, Ping or cursor drain timed out");
            peer->wait(deadline, pressure);
        }
        expect(!reconnect || (results.reconnects == 1 && resumed), "mixed workload did not resume after reconnect");
        std::vector<std::uint64_t> ping_samples(results.epochs.size());
        for (const auto &sample : results.samples)
            if (std::string_view(sample.kind) == "ping_ns") ++ping_samples[sample.epoch];
        for (std::size_t i = 0; i < results.epochs.size(); ++i) {
            const auto &e = results.epochs[i];
            expect(e.ping_sent == e.pings + e.ping_censored && ping_samples[i] == e.pings,
                   "inconsistent mixed Ping accounting");
        }
        peer->fence(sessions.front());
        const auto has = [&](auto member) {
            return std::ranges::any_of(results.epochs, [member](const Epoch &e) { return e.*member != 0; });
        };
        if (results.peak != sessions.size())
            throw std::runtime_error("peak active sessions " + std::to_string(results.peak) +
                                     " of " + std::to_string(sessions.size()));
        expect(results.warm[0] && results.warm[1], "warmup needs both stream and tool completions");
        expect(has(&Epoch::stream_completions), "no measured stream completions");
        expect(has(&Epoch::tool_completions), "no measured tool completions");
        expect(has(&Epoch::mixed_tool_settlements), "no tool settlement overlapped a stream");
        expect(has(&Epoch::mixed_pings), "no Pong overlapped both workloads");
        capture.verify();
    }
};

void write_sessions(const char *path, const std::vector<Session> &sessions, unsigned prompt_bytes,
                    unsigned warm, unsigned epochs, unsigned chunks)
{
    std::ofstream out(path);
    out << "session_index,session_id,kind,prompt_bytes,warm_seconds,epoch_seconds,epochs,chunk_count,"
           "chunk_bytes,launched,completed,last_execution,last_operation,last_cursor\n";
    for (unsigned i = 0; i < sessions.size(); ++i) {
        const auto &s = sessions[i];
        expect(s.completed >= 2 && s.completed == s.launched, "context session did not complete multiple turns");
        out << i << ',' << uuid(bytes(s.id)) << ',' << (s.job ? "tool" : "stream") << ',' << prompt_bytes << ','
            << warm << ",10," << epochs << ',' << chunks << ',' << chunks * chunk_size << ',' << s.launched << ','
            << s.completed << ',' << s.last_execution << ',' << s.last_operation << ',' << s.cursor << '\n';
    }
    out.close();
    expect(bool(out), "cannot write context session metadata");
}

void mark_profile(int fd, Time measured)
{
    const auto marker = ns(measured);
    for (std::size_t offset = 0; offset < sizeof(marker);) {
        const auto n = write(fd, reinterpret_cast<const char *>(&marker) + offset, sizeof(marker) - offset);
        if (n < 0 && errno == EINTR) continue;
        expect(n > 0, "cannot write profile epoch marker");
        offset += static_cast<std::size_t>(n);
    }
    expect(close(fd) == 0, "cannot close profile epoch marker");
}
} // namespace

int main(int argc, char **argv)
{
    try {
        expect(argc >= 14, "usage: bench_mixed HOST PORT CA PAIRING_FILE WORKSPACE SESSIONS WARM_SECONDS "
            "EPOCH_SECONDS EPOCHS EXPECTED_BYTES CHUNKS EVIDENCE_KEY METADATA_CSV "
            "[--context-churn PROMPT_BYTES SESSION_CSV] [--profile-fd FD] [--fast-ping] [--reconnect]");
        expect(std::string_view(argv[5]) == "runtime-test", "unexpected benchmark workspace fixture label");
        const auto port = number(argv[2], 1, 65535), count = number(argv[6], 2, 12);
        const auto warm = number(argv[7], 10, 15), duration = number(argv[8], 1, 3600), epochs = number(argv[9], 2, 1000);
        const auto expected = number(argv[10], 1, 240000), chunks = number(argv[11], 1, max_chunks);
        unsigned prompt_bytes = 0;
        const char *session_csv = nullptr;
        int profile_fd = -1;
        bool fast_ping = false, reconnect = false;
        for (int i = 14; i < argc;) {
            const std::string_view option(argv[i++]);
            if (option == "--fast-ping" && !fast_ping) fast_ping = true;
            else if (option == "--reconnect" && !reconnect) reconnect = true;
            else if (option == "--profile-fd" && profile_fd < 0 && i < argc) {
                profile_fd = static_cast<int>(number(argv[i++], 3, std::numeric_limits<int>::max()));
            } else if (option == "--context-churn" && !session_csv && i + 1 < argc) {
                expect(duration == 10 && epochs >= 6, "context churn requires 10-second epochs and at least 6 epochs");
                prompt_bytes = number(argv[i++], 64, 32000);
                session_csv = argv[i++];
                expect(std::string_view(argv[13]) != session_csv, "metadata paths must differ");
            } else throw std::runtime_error("invalid or duplicate mixed option");
        }
        Fixture fixture(chunks, argv[12]);
        auto peer = mixed_peer(argv[1], port, argv[3], argv[4]);
        std::vector<Session> sessions(count);
        for (unsigned i = 0; i < count; ++i) {
            auto &s = sessions[i];
            if (i % 2) s.job = std::make_unique<Job>(fixture);
            peer->bind(s);
        }
        Capture capture;
        Results results(warm, duration, epochs);
        if (profile_fd >= 0) mark_profile(profile_fd, results.measured);
        Workload workload{argv[1], argv[3], argv[4], port, expected, prompt_bytes, fast_ping, reconnect,
                          fixture, sessions, capture, results, std::move(peer), {}};
        workload.run();
        std::ofstream out(argv[13]);
        out << audit_header;
        for (const auto &record : results.records) audit_row(out, record, chunks);
        out.close();
        expect(bool(out), "cannot write durable mixed audit metadata");
        if (session_csv) write_sessions(session_csv, sessions, prompt_bytes, warm, epochs, chunks);
        results.print(session_csv != nullptr);
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "bench_mixed: %s\n", e.what());
        return 1;
    }
}
