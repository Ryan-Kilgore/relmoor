// Native SDK benchmark: sealed read, exact signed v2 disposition, durable
// client observation and a correlated runner-side ToolSettled.
#include "bench_turn_v2.hpp"
#include <charconv>

namespace {
using namespace bench_turn_v2;
constexpr std::size_t max_turns = 1'000'000;
struct Epoch { std::uint64_t bytes = 0, events = 0, completions = 0; };
struct Sample { unsigned epoch, session; std::uint64_t dispatch, settlement, turn; };
struct Profile {
    unsigned epoch;
    std::uint64_t turn, execution, operation;
    Time start, admitted, dispatch, read_hashed, first_chunk, last_chunk, last_replayed, submitted,
         settled, continuation, terminal, finished, read_drained, continuation_preview;
};

struct Workload {
    Peer &peer;
    Fixture &fixture;
    std::vector<Session> &sessions;
    unsigned duration, epochs;
    bool profile;
    unsigned turn_limit;
    Time measured, end;
    Acks acks;
    bool strict_windows = false;
    std::vector<Epoch> totals = std::vector<Epoch>(epochs);
    std::deque<Record> records;
    std::deque<Sample> samples;
    std::deque<Profile> profiles;
    std::uint64_t sequence = 0, warm_completions = 0, drain_completions = 0;

    unsigned epoch(Time at) const
    {
        return at < measured || at >= end ? no_epoch : static_cast<unsigned>((at - measured) / std::chrono::seconds(duration));
    }

    void notice(const Notice &n)
    {
        const auto at = Clock::now();
        if (acks.receive(n)) return;
        const auto index = static_cast<unsigned>(find_session(sessions, addressed_session(n)));
        auto &s = sessions[index];
        auto &t = s.turn;
        const auto ep = epoch(at);
        if (const auto *event = std::get_if<events::Durable>(&n)) {
            expect(event->attachment == s.attachment, "tool event on wrong attachment");
            durable(s, event->durable, at, 0, &fixture);
            if (ep != no_epoch) {
                ++totals[ep].events;
                if (event->durable.has_tool_output()) totals[ep].bytes += event->durable.tool_output().data().size();
            }
        } else if (const auto *event = std::get_if<events::Preview>(&n)) {
            expect(event->attachment == s.attachment, "tool Preview on wrong attachment");
            if (profile && preview(s, event->preview) && t.first_preview == Time{}) t.first_preview = at;
            return;
        } else if (!admitted(s, n, at)) tool_notice(peer, s, fixture, n, at);
        if (!complete(s)) return;
        expect(records.size() < max_turns, "turn sample limit exceeded");
        records.push_back(record(s, index));
        const auto finish = finished(s);
        const auto bucket = epoch(finish);
        const auto sample_epoch = t.start >= measured && (!strict_windows || epoch(t.start) == bucket)
            ? bucket : no_epoch;
        if (sample_epoch != no_epoch)
            samples.push_back({sample_epoch, index, ns(t.start, t.dispatch), ns(t.submitted, t.settled), ns(t.start, finish)});
        if (profile) profiles.push_back({sample_epoch, t.ordinal, t.execution, t.offered, t.start, t.admitted, t.dispatch,
            t.read_hashed, t.first_chunk, t.last_chunk, t.last_replayed, t.submitted, t.settled,
            t.final, t.terminal, finish, t.read_drained, t.first_preview});
        if (bucket != no_epoch) ++totals[bucket].completions;
        else if (finish < measured) ++warm_completions;
        else ++drain_completions;
        retire(s);
    }

    void run(Time stop)
    {
        peer.context = this;
        peer.callback = [](void *ctx, const Notice &n) { static_cast<Workload *>(ctx)->notice(n); };
        for (;;) {
            const auto now = Clock::now();
            auto deadline = now < stop ? stop : stop + turn_timeout;
            bool active = false, pressure = false, drained = true;
            for (auto &s : sessions) {
                pressure |= !acks.normal(peer, s);
                if (s.turn.start == Time{} && now < stop && (!turn_limit || records.size() < turn_limit) && s.ack_sent == s.cursor)
                    pressure |= !launch(peer, s, sequence, 0, stop);
                if (s.turn.start != Time{}) {
                    active = true;
                    deadline = std::min(deadline, s.turn.start + turn_timeout);
                    for (unsigned i = 0; i < max_chunks + 2 && s.job->reply.size() && s.turn.submitted == Time{}; ++i) {
                        if (!advance_tool(peer, s)) { pressure = true; break; }
                    }
                }
                drained &= !s.ack_pending && s.ack_confirmed == s.cursor;
            }
            if ((now >= stop || (turn_limit && records.size() >= turn_limit)) && !active && drained) break;
            expect(now < deadline, "tool turn or cursor drain timed out");
            peer.wait(deadline, pressure);
        }
        expect(!records.empty(), "no completed signed tool turns");
    }

    void write_profiles(const char *path) const
    {
        std::ofstream out(path);
        // continuation_ns is the durable v2 AssistantMessage, not a streaming
        // delta. continuation_preview_ns is optional (0 means none delivered).
        out << "turn,execution,operation,epoch,start_ns,admitted_ns,dispatch_ns,read_hashed_ns,"
               "first_chunk_ns,last_chunk_ns,last_replayed_ns,submitted_ns,settled_ns,continuation_ns,terminal_ns,finished_ns,"
               "read_drained_ns,continuation_preview_ns\n";
        for (const auto &p : profiles) {
            out << p.turn << ',' << p.execution << ',' << p.operation << ',';
            if (p.epoch == no_epoch) out << '-';
            else out << p.epoch;
            out << ',' << ns(p.start) << ',' << ns(p.admitted) << ',' << ns(p.dispatch) << ',' << ns(p.read_hashed)
                << ',' << ns(p.first_chunk) << ',' << ns(p.last_chunk) << ',' << ns(p.last_replayed)
                << ',' << ns(p.submitted) << ',' << ns(p.settled) << ',' << ns(p.continuation)
                << ',' << ns(p.terminal) << ',' << ns(p.finished) << ',' << ns(p.read_drained)
                << ',' << ns(p.continuation_preview) << '\n';
        }
        out.close();
        expect(bool(out), "cannot write correlated native tool profile");
    }

    void print() const
    {
        std::puts("kind,epoch,session,value");
        std::printf("warm_completions,-,-,%llu\ndrain_completions,-,-,%llu\n",
                    static_cast<unsigned long long>(warm_completions), static_cast<unsigned long long>(drain_completions));
        for (unsigned i = 0; i < totals.size(); ++i) {
            const auto row = [i](const char *kind, std::uint64_t n) {
                std::printf("%s,%u,-,%llu\n", kind, i, static_cast<unsigned long long>(n));
            };
            const auto start = measured + std::chrono::seconds(i * duration);
            row("epoch_start_ns", ns(start));
            row("epoch_end_ns", ns(start + std::chrono::seconds(duration)));
            row("epoch_seconds", duration);
            row("bytes", totals[i].bytes);
            row("events", totals[i].events);
            row("completions", totals[i].completions);
        }
        for (const auto &s : samples) {
            const auto row = [&s](const char *kind, std::uint64_t n) {
                std::printf("%s,%u,%u,%llu\n", kind, s.epoch, s.session, static_cast<unsigned long long>(n));
            };
            row("dispatch_ns", s.dispatch);
            row("settlement_ns", s.settlement);
            row("turn_ns", s.turn);
        }
        expect(std::fflush(stdout) == 0 && !std::ferror(stdout), "cannot write benchmark output");
    }
};
} // namespace

int main(int argc, char **argv)
{
    try {
        const bool one_turn = argc == 14 && std::string_view(argv[13]) == "--one-turn";
        const bool fixed_turns = argc == 15 && std::string_view(argv[13]) == "--turn-limit";
        const bool resume = argc == 16 && std::string_view(argv[13]) == "--resume-one";
        const unsigned limit = fixed_turns ? number(argv[14], 1, 64) : one_turn || resume ? 1 : 0;
        expect(one_turn || fixed_turns || resume || argc == 13 || (argc == 15 && std::string_view(argv[13]) == "--profile-csv" &&
               std::string_view(argv[14]) != argv[12]),
               "usage: bench_tool HOST PORT CA PAIRING_FILE WORKSPACE SESSIONS WARM_SECONDS "
               "EPOCH_SECONDS EPOCHS CHUNKS EVIDENCE_KEY METADATA_CSV [--profile-csv FILE]");
        expect(std::string_view(argv[5]) == "runtime-test", "unexpected benchmark workspace fixture label");
        const auto *profile = argc == 15 && !fixed_turns ? argv[14] : nullptr;
        const auto port = number(argv[2], 1, 65535), count = number(argv[6], 1, 12);
        expect((!limit && !profile) || count == 1, "correlated tool profiling requires exactly one session");
        const auto warm = number(argv[7], 0, 3600), duration = number(argv[8], 1, 3600);
        const auto epochs = number(argv[9], 5, 1000), chunks = number(argv[10], 1, max_chunks);
        Fixture fixture(chunks, argv[11]);
        Peer peer(argv[1], port, argv[3], argv[4], true);
        std::vector<Session> sessions(count);
        for (auto &s : sessions) {
            s.job = std::make_unique<Job>(fixture);
            if (resume) {
                Id target{};
                const std::string_view hex_id(argv[14]);
                expect(hex_id.size() == 32, "resume requires a 32-digit session ID");
                for (unsigned i = 0; i < target.size(); ++i) {
                    const auto part = hex_id.substr(2 * i, 2);
                    unsigned byte = 0;
                    const auto parsed = std::from_chars(part.data(), part.data() + part.size(), byte, 16);
                    expect(parsed.ec == std::errc{} && parsed.ptr == part.data() + 2, "invalid session ID");
                    target[i] = static_cast<std::remove_reference_t<decltype(target[i])>>(byte);
                }
                const auto cursor = std::stoull(argv[15]);
                peer.bind(s, target, cursor);
            } else
                peer.bind(s);
        }
        const auto measured = Clock::now() + std::chrono::seconds(warm);
        Workload workload{peer, fixture, sessions, duration, epochs, profile != nullptr, limit, measured,
                          measured + std::chrono::seconds(duration * epochs), {}};
        if (resume) workload.sequence = 1000;
        if (std::getenv("RELMOOR_BENCH_WARM_BARRIER") && !limit) {
            expect(warm > 0 && !profile, "warm barrier requires unprofiled warmup");
            workload.measured = workload.end = Time::max();
            workload.strict_windows = true;
            workload.run(measured);
            std::fprintf(stderr, "WARM DRAINED\n");
            std::fflush(stderr);
            expect(std::getchar() == '\n', "warm barrier released without a measurement request");
            workload.measured = Clock::now();
            workload.end = workload.measured + std::chrono::seconds(duration * epochs);
        }
        workload.run(workload.end);
        std::ofstream out(argv[12]);
        out << audit_header;
        for (const auto &r : workload.records) audit_row(out, r, chunks);
        out.close();
        expect(bool(out), "cannot write durable tool audit metadata");
        if (profile) workload.write_profiles(profile);
        workload.print();
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "bench_tool: %s\n", e.what());
        return 1;
    }
}
