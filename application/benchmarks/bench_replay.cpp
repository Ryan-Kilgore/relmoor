// Replay exact RELMOOR DurableEvent bytes from zero and a positive cursor.
// Each acknowledgment mode gets an unreported warm replay before measured runs.
#include "bench_turn_v2.hpp"

namespace {
using namespace bench_turn_v2;
constexpr std::size_t max_events = 1'000'000, max_bytes = 256 * 1024 * 1024;
constexpr auto replay_timeout = 600s;

struct Sha256 {
    std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> ctx{EVP_MD_CTX_new(), EVP_MD_CTX_free};
    Sha256() { expect(ctx && EVP_DigestInit_ex(ctx.get(), EVP_sha256(), nullptr) == 1, "cannot initialize replay digest"); }
    void add(const void *p, std::size_t n)
    {
        expect(EVP_DigestUpdate(ctx.get(), p, n) == 1, "cannot update replay digest");
    }
    void event(std::string_view proto)
    {
        unsigned char length[8];
        for (unsigned i = 0; i < sizeof(length); ++i) length[i] = static_cast<unsigned char>(std::uint64_t(proto.size()) >> (8 * i));
        add(length, sizeof(length));
        add(proto.data(), proto.size());
    }
    wire::Digest finish()
    {
        wire::Digest hash;
        unsigned length = 0;
        expect(EVP_DigestFinal_ex(ctx.get(), hash.data(), &length) == 1 && length == hash.size(), "cannot finalize replay digest");
        return hash;
    }
};

struct BinaryHash {
    Sha256 hash;
    unsigned chunks;
    std::uint64_t count = 0;

    explicit BinaryHash(unsigned count) : chunks(count) {}

    void event(const v2::DurableEvent &e)
    {
        if (!e.has_tool_output()) return;
        const auto &c = e.tool_output();
        expect(c.sequence() && c.sequence() <= chunks && c.channel() == v2::STDOUT &&
               c.data() == Fixture::block(c.sequence() - 1), "replayed binary chunk mismatch");
        const std::uint32_t words[] = {c.sequence(), static_cast<std::uint32_t>(c.channel()), chunk_size};
        unsigned char header[12];
        for (unsigned i = 0; i < 3; ++i)
            for (unsigned j = 0; j < 4; ++j) header[4 * i + j] = static_cast<unsigned char>(words[i] >> (24 - 8 * j));
        hash.add(header, sizeof(header));
        hash.add(c.data().data(), c.data().size());
        ++count;
    }

    wire::Digest finish()
    {
        expect(count, "binary replay contains no chunks");
        return hash.finish();
    }
};

struct History {
    Id session{};
    std::vector<std::string> events;
    std::size_t bytes = 0;

    void append(const v2::DurableEvent &e)
    {
        expect(e.sequence() == events.size() + 1 && events.size() < max_events && e.ByteSizeLong() <= max_bytes - bytes,
               "history capture limit or cursor violated");
        auto &data = events.emplace_back();
        expect(e.SerializeToString(&data), "cannot serialize durable history");
        bytes += data.size();
    }

    struct Signature { wire::Digest exact, binary{}; };

    Signature signature(std::uint64_t after, unsigned chunks) const
    {
        Sha256 exact;
        std::optional<BinaryHash> binary;
        if (chunks) binary.emplace(chunks);
        for (std::size_t i = after; i < events.size(); ++i) {
            exact.event(events[i]);
            if (binary) {
                v2::DurableEvent e;
                expect(e.ParseFromString(events[i]) && e.sequence() == i + 1, "invalid captured history cursor");
                binary->event(e);
            }
        }
        Signature result{exact.finish(), {}};
        if (binary) result.binary = binary->finish();
        return result;
    }
};

struct Generator {
    Peer &peer;
    Fixture *fixture;
    unsigned expected;
    Session &session;
    History &history;
    Acks acks;
    std::uint64_t sequence = 0;

    void notice(const Notice &n)
    {
        const auto at = Clock::now();
        if (acks.receive(n)) return;
        expect(addressed_session(n) == session.id, "record for wrong fixture session");
        if (const auto *event = std::get_if<events::Durable>(&n)) {
            expect(event->attachment == session.attachment, "fixture event on wrong attachment");
            durable(session, event->durable, at, expected, fixture);
            history.append(event->durable);
        } else if (const auto *event = std::get_if<events::Preview>(&n)) {
            // The live capture deliberately excludes the ephemeral lane.
            return;
        } else if (!admitted(session, n, at)) {
            expect(fixture != nullptr, "unexpected tool in streaming history");
            tool_notice(peer, session, *fixture, n, at);
        }
    }

    void run(unsigned turns, std::ofstream &audit)
    {
        peer.context = this;
        peer.callback = [](void *ctx, const Notice &n) { static_cast<Generator *>(ctx)->notice(n); };
        for (unsigned i = 0; i < turns; ++i) {
            const auto deadline = Clock::now() + turn_timeout;
            while (session.ack_sent != session.cursor) {
                const bool pressure = !acks.normal(peer, session);
                if (session.ack_sent == session.cursor) break;
                expect(Clock::now() < deadline, "cannot queue generation bookmark");
                peer.wait(deadline, pressure);
            }
            while (!launch(peer, session, sequence, 0)) {
                expect(Clock::now() < deadline, "cannot submit generation prompt");
                peer.wait(deadline, true);
            }
            while (!complete(session)) {
                expect(Clock::now() < deadline, "history generation turn timed out");
                bool pressure = !acks.normal(peer, session);
                if (session.job) while (session.job->reply.size() && session.turn.submitted == Time{}) {
                    if (!advance_tool(peer, session)) { pressure = true; break; }
                }
                peer.wait(deadline, pressure);
            }
            if (audit.is_open()) {
                audit_row(audit, record(session, 0), fixture->chunks);
                expect(bool(audit), "cannot write target audit row");
            }
            retire(session);
        }
        const auto deadline = Clock::now() + control_timeout;
        while (session.ack_confirmed != session.cursor || session.ack_pending) {
            expect(Clock::now() < deadline, "history generation bookmark did not drain");
            peer.wait(deadline, !acks.normal(peer, session));
        }
        peer.fence(session);
        expect(session.cursor == history.events.size() && session.cursor >= 2, "insufficient, noncontiguous generated history");
    }
};

struct Result {
    unsigned epoch, window;
    std::uint64_t after, latest, elapsed, bytes, contended_turns, began_ns, finished_ns;
    std::string hash;
};
struct WriterAudit { Id session; std::uint64_t cursor, events, bytes; std::string sha256; };
struct Writer {
    Session session;
    std::string display;
    std::uint64_t model_events = 0, during = 0;
};

struct Replay {
    Peer &peer;
    const History &history;
    unsigned window, expected, chunks;
    std::uint64_t after, latest = history.events.size();
    Session target;
    std::vector<Writer> writers;
    Acks acks;
    std::vector<v2::DurableEvent> &events;
    std::size_t bytes = 0;
    std::uint64_t sequence = 0, contended_turns = 0;
    Time started{}, stopped{};
    bool running = false;

    bool send_target_acks()
    {
        // Keep control correlations in reserve for contender admission and ACKs.
        while (target.ack_sent < target.cursor) {
            const auto next = std::min(latest, target.ack_sent + window);
            if (next > target.cursor) return true;
            if (target.ack_pending >= 48 || !acks.offer(peer, target, next)) return false;
        }
        return true;
    }

    bool writer_work(Writer &w)
    {
        auto &s = w.session;
        if (!acks.normal(peer, s)) return false;
        if (running && target.cursor < latest && s.turn.start == Time{} && s.ack_sent == s.cursor)
            return launch(peer, s, sequence, 0);
        return true;
    }

    void stamp_end()
    {
        if (stopped == Time{} && peer.setup_done && target.cursor == latest && target.ack_sent == latest)
            stopped = Clock::now();
    }

    void notice(const Notice &n)
    {
        const auto at = Clock::now();
        if (acks.receive(n)) return;
        const auto sid = addressed_session(n);
        if (sid == target.id) {
            const auto *event = std::get_if<events::Durable>(&n);
            expect(event && event->attachment == target.attachment &&
                   event->durable.sequence() == target.cursor + 1 && target.cursor < latest,
                   "invalid replay record, noncontiguous cursor or replayed Preview");
            const auto size = event->durable.ByteSizeLong();
            expect(events.size() < max_events && size <= max_bytes - bytes, "replay capture limit exceeded");
            events.emplace_back().CopyFrom(event->durable);
            bytes += size;
            target.cursor = event->durable.sequence();
            send_target_acks();
            stamp_end();
            return;
        }
        const auto w = std::ranges::find_if(writers, [&](const auto &x) { return x.session.id == sid; });
        expect(w != writers.end(), "unexpected replay writer notice");
        auto &s = w->session;
        if (std::holds_alternative<events::Preview>(n)) return;
        if (const auto *event = std::get_if<events::Durable>(&n)) {
            expect(event->attachment == s.attachment, "contender event on wrong attachment");
            durable(s, event->durable, at, expected, nullptr, nullptr, false);
            if (event->durable.has_assistant_message()) {
                const auto &text = event->durable.assistant_message().display_text();
                expect(text.size() <= max_bytes - w->display.size(), "contender payload limit exceeded");
                w->display.append(text);
                ++w->model_events;
            }
        } else expect(admitted(s, n, at), "unexpected contender event or receipt");
        if (complete(s)) {
            if (running && target.cursor < latest) {
                ++w->during;
                ++contended_turns;
            }
            retire(s);
            writer_work(*w);
        }
    }

    Result run(unsigned epoch, const History::Signature &wanted, std::vector<WriterAudit> &audit)
    {
        for (auto &w : writers) peer.bind(w.session);
        peer.context = this;
        peer.callback = [](void *ctx, const Notice &n) { static_cast<Replay *>(ctx)->notice(n); };
        events.clear();
        started = Clock::now();
        const auto deadline = started + replay_timeout;
        while (!peer.start_binding(target, history.session, after, latest)) {
            expect(Clock::now() < deadline, "cannot queue replay attach");
            peer.wait(deadline, true);
        }
        running = true;
        try {
            while (stopped == Time{}) {
                bool pressure = !send_target_acks();
                stamp_end();
                if (stopped != Time{}) break;
                for (auto &w : writers) pressure |= !writer_work(w);
                expect(Clock::now() < deadline, "replay deadline exceeded");
                peer.wait(deadline, pressure);
            }
        } catch (const std::exception &e) {
            throw std::runtime_error(std::string(e.what()) + " (cursor " + std::to_string(target.cursor) + "/" +
                std::to_string(latest) + ", ACK queued=" + std::to_string(target.ack_sent) + ", ACK confirmed=" +
                std::to_string(target.ack_confirmed) + ", contender turns=" + std::to_string(contended_turns) + ")");
        }
        running = false;
        peer.finish_binding();
        for (const auto &w : writers) expect(w.during, "contender did not complete while target history was arriving");
        for (;;) {
            bool pending = target.ack_pending != 0 || target.ack_confirmed != latest;
            bool pressure = false;
            for (auto &w : writers) {
                pressure |= !writer_work(w);
                const auto &s = w.session;
                pending |= s.turn.start != Time{} || s.cursor != s.ack_confirmed || s.ack_pending != 0;
            }
            if (!pending) break;
            expect(Clock::now() < deadline, "replay ACK or contender drain timed out");
            peer.wait(deadline, pressure);
        }
        for (auto &w : writers) {
            peer.fence(w.session);
            expect(w.session.completed == w.model_events && w.display.size() == w.model_events * expected &&
                   w.display.find_first_not_of('x') == std::string::npos, "invalid durable contender payload");
            Sha256 hash;
            hash.add(w.display.data(), w.display.size());
            audit.push_back({w.session.id, w.session.cursor, w.model_events, w.display.size(), hex(hash.finish())});
        }
        // No serialization, binary hashing or exact history comparison in the timed interval.
        expect(events.size() == latest - after && stopped > started, "incomplete captured replay");
        Sha256 exact;
        std::optional<BinaryHash> binary;
        if (chunks) binary.emplace(chunks);
        std::string serialized;
        std::size_t serialized_bytes = 0;
        for (std::size_t i = 0; i < events.size(); ++i) {
            const auto &event = events[i];
            expect(event.SerializeToString(&serialized) && serialized == history.events[after + i], "durable replay bytes differ");
            exact.event(serialized);
            if (binary) binary->event(event);
            serialized_bytes += serialized.size();
        }
        const auto digest = exact.finish();
        expect(serialized_bytes == bytes && digest == wanted.exact && (!binary || binary->finish() == wanted.binary),
               "replay digest or byte count differs");
        return {epoch, window, after, latest, ns(started, stopped), bytes, contended_turns,
                ns(started), ns(stopped), hex(digest)};
    }
};
} // namespace

int main(int argc, char **argv)
{
    const char *phase = "setup";
    try {
        expect(argc == 10 || argc == 12 || argc == 14 || argc == 18,
               "usage: bench_replay HOST PORT CA PAIRING_FILE WORKSPACE TURNS EXPECTED_BYTES EPOCHS WINDOW "
               "[EVIDENCE_PEM CHUNKS [--audit TARGET_CSV [--contenders COUNT STREAM_BYTES WRITER_CSV]]]");
        expect(std::string_view(argv[5]) == "runtime-test", "unexpected benchmark workspace fixture label");
        const auto port = number(argv[2], 1, 65535), turns = number(argv[6], 2, 100000);
        const auto expected = number(argv[7], 1, wire::max_display), epochs = number(argv[8], 1, 1000);
        const auto window = number(argv[9], 2, 32);
        const unsigned chunks = argc >= 12 ? number(argv[11], 1, max_chunks) : 0;
        std::unique_ptr<Fixture> fixture;
        if (chunks) fixture = std::make_unique<Fixture>(chunks, argv[10]);
        expect(argc < 14 || std::string_view(argv[12]) == "--audit", "invalid target audit option");
        expect(argc < 18 || (std::string_view(argv[14]) == "--contenders" && std::string_view(argv[13]) != argv[17]),
               "invalid contender option or duplicate audit path");
        const unsigned contenders = argc == 18 ? number(argv[15], 1, 4) : 0;
        const unsigned contender_bytes = argc == 18 ? number(argv[16], 1, 240000) : 0;
        std::ofstream target_audit;
        if (argc >= 14) {
            target_audit.open(argv[13]);
            expect(bool(target_audit), "cannot open target audit metadata");
            target_audit << audit_header;
        }
        History history;
        {
            Peer peer(argv[1], port, argv[3], argv[4], bool(fixture));
            Session session;
            if (fixture) session.job = std::make_unique<Job>(*fixture);
            peer.bind(session);
            history.session = session.id;
            phase = "history generation";
            Generator gen{peer, fixture.get(), expected, session, history, {}};
            gen.run(turns, target_audit);
        }
        if (target_audit.is_open()) {
            target_audit.close();
            expect(bool(target_audit), "cannot write target audit metadata");
        }
        const auto midpoint = history.events.size() / 2;
        const std::array<History::Signature, 2> signatures{history.signature(0, chunks), history.signature(midpoint, chunks)};
        std::vector<Result> results;
        results.reserve(4 * epochs);
        std::vector<WriterAudit> writer_audit;
        writer_audit.reserve(4 * (epochs + 1) * contenders);
        std::vector<v2::DurableEvent> events;
        events.reserve(history.events.size());
        // Each sample reconnects one client; it does not introduce a new client.
        const auto instance = id(request_id());
        phase = "replay";
        for (unsigned mode = 0; mode < 2; ++mode) for (unsigned suffix = 0; suffix < 2; ++suffix) {
            const auto ack_window = mode ? window : 1;
            const auto after = suffix ? midpoint : 0;
            for (unsigned epoch = 0; epoch <= epochs; ++epoch) {
                Peer peer(argv[1], port, argv[3], argv[4], false, 0, instance);
                Replay replay{.peer = peer, .history = history, .window = ack_window, .expected = contender_bytes,
                              .chunks = chunks, .after = after, .target = {}, .writers = std::vector<Writer>(contenders),
                              .acks = {}, .events = events};
                auto result = replay.run(epoch ? epoch - 1 : no_epoch, signatures[suffix], writer_audit);
                if (epoch) results.push_back(std::move(result));
            }
        }
        if (contenders) {
            std::ofstream out(argv[17]);
            out << "session_id,after_sequence,latest_sequence,model_events,model_bytes,sha256\n";
            for (const auto &w : writer_audit)
                out << uuid(bytes(w.session)) << ",0," << w.cursor << ',' << w.events << ',' << w.bytes << ',' << w.sha256 << '\n';
            out.close();
            expect(bool(out), "cannot write contender audit metadata");
        }
        const auto session = uuid(bytes(history.session));
        std::puts("session,mode,epoch,after_sequence,latest_sequence,events,event_bytes,elapsed_ns,events_per_second,bytes_per_second,sha256,contended_turns,epoch_start_ns,epoch_end_ns");
        for (const auto &r : results) {
            const auto elapsed = static_cast<double>(r.elapsed) / second;
            std::printf("%s,%s,%u,%llu,%llu,%llu,%llu,%llu,%.3f,%.3f,%s,%llu,%llu,%llu\n", session.c_str(),
                r.window == 1 ? "per_event" : "window", r.epoch,
                static_cast<unsigned long long>(r.after), static_cast<unsigned long long>(r.latest),
                static_cast<unsigned long long>(r.latest - r.after), static_cast<unsigned long long>(r.bytes),
                static_cast<unsigned long long>(r.elapsed), (r.latest - r.after) / elapsed, r.bytes / elapsed, r.hash.c_str(),
                static_cast<unsigned long long>(r.contended_turns), static_cast<unsigned long long>(r.began_ns),
                static_cast<unsigned long long>(r.finished_ns));
        }
        expect(std::fflush(stdout) == 0 && !std::ferror(stdout), "cannot write replay results");
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "bench_replay: %s: %s\n", phase, e.what());
        return 1;
    }
}
