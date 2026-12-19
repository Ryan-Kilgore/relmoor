#include "bench_turn_v2.hpp"

namespace {
using namespace bench_turn_v2;

struct Delivery {
    Session session;
    StreamId stream = -1;
    std::uint64_t execution = 0, preview_sequence = 0;
    std::string final;
    bool admitted = false, completed = false;
};

struct Batch {
    std::array<Delivery, 8> turns;
    Acks acks;
    Id ping{};
    bool preview = false, pong = false;

    void notice(const Notice &n) {
        if (acks.receive(n)) return;
        if (const auto *r = std::get_if<events::Preview>(&n)) {
            for (auto &t : turns) {
                if (r->session != t.session.id) continue;
                const auto &p = r->preview;
                identify_stream(t, r->stream);
                expect(r->attachment == t.session.attachment && !t.completed && t.final.empty() &&
                       p.as_of == t.session.cursor && p.sequence > t.preview_sequence &&
                       p.gap == (p.sequence - t.preview_sequence != 1) && p.epoch == 1 &&
                       p.call_id.empty() && p.action.empty() && !p.text.empty() &&
                       p.text.find_first_not_of('x') == p.text.npos, "invalid streamed preview");
                t.preview_sequence = p.sequence;
                identify(t, p.execution_id);
                preview = true;
                return;
            }
        }
        if (const auto *p = std::get_if<events::Pong>(&n)) {
            expect(p->request == ping && !pong, "uncorrelated Pong");
            pong = true;
            std::puts("pong");
            std::fflush(stdout);
            return;
        }
        if (std::holds_alternative<events::PingTimeout>(n))
            throw std::runtime_error("streaming probe timed out");
        if (const auto *r = std::get_if<events::Receipt>(&n)) {
            for (auto &t : turns) {
                if (r->reply.request_id() != t.session.turn.request) continue;
                expect(!t.admitted && r->reply.has_admitted() &&
                       r->reply.admitted().session_id() == raw(t.session.id), "incorrect prompt receipt");
                identify(t, r->reply.admitted().execution_id());
                t.admitted = true;
                return;
            }
        }
        if (const auto *r = std::get_if<events::Durable>(&n)) {
            for (auto &t : turns) {
                auto &s = t.session;
                if (r->session != s.id) continue;
                const auto &e = r->durable;
                identify_stream(t, r->stream);
                expect(r->attachment == s.attachment && e.sequence() == ++s.cursor && !t.completed,
                       "incorrect replay cursor or attachment");
                identify(t, e.execution_id());
                if (e.has_assistant_message()) {
                    expect(t.final.empty() && e.assistant_message().epoch() == 1, "unexpected second final or epoch");
                    t.final = e.assistant_message().display_text();
                }
                if (e.has_status()) {
                    const auto phase = e.status().phase();
                    expect(phase != v2::ExecutionStatus::FAILED && phase != v2::ExecutionStatus::CANCELED,
                           "streaming turn failed");
                    t.completed = phase == v2::ExecutionStatus::COMPLETED;
                }
                return;
            }
        }
        throw std::runtime_error("unexpected SDK observation");
    }

    static void identify_stream(Delivery &t, StreamId stream) {
        expect(stream > 0 && stream % 4 == 0 && (t.stream < 0 || stream == t.stream),
               "different or invalid Session lane");
        t.stream = stream;
    }

    static void identify(Delivery &t, std::uint64_t execution) {
        expect(execution && (!t.execution || execution == t.execution), "different execution on session");
        t.execution = execution;
    }
};

void run(unsigned port, const char *ca, const char *seed, const char *metadata) {
    Peer peer("127.0.0.1", port, ca, seed, false);
    Batch batch;
    peer.context = &batch;
    peer.callback = [](void *ctx, const Notice &n) { static_cast<Batch *>(ctx)->notice(n); };
    for (auto &t : batch.turns) peer.bind(t.session);
    unsigned label = 0;
    for (auto &t : batch.turns) {
        auto request = command();
        t.session.turn.request = request.request_id();
        auto &prompt = *request.mutable_prompt();
        prompt.set_session_id(bytes(t.session.id));
        prompt.set_text("benchmark stream");
        (*prompt.mutable_labels())[label++ % 2 == 0 ? "even_stream" : "odd_stream"] = "checked";
        expect(queued(peer.backend->submit(request)), "could not submit streaming prompt");
    }
    const auto deadline = Clock::now() + 22s;
    while (true) {
        bool drained = batch.pong;
        if (batch.preview && batch.ping == Id{}) {
            auto request = command();
            request.mutable_ping();
            if (queued(peer.backend->submit(request))) batch.ping = id(request.request_id());
        }
        for (auto &t : batch.turns) {
            auto &s = t.session;
            batch.acks.normal(peer, s);
            drained &= t.admitted && t.completed && s.ack_confirmed == s.cursor && !s.ack_pending;
        }
        if (drained) break;
        expect(Clock::now() < deadline, "stream or cursor drain timed out");
        peer.wait(deadline, false);
    }
    std::ofstream out(metadata);
    out << "session_id,after_sequence,latest_sequence,model_events,model_bytes,sha256\n";
    for (const auto &t : batch.turns) {
        expect(t.final == std::string(32768, 'x'), "incorrect streamed final");
        wire::Digest digest;
        std::size_t length;
        expect(EVP_Q_digest(nullptr, "SHA256", nullptr, t.final.data(), t.final.size(),
                            digest.data(), &length) && length == digest.size(), "digest failed");
        out << uuid(raw(t.session.id)) << ",0," << t.session.cursor << ",1," << t.final.size()
            << ',' << hex(digest) << '\n';
    }
    out.close();
    expect(bool(out), "writing stream audit metadata");
}
}

int main(int argc, char **argv) {
    try {
        if (argc != 5) return 2;
        run(number(argv[1], 1, 65535), argv[2], argv[3], argv[4]);
        return 0;
    } catch (const bench_v2::Disconnected &e) {
        std::fprintf(stderr, "association fenced: %s\n", e.what());
        return 75;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s\n", e.what());
        return 1;
    }
}
