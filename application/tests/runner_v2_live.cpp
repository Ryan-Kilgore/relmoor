#include "bench_turn_v2.hpp"

#include <unistd.h>

namespace {
using namespace bench_turn_v2;

struct Cut {
    Fixture &fixture;
    Session session;
    Peer *runner = nullptr;
    bool reconcile = false;
    unsigned reconciliations = 0, parked = 0;
    Id client_probe{};
    bool client_pong = false;

    void client_notice(const Notice &n)
    {
        if (const auto *event = std::get_if<events::Pong>(&n)) {
            expect(client_probe != Id{} && event->request == client_probe && !client_pong,
                   "misaddressed same-binding client Pong");
            client_pong = true;
            return;
        }
        if (std::holds_alternative<events::Preview>(n)) return;
        const auto at = Clock::now();
        if (const auto *event = std::get_if<events::Durable>(&n)) {
            expect(event->attachment == session.attachment, "durable record escaped its attachment");
            if (event->durable.has_status() && event->durable.status().phase() == v2::ExecutionStatus::RECONCILING)
                ++parked;
            durable(session, event->durable, at, 0, &fixture, nullptr, true, reconcile);
        } else {
            expect(admitted(session, n, at), "CLIENT received non-client traffic");
        }
    }

    void runner_notice(const Notice &n)
    {
        auto &j = *session.job;
        if (const auto *open = std::get_if<events::ToolOpen>(&n); open && reconcile) {
            expect(open->preface.mode == wire::ToolMode::reconcile &&
                   open->preface.attempt == j.address, "recovery did not challenge the original attempt");
        } else if (const auto *event = std::get_if<events::ToolReady>(&n)) {
            expect(reconcile && event->preface.mode == wire::ToolMode::reconcile &&
                   event->preface.attempt == j.address && reconciliations++ == 0,
                   "duplicate or changed recovery challenge");
            j.stream = event->stream;
            const auto *w = runner->backend->welcome();
            expect(w && j.runner.reconcile(*w, {j.address, wire::ToolMode::reconcile, nullptr}, j.reply) ==
                   relmoor::RunnerResult::ready, "original journal could not answer recovery challenge");
        } else {
            tool_notice(*runner, session, fixture, n, Clock::now());
        }
    }
};

void run_cut(const char *ca, unsigned port, const char *pairing, const char *evidence, const char *audit_path,
             const char *fence)
{
    Fixture fixture(8, evidence);
    Cut cut{fixture, {}};
    auto &s = cut.session;
    s.job = std::make_unique<Job>(fixture);
    Peer client("127.0.0.1", port, ca, pairing, false);
    auto a = std::make_unique<Peer>("127.0.0.1", port, ca, pairing, true);
    cut.runner = a.get();
    client.bind(s);
    client.context = a->context = &cut;
    client.callback = [](void *p, const Notice &n) { static_cast<Cut *>(p)->client_notice(n); };
    a->callback = [](void *p, const Notice &n) { static_cast<Cut *>(p)->runner_notice(n); };
    std::uint64_t turn = 0;
    expect(launch(client, s, turn, 0, Clock::now() + control_timeout), "submit tool prompt");
    const auto drive = [](auto ready, Peer &x, Peer &y, const char *message) {
        Backend *peers[] = {x.backend.get(), y.backend.get()};
        expect(bench_v2::drive(peers, Clock::now() + control_timeout, ready), message);
    };
    drive([&] { return s.job->reply.size() && s.turn.admitted != Time{}; },
          client, *a, "A did not receive and journal an addressed effect");
    const auto original = s.job->serialized_completion;
    expect(!original.empty() && !s.turn.joined, "journal must precede any runner observation");
    std::unique_ptr<Peer> replacement;
    if (fence) {
        auto &job = *s.job;
        drive([&] {
            while (job.next + 1 < job.reply.size() && advance_tool(*a, s)) {}
            return s.turn.observed == fixture.chunks;
        }, client, *a, "old runner output did not commit before the signed report");

        const auto hold = std::string(fence) + "/hold", queued_report = std::string(fence) + "/queued";
        std::ofstream marker(hold);
        marker.close();
        expect(bool(marker), "cannot hold DB ingress");
        drive([&] { return advance_tool(*a, s); }, client, *a, "old signed report did not queue locally");
        drive([&] { return access(queued_report.c_str(), F_OK) == 0; }, client, *a,
              "old signed report did not reach held DB ingress");

        replacement = std::make_unique<Peer>("127.0.0.1", port, ca, pairing, true);
        expect(replacement->backend->welcome()->instance_id() != a->backend->welcome()->instance_id(),
               "replacement must use a different runner instance");
        auto ping = command();
        ping.mutable_ping();
        cut.client_probe = id(ping.request_id());
        expect(queued(client.backend->submit(ping)), "queue same-binding client Ping");
        drive([&] { return cut.client_pong; }, client, *replacement, "runner replacement retired the same-binding client");
        job.next = 0;
        s.turn.submitted = {};
        cut.reconcile = true;
        expect(unlink(hold.c_str()) == 0, "release stale DB ingress after replacement");
    }
    s.job->reply.reset();
    cut.reconcile = true;
    a.reset();

    Peer b("127.0.0.1", port, ca, pairing, true, 2);
    auto ping = command();
    ping.mutable_ping();
    struct Probe { Id request; bool pong = false; } probe{id(ping.request_id())};
    b.context = &probe;
    b.callback = [](void *p, const Notice &n) {
        auto &probe = *static_cast<Probe *>(p);
        const auto *event = std::get_if<events::Pong>(&n);
        expect(event && event->request == probe.request && !probe.pong,
               "B received A's grant or challenge or a miscorrelated probe");
        probe.pong = true;
    };
    expect(queued(b.backend->submit(ping)), "queue B's Ping");
    drive([&] { return probe.pong; }, client, b, "B is not an authenticated independent runner");
    expect(!s.turn.joined, "A's disconnect was treated as evidence");

    a = replacement ? std::move(replacement) : std::make_unique<Peer>("127.0.0.1", port, ca, pairing, true);
    cut.runner = a.get();
    a->context = &cut;
    a->callback = [](void *p, const Notice &n) { static_cast<Cut *>(p)->runner_notice(n); };
    Backend *peers[] = {client.backend.get(), a->backend.get(), b.backend.get()};
    const auto deadline = Clock::now() + control_timeout;
    while (!complete(s)) {
        const auto before = a->signal + client.signal;
        expect(bench_v2::drive(peers, deadline, [&] {
            return complete(s) || (s.job->reply.size() && s.turn.submitted == Time{}) ||
                   before != a->signal + client.signal;
        }), "A's reconciliation did not finish");
        if (s.job->reply.size() && s.turn.submitted == Time{} && !advance_tool(*a, s)) {
            (void)bench_v2::drive(peers, std::min(deadline, Clock::now() + 1ms), [&] { return complete(s); });
        }
        expect(Clock::now() < deadline, "A's reconciled observation was not settled");
    }
    expect(cut.parked == 1 && cut.reconciliations == 1 &&
           s.job->serialized_completion == original && s.job->acknowledged,
           "recovery changed the original signed report or did not acknowledge it");
    std::ofstream out(audit_path);
    out << audit_header;
    audit_row(out, record(s, 0), fixture.chunks);
    out.close();
    expect(bool(out), "write recovered tool audit");
}
} // namespace

int main(int argc, char **argv)
{
    try {
        expect(argc == 6 || argc == 7, "usage: runner_v2_live CA PORT SEED EVIDENCE AUDIT_CSV [FENCE_DIR]");
        run_cut(argv[1], number(argv[2], 1, 65535), argv[3], argv[4], argv[5], argc == 7 ? argv[6] : nullptr);
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "runner_v2_live: %s\n", e.what());
        return 1;
    }
}
