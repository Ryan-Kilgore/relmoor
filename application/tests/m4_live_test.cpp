#include <iostream>
#include "bench_turn_v2.hpp"

#include <chrono>
#include <cstdio>
#include <poll.h>
#include <memory>
#include <string>
#include <vector>

namespace {
using namespace bench_turn_v2;
using namespace std::chrono_literals;

struct PendingTool {
    wire::Attempt address{};
    StreamId stream = -1;
    std::string args_json{};
    std::unique_ptr<Job> job;
    std::unique_ptr<relmoor::Runner> custom_runner;
    Time ready_at{};
    bool dispatched = false;
    bool cancel_received = false;
    bool settled_sent = false;
    bool lost = false;
    bool acked = false;
};

Submit send_saved_record(Backend &backend, StreamId stream, const Job &job, unsigned index,
                         v2::RunnerToolRecord &metadata, bool fin)
{
    if (const auto *chunk = job.reply.chunk(index))
        return backend.send_tool_chunk(stream, *chunk);
    if (metadata.body_case() == v2::RunnerToolRecord::BODY_NOT_SET)
        expect(job.reply.make_record(index, metadata), "cannot frame saved tool metadata");
    return backend.send_tool(stream, metadata, fin);
}

struct MultiSession {
    Fixture &fixture;
    Session session;
    Peer *client = nullptr;
    Peer *runner = nullptr;
    unsigned runner_index = 0;
    Acks acks{};
    std::vector<PendingTool> open_tools{};
    unsigned status_replies = 0, tool_rows = 0;
    unsigned observations = 0, control_replies = 0, failures = 0;
    unsigned previews = 0;
    Id status_request{};
    bool received_status = false;
    bool canceled_terminal = false;
    bool completed_terminal = false;
    Id interrupt_request{};
    Id failure_request{};
    bool received_failure = false, received_summary = false;
    Id watch_request{}, watch_id{}, probe_request{};
    StreamId watch_stream = -1;
    bool pong = false, defer_result = false, binary_output = false, binary_final = false;
    std::chrono::milliseconds slow_delay{0};
    std::string slow_path{};

    void on_client(const Notice &n)
    {
        if (const auto *event = std::get_if<events::Preview>(&n)) {
            expect(event->attachment == session.attachment && event->session == session.id &&
                   event->preview.as_of == session.cursor && !event->preview.text.empty(),
                   "allocation preview escaped its Session frontier");
            ++previews;
            return;
        }
        if (const auto *event = std::get_if<events::Watching>(&n)) {
            expect(event->request == watch_request && watch_stream < 0, "mismatched WatchStarted");
            watch_stream = event->stream;
            watch_id = event->watch;
            return;
        }
        if (const auto *event = std::get_if<events::Summary>(&n)) {
            expect(event->request == watch_request && event->watch == watch_id && event->stream == watch_stream,
                   "summary escaped its Watch lane");
            received_summary = true;
            return;
        }
        const auto at = Clock::now();
        if (const auto *event = std::get_if<events::Receipt>(&n); event && event->request == interrupt_request) return;
        if (acks.receive(n)) return;
        if (const auto *event = std::get_if<events::Durable>(&n)) {
            expect(event->session == session.id && event->attachment == session.attachment, "durable escaped attachment");
            const auto &d = event->durable;
            expect(d.sequence() == session.cursor + 1, "noncontiguous Session replay");
            session.cursor = d.sequence();
            if (d.has_tool_observation()) {
                if (binary_output) {
                    const auto &row = d.tool_observation();
                    expect(open_tools.size() == 1 && tool_rows == fixture.chunks &&
                           row.operation_id() == open_tools.front().address.operation &&
                           row.disposition().outcome() == v2::SUCCEEDED &&
                           row.disposition().final_sequence() == fixture.chunks, "wrong signed durable observation");
                }
                ++observations;
            }
            if (d.has_tool_output()) {
                const auto index = tool_rows++;
                if (binary_output) {
                    expect(open_tools.size() == 1 && index < fixture.chunks && !observations,
                           "raw output after completion, without a dispatch, or beyond the signed count");
                    const auto &t = open_tools.front();
                    const auto &chunk = t.job->saved_chunks[index];
                    const auto &row = d.tool_output();
                    expect(row.operation_id() == t.address.operation && d.execution_id() == t.address.execution &&
                           row.sequence() == chunk.sequence && row.channel() == chunk.channel &&
                           row.data() == std::string_view(reinterpret_cast<const char *>(chunk.bytes.data()), chunk.bytes.size()),
                           "signed binary output changed across storage or replay");
                }
            }
            if (binary_output && d.has_assistant_message()) {
                expect(!binary_final && observations == 1 && d.assistant_message().display_text() == "ok:1",
                       "signed binary turn continued incorrectly");
                binary_final = true;
            }
            if (d.has_status()) {
                if (d.status().phase() == v2::ExecutionStatus::COMPLETED) {
                    completed_terminal = true;
                    session.turn.terminal = at;
                } else if (d.status().phase() == v2::ExecutionStatus::CANCELED) {
                    canceled_terminal = true;
                    session.turn.terminal = at;
                } else if (d.status().phase() == v2::ExecutionStatus::FAILED) {
                    throw std::runtime_error("turn failed: " + d.status().detail());
                }
            }
            (void)acks.normal(*client, session);
        } else if (const auto *event = std::get_if<events::Receipt>(&n)) {
            if (event->reply.has_server_status() && event->request == status_request) {
                expect(event->reply.server_status().db_ready(), "allocation gate lost database readiness");
                received_status = true;
            }
            if (event->reply.has_admitted() && event->reply.request_id() == session.turn.request) {
                session.turn.execution = event->reply.admitted().execution_id();
                session.turn.admitted = at;
            } else if (event->reply.has_acknowledged()) {
                // Interrupt or ack receipt.
            } else if (event->reply.has_failure()) {
                if (event->request == failure_request) { received_failure = true; return; }
                throw std::runtime_error("client failure: " + event->reply.failure().detail());
            }
        }
    }

    PendingTool *find_tool(const wire::Attempt &a)
    {
        for (auto &t : open_tools)
            if (t.address == a) return &t;
        return nullptr;
    }

    void sign_tool(PendingTool &t)
    {
        auto &j = *t.job;
        const auto rc = t.custom_runner->complete(j.permit, {j.chunks.data(), fixture.chunks},
            {v2::SUCCEEDED, {}, {}, false, {}}, id(request_id()), j.reply);
        expect(rc == relmoor::RunnerResult::ready, "SDK refused to sign drained tool completion");
    }

    void on_runner(const Notice &n)
    {
        if (const auto *r = std::get_if<events::Receipt>(&n)) {
            if (r->reply.has_session_list()) ++control_replies;
            if (r->reply.has_server_status()) {
                expect(r->reply.server_status().db_ready(), "database not ready during mixed-lane pressure");
                ++status_replies;
            }
            if (r->reply.has_failure()) {
                expect(runner->expected_failure == r->request, "uncorrelated proof failure");
                ++failures;
            }
        } else if (const auto *p = std::get_if<events::Pong>(&n)) {
            expect(p->request == probe_request && !pong, "miscorrelated or duplicate runner Pong");
            pong = true;
        } else if (std::holds_alternative<events::PingTimeout>(n)) {
            throw std::runtime_error("runner probe timed out");
        } else if (const auto *event = std::get_if<events::ToolRecord>(&n)) {
            const auto &a = event->preface.attempt;
            expect(event->preface.mode == wire::ToolMode::dispatch && event->tool.has_dispatch() &&
                   !find_tool(a), "unverified or duplicate tool dispatch");
            auto job = std::make_unique<Job>(fixture);
            auto runner_inst = std::make_unique<relmoor::Runner>(
                relmoor::RunnerIdentity{filled(1), filled(2), coordinate(0x42, runner_index),
                    coordinate(0x52, runner_index), coordinate(0x4f, 0), 1, 1, 1},
                *fixture.evidence, job->journal());
            auto &t = open_tools.emplace_back(PendingTool{
                .address = a,
                .stream = event->stream,
                .args_json = event->tool.dispatch().arguments_json(),
                .job = std::move(job),
                .custom_runner = std::move(runner_inst),
                .dispatched = true,
            });
            const auto *w = runner->backend->welcome();
            expect(w != nullptr, "runner missing welcome");
            auto &j = *t.job;
            j.address = a;
            j.stream = t.stream;
            j.dispatch = event->tool.dispatch();
            const relmoor::RunnerApproval any_read{nullptr, [](void *, const relmoor::RunnerInvocation &inv) noexcept {
                return inv.intent.primitive.action == "read_file" && inv.intent.primitive.version == 1;
            }};
            expect(t.custom_runner->begin(*w, {a, wire::ToolMode::dispatch, &j.dispatch}, any_read, j.permit) ==
                   relmoor::RunnerResult::ready, "SDK rejected tool begin");
            fixture.read({j.payload.data(), fixture.size()});
            for (unsigned i = 0; i < fixture.chunks; ++i) {
                auto *data = j.payload.data() + i * chunk_size;
                if (binary_output) {
                    data[0] = 0;
                    data[1] = static_cast<std::uint8_t>(0xffu - i);
                    data[chunk_size - 1] = static_cast<std::uint8_t>(i);
                }
                j.chunks[i] = {i + 1, binary_output && i % 2 ? v2::STDERR : v2::STDOUT, {data, chunk_size}};
            }
            if (!defer_result) sign_tool(t);
            t.ready_at = Clock::now();
            if (!slow_path.empty() && t.args_json.find(slow_path) != std::string::npos)
                t.ready_at += slow_delay;
        } else if (const auto *event = std::get_if<events::ToolCancel>(&n)) {
            auto *t = find_tool(event->attempt);
            expect(t && event->stream == t->stream && !t->cancel_received &&
                   (!defer_result || t->job->permit.matches(event->attempt)),
                   "wrong-stream, duplicate or misaddressed tool cancellation");
            t->cancel_received = true;
            t->ready_at = Clock::now();
        } else if (const auto *event = std::get_if<events::ToolLost>(&n)) {
            if (auto *t = find_tool(event->preface.attempt); t && event->stream == t->stream)
                t->lost = true; // Reset/FIN is not a settlement receipt.
        } else if (const auto *event = std::get_if<events::ToolSettled>(&n)) {
            auto *t = find_tool(event->attempt);
            expect(t && !t->acked && event->request == t->job->completion_id &&
                   (!event->stream || *event->stream == t->stream) &&
                   (!binary_output || !t->lost || !event->stream), "wrong or duplicate tool settlement");
            const auto *w = runner->backend->welcome();
            expect(w && t->custom_runner->settled(*w, t->address, event->request) == relmoor::RunnerResult::ready,
                   "settlement acknowledgment did not address the signed completion");
            t->acked = true;
        }
    }

    // Queue the in-flight output without granting a disposition. This cut
    // signs its fully observed result only after the exact ToolCancel arrives.
    bool send_cancel_prefix(PendingTool &t)
    {
        auto &j = *t.job;
        if (!j.next) {
            j.pending.mutable_receipt();
            if (!queued(runner->backend->send_tool(t.stream, j.pending))) return false;
            ++j.next;
            j.pending.Clear();
        }
        while (j.next <= fixture.chunks) {
            if (!queued(runner->backend->send_tool_chunk(t.stream, j.chunks[j.next - 1]))) return false;
            ++j.next;
        }
        return true;
    }

    bool send_tool_reply(PendingTool &t)
    {
        if (t.settled_sent) return true;
        auto &j = *t.job;
        if (!j.reply.size()) {
            expect(defer_result && t.cancel_received && j.next == fixture.chunks + 1,
                   "tool signed before same-stream cancellation and output drain");
            sign_tool(t);
        }
        while (j.next < j.reply.size()) {
            const bool fin = j.next + 1 == j.reply.size();
            if (binary_output && fin) {
                const std::uint8_t excess = 0;
                const relmoor::RunnerChunk extra{fixture.chunks + 1, v2::STDERR, {&excess, 1}};
                expect(runner->backend->send_tool_chunk(t.stream, extra) == Submit::invalid,
                       "cumulative tool output accepted byte 131073");
            }
            if (!queued(send_saved_record(*runner->backend, t.stream, j, j.next, j.pending, fin))) return false;
            ++j.next;
            j.pending.Clear();
        }
        t.settled_sent = true;
        return true;
    }

    void submit_prompt(const std::string &text, bool preserve_tools = false)
    {
        session.turn = {};
        observations = tool_rows = 0;
        completed_terminal = false;
        canceled_terminal = false;
        binary_final = false;
        if (!preserve_tools) open_tools.clear();
        auto req = command();
        session.turn.request = req.request_id();
        auto *p = req.mutable_prompt();
        p->set_session_id(session.id.data(), session.id.size());
        p->set_text(text);
        session.turn.start = Clock::now();
        expect(queued(client->backend->submit(req)), "submit prompt");
    }

    void submit_interrupt()
    {
        auto req = command();
        interrupt_request = id(req.request_id());
        auto *c = req.mutable_interrupt();
        c->set_session_id(session.id.data(), session.id.size());
        c->set_execution_id(session.turn.execution);
        expect(queued(client->backend->submit(req)), "submit interrupt");
    }
};

void run_allocations(const char *ca, unsigned port, const char *seed, const char *evidence, const char *start, bool controls)
{
    Fixture fixture(1, evidence);
    auto connect = [&] { return std::make_unique<Peer>("127.0.0.1", port, ca, seed, false, 1); };
    auto client = connect();
    Peer runner("127.0.0.1", port, ca, seed, true, 0);
    MultiSession ms{fixture, {}, client.get(), &runner};
    client->bind(ms.session);
    runner.context = &ms;
    runner.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_runner(n); };
    const auto observe = [&] {
        client->context = &ms;
        client->callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };
    };
    observe();

    for (unsigned turn = 0; turn != 3; ++turn) {
        if (turn == 1) {
            std::ofstream marker(start);
            expect(bool(marker), "cannot start allocation measurement");
        }
        const auto deadline = Clock::now() + 10s;
        Backend *peers[] = {client->backend.get(), runner.backend.get()};
        ms.previews = 0;
        ms.submit_prompt("m4_parallel 1 allocation-gate-long-payload");
        expect(bench_v2::drive(peers, deadline, [&] {
            return ms.open_tools.size() == 1 && ms.open_tools.front().dispatched;
        }), "allocation gate did not dispatch a tool");
        auto &tool = ms.open_tools.front();
        if (controls) {
            expect(bench_v2::drive(peers, deadline, [&] { return ms.session.turn.execution != 0; }),
                   "missing admission before Interrupt");
            ms.submit_interrupt();
            expect(bench_v2::drive(peers, deadline, [&] { return tool.cancel_received; }),
                   "allocation control workload lost ToolCancel");
        }
        expect(bench_v2::drive(peers, deadline, [&] { return ms.send_tool_reply(tool); }),
               "allocation gate did not send runner records");
        const auto complete = bench_v2::drive(peers, deadline, [&] {
            ms.acks.normal(*client, ms.session);
            const bool terminal = controls ? ms.canceled_terminal : ms.completed_terminal;
            return tool.acked && ms.observations == 1 && terminal && ms.previews &&
                ms.session.ack_confirmed == ms.session.cursor && !ms.session.ack_pending;
        });
        if (!complete) {
            std::fprintf(stderr, "gate progress: settled=%d observations=%u final=%d previews=%u cursor=%llu acknowledged=%llu\n",
                         tool.acked, ms.observations, ms.completed_terminal, ms.previews,
                         static_cast<unsigned long long>(ms.session.cursor),
                         static_cast<unsigned long long>(ms.session.ack_confirmed));
            throw std::runtime_error("allocation gate did not observe settlement, preview and acknowledged durable completion");
        }

        const auto cursor = ms.session.cursor;
        const auto session = ms.session.id;
        client.reset();
        client = connect();
        ms.client = client.get();
        observe();
        ms.session = {};
        expect(client->start_binding(ms.session, session, 0, cursor) &&
               client->until(deadline, [&] { return client->setup_done; }), "allocation gate did not reattach");
        client->finish_binding();
        expect(client->until(deadline, [&] {
            ms.acks.normal(*client, ms.session);
            return ms.session.cursor == cursor && ms.session.ack_confirmed == cursor && !ms.session.ack_pending;
        }), "allocation gate did not replay through the terminal cursor");
        auto status = command();
        status.mutable_server_status();
        ms.status_request = id(status.request_id());
        ms.received_status = false;
        expect(queued(client->backend->submit(status)) &&
               client->until(deadline, [&] { return ms.received_status; }), "allocation gate did not observe ServerStatus");
        if (!controls) continue;
        const auto replies = ms.control_replies;
        auto list = command();
        list.mutable_list_sessions()->set_page_size(1);
        Backend *reconnected_peers[] = {client->backend.get(), runner.backend.get()};
        expect(queued(runner.backend->submit(list)) &&
               bench_v2::drive(reconnected_peers, deadline, [&] { return ms.control_replies > replies; }),
               "allocation gate did not observe ListSessions");
        auto watch = command();
        watch.mutable_watch_sessions();
        ms.received_summary = false;
        ms.watch_request = id(watch.request_id());
        ms.watch_stream = -1;
        expect(queued(client->backend->submit(watch)) &&
               client->until(deadline, [&] { return ms.received_summary; }), "allocation control workload lost WatchSessions");
        expect(client->backend->unwatch(ms.watch_stream), "allocation Watch lane could not be stopped");
        auto unknown = command();
        ms.failure_request = id(unknown.request_id());
        client->expected_failure = ms.failure_request;
        const auto missing = coordinate(0x7a, turn);
        auto *prompt = unknown.mutable_prompt();
        prompt->set_session_id(missing.data(), missing.size());
        prompt->set_text("a valid prompt addressed to a nonexistent session");
        ms.received_failure = false;
        expect(queued(client->backend->submit(unknown)) &&
               client->until(deadline, [&] { return ms.received_failure; }), "allocation control workload lost correlated failure");
        client->expected_failure.reset();
    }
    std::puts(controls ? "PASS: measured ListSessions, WatchSessions, Interrupt and correlated failure"
                       : "PASS: warmed long Prompt, CursorAck, runner settlement, Preview, replay, ServerStatus and reconnect");
}

// The observer releases this peer after checking or installing the requested cut.
void checkpoint(MultiSession &ms, std::string_view action)
{
    std::cout << action << ' ' << ms.session.turn.execution;
    for (const auto &tool : ms.open_tools)
        std::cout << ' ' << tool.address.operation << ' ' << tool.address.attempt << ' ' << tool.address.generation;
    std::cout << std::endl;
    pollfd input{STDIN_FILENO, POLLIN, 0};
    std::string reply;
    expect(poll(&input, 1, 8000) == 1 && std::getline(std::cin, reply) && reply == "continue",
           "observer failed to release checkpoint");
}

void order_fixture_calls(MultiSession &ms)
{
    expect(ms.open_tools.size() == 2, "checkpoint requires two tools");
    if (ms.open_tools.front().args_json.find("file_2.txt") != std::string::npos)
        std::swap(ms.open_tools[0], ms.open_tools[1]);
    for (unsigned i = 0; i < 2; ++i) {
        const auto &tool = ms.open_tools[i];
        expect(tool.address.session == ms.session.id && tool.address.execution == ms.session.turn.execution,
               "dispatch differs from admitted execution");
        expect(tool.args_json.find("file_" + std::to_string(i + 1) + ".txt") != std::string::npos,
               "unexpected dispatch arguments");
    }
}

void run_parallel(const char *ca, unsigned port, const char *seed, const char *evidence, unsigned batch_size, bool observe = false)
{
    Fixture fixture(1, evidence);
    Peer client("127.0.0.1", port, ca, seed, false, 1);
    Peer runner("127.0.0.1", port, ca, seed, true, 0);
    MultiSession ms{fixture, {}, &client, &runner};
    client.bind(ms.session);
    client.context = runner.context = &ms;
    client.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };
    runner.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_runner(n); };

    ms.submit_prompt("m4_parallel " + std::to_string(batch_size));
    Backend *peers[] = {client.backend.get(), runner.backend.get()};
    const auto deadline = Clock::now() + 15s;

    // 1. Wait until ALL batch_size tools are dispatched CONCURRENTLY before settling ANY of them!
    expect(bench_v2::drive(peers, deadline, [&] {
        unsigned dispatched = 0;
        for (const auto &t : ms.open_tools) if (t.dispatched) ++dispatched;
        return dispatched == batch_size && (!observe || ms.session.turn.execution);
    }), "not all parallel tools were dispatched concurrently in one batch");
    expect(!ms.completed_terminal, "turn completed before any tool settled");

    if (observe) {
        order_fixture_calls(ms);
        checkpoint(ms, "dispatch");
    }
    // Keep client-role replies in flight on the runner's dual-role connection.
    for (unsigned i = 0; i < 16; ++i) {
        auto list = command();
        list.mutable_list_sessions()->set_page_size(1);
        expect(runner.backend->submit(list) == Submit::queued, "dual-role ListSessions refused");
    }
    // 2. Settle them in REVERSE order (batch_size-1 down to 0) and verify turn
    //    NEVER completes while any sibling tool remains open!
    for (int i = static_cast<int>(batch_size) - 1; i >= 0; --i) {
        auto &t = ms.open_tools[static_cast<std::size_t>(i)];
        expect(bench_v2::drive(peers, deadline, [&] { return ms.send_tool_reply(t); }),
               "could not send tool reply");
        const unsigned expected_obs = batch_size - static_cast<unsigned>(i);
        expect(bench_v2::drive(peers, deadline, [&] { return ms.observations >= expected_obs && t.acked; }),
               "tool observation or ack did not arrive");
        if (observe && i == 1) checkpoint(ms, "settle");
        if (i > 0) {
            expect(!ms.completed_terminal, "M4.1 VIOLATION: turn resumed/completed while sibling tool still open!");
        }
    }

    // 3. After the last tool settles, the turn must complete cleanly.
    expect(bench_v2::drive(peers, deadline, [&] { return ms.completed_terminal && ms.control_replies == 16; }),
           "parallel multi-tool turn did not complete after last tool settled");
    if (observe) checkpoint(ms, "finish");
    std::printf("PASS: parallel %u-tool batch (all %u dispatched concurrently, reversed settlement, ordinal continuation)\n",
                batch_size, batch_size);
}

void run_terminal(const char *ca, unsigned port, const char *seed, const char *evidence, bool observe)
{
    Fixture fixture(1, evidence);
    Peer client("127.0.0.1", port, ca, seed, false, 1);
    MultiSession ms{fixture, {}, &client, nullptr};
    client.bind(ms.session);
    if (observe) checkpoint(ms, "bound");
    client.context = &ms;
    client.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };
    Backend *peers[] = {client.backend.get()};
    const auto deadline = Clock::now() + 20s;
    // Exceed the eight START slots on one association so lost receipts
    // cannot pass just by leaving the original slots occupied.
    for (unsigned i = 0; i < 12; ++i) {
        ms.submit_prompt("m4_fast_ping " + std::to_string(i));
        expect(bench_v2::drive(peers, deadline, [&] { return ms.completed_terminal; }), "terminal result was lost");
    }
}

void mixed_outcomes(const char *ca, unsigned port, const char *seed, const char *evidence, const char *hold)
{
    Fixture fixture(1, evidence);
    Peer client("127.0.0.1", port, ca, seed, false, 1);
    Peer runner("127.0.0.1", port, ca, seed, true);
    MultiSession ms{fixture, {}, &client, &runner};
    client.bind(ms.session);
    client.context = runner.context = &ms;
    client.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };
    runner.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_runner(n); };
    Backend *peers[] = {client.backend.get(), runner.backend.get()};
    const auto deadline = Clock::now() + 12s;
    ms.submit_prompt("m4_parallel 4");
    expect(bench_v2::drive(peers, deadline, [&] {
        return ms.open_tools.size() == 4 && std::ranges::all_of(ms.open_tools, &PendingTool::dispatched);
    }), "four dispatches required");
    constexpr unsigned rpc_slots = 47, control_slots = 64 - rpc_slots;
    const auto hold_replies = [&] {
        std::ofstream marker(hold);
        expect(bool(marker), "cannot hold split reply delivery");
    };
    const auto fill_rpc = [&](Peer &p, std::span<Backend *const> active) {
        for (unsigned i = 0; i < rpc_slots; ++i) {
            auto req = command();
            req.mutable_list_sessions()->set_page_size(1);
            expect(bench_v2::drive(active, deadline, [&] { return queued(p.backend->submit(req)); }),
                   "could not fill client-opened RPC lanes");
            if ((i + 1) % 8 == 0 || i + 1 == rpc_slots)
                (void)bench_v2::drive(active, std::min(deadline, Clock::now() + 5ms), [] { return false; });
        }
        auto extra = command();
        extra.mutable_list_sessions()->set_page_size(1);
        expect(p.backend->submit(extra) == Submit::pressure, "48th non-Control stream bypassed native credit");
    };
    const auto fill_control = [](Peer &p) {
        // No pump: small I/O-only requests occupy the remaining shared
        // correlations without requiring 64 native RPC lanes.
        for (unsigned i = 0; i < control_slots; ++i) {
            auto status = command();
            status.mutable_server_status();
            expect(p.backend->submit(status) == Submit::queued, "could not fill remaining correlations");
        }
        auto extra = command();
        extra.mutable_server_status();
        expect(p.backend->submit(extra) == Submit::pressure, "aggregate correlation limit was not reached");
    };
    hold_replies();
    fill_rpc(runner, peers);
    fill_control(runner);
    expect(!ms.control_replies && !ms.status_replies, "held or unpumped replies escaped");
    std::array<v2::RunnerToolRecord, 4> completions;
    for (unsigned i = 0; i < 4; ++i) {
        auto &t = ms.open_tools[i];
        auto &j = *t.job;
        for (unsigned part = 0; part + 1 < j.reply.size(); ++part) {
            v2::RunnerToolRecord r;
            expect(send_saved_record(*runner.backend, t.stream, j, part, r, false) == Submit::queued,
                   "receipt or chunk consumed a control reservation");
        }
        auto &r = completions[i];
        expect(j.reply.make_record(j.reply.size() - 1, r), "missing signed result");
        if (i == 0) {
            r.mutable_completion()->clear_signature();
            r.mutable_completion()->clear_chunk_sha256();
            expect(runner.backend->send_tool(t.stream, r, true) == Submit::queued, "unsigned observation consumed a reservation");
        } else {
            if (i == 1) {
                auto malformed = r;
                malformed.mutable_completion()->mutable_signature()->pop_back();
                expect(runner.backend->send_tool(t.stream, malformed, true) == Submit::invalid,
                       "saturation hid a permanently malformed record");
                r.mutable_completion()->mutable_signature()->front() ^= 1;
                runner.expected_failure = id(r.completion().request_id());
            }
            expect(runner.backend->send_tool(t.stream, r, true) == Submit::pressure, "signed outcome bypassed saturation");
        }
    }
    expect(unlink(hold) == 0, "release held control lane");
    for (unsigned i = 1; i < 4; ++i) {
        expect(bench_v2::drive(peers, deadline, [&] {
            return queued(runner.backend->send_tool(ms.open_tools[i].stream, completions[i], true));
        }), "signed record was not retryable");
    }
    expect(bench_v2::drive(peers, deadline, [&] { return ms.failures == 1 && ms.control_replies == rpc_slots &&
        ms.status_replies == control_slots && ms.open_tools[2].acked && ms.open_tools[3].acked; }),
        "missing RPC, Control, failure, or settlement reply");
    expect(!ms.open_tools[0].acked && !ms.open_tools[1].acked, "unexpected settlement acknowledgment");
    hold_replies();
    fill_rpc(runner, peers);
    fill_control(runner);
    expect(ms.control_replies == rpc_slots && ms.status_replies == control_slots, "second wave replied while held");
    // Supersede with old-generation replies in flight. The new association
    // gets its own native lanes and still reconciles both unsettled attempts.
    Peer replacement("127.0.0.1", port, ca, seed, true);
    struct Reconnect {
        std::vector<wire::Attempt> challenges;
        unsigned replies = 0;
        unsigned statuses = 0;
    } restored;
    replacement.context = &restored;
    replacement.callback = [](void *ctx, const Notice &n) {
        auto &state = *static_cast<Reconnect *>(ctx);
        if (const auto *event = std::get_if<events::ToolReady>(&n)) {
            expect(event->preface.mode == wire::ToolMode::reconcile, "invalid reconcile-ready marker");
            state.challenges.push_back(event->preface.attempt);
        }
        expect(!std::holds_alternative<events::ToolRecord>(n), "reconnect repeated dispatch");
        if (const auto *event = std::get_if<events::Receipt>(&n)) {
            state.replies += event->reply.has_session_list();
            state.statuses += event->reply.has_server_status();
        }
    };
    Backend *fresh[] = {replacement.backend.get()};
    fill_rpc(replacement, fresh);
    fill_control(replacement);
    expect(unlink(hold) == 0, "release replacement replies");
    expect(replacement.until(deadline, [&] {
        return restored.replies == rpc_slots && restored.statuses == control_slots && restored.challenges.size() == 2;
    }), "reconnect lost replies or reconciliation challenges");
    for (unsigned i = 0; i < 2; ++i)
        expect(std::ranges::count(restored.challenges, ms.open_tools[i].address) == 1, "wrong reconcile identity");
}

void settlement_loss(const char *ca, unsigned port, const char *seed, const char *evidence,
                     const char *hold, const char *metadata)
{
    Fixture fixture(8, evidence);
    std::ofstream audit(metadata);
    audit << audit_header;
    for (const bool association_loss : {false, true}) {
        Peer client("127.0.0.1", port, ca, seed, false, 1);
        auto runner = std::make_unique<Peer>("127.0.0.1", port, ca, seed, true, 0);
        MultiSession ms{fixture, {}, &client, runner.get()};
        ms.binary_output = true;
        client.bind(ms.session);
        client.context = runner->context = &ms;
        client.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };
        runner->callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_runner(n); };
        Backend *peers[] = {client.backend.get(), runner->backend.get()};
        const auto deadline = Clock::now() + control_timeout;
        ms.submit_prompt("m4_parallel 1");
        expect(bench_v2::drive(peers, deadline, [&] {
            return ms.session.turn.admitted != Time{} && ms.open_tools.size() == 1;
        }), "binary tool did not dispatch");
        auto &tool = ms.open_tools.front();
        {
            std::ofstream marker(hold);
            expect(bool(marker), "cannot hold settlement Control delivery");
        }
        expect(bench_v2::drive(peers, deadline, [&] { return ms.send_tool_reply(tool); }), "binary report not queued");
        // Durable Session replay is a different path from the held Control
        // reply. It proves commit, but must not confirm the runner journal.
        expect(bench_v2::drive(peers, deadline, [&] { return ms.observations == 1; }) &&
               ms.tool_rows == fixture.chunks && !tool.acked && !tool.job->acknowledged,
               "did not reach commit with exact binary output and a withheld receipt");
        if (!association_loss) {
            expect(!tool.lost && runner->backend->park_tool(tool.stream) &&
                   bench_v2::drive(peers, deadline, [&] { return tool.lost; }) &&
                   !tool.acked && !tool.job->acknowledged, "Tool was not reset before receipt release");
            expect(unlink(hold) == 0, "release exact settlement reply");
            expect(bench_v2::drive(peers, deadline, [&] {
                return tool.acked && ms.completed_terminal;
            }) && tool.job->acknowledged, "Tool reset lost the exact Control settlement");
        } else {
            runner.reset();
            ms.runner = nullptr;
            Peer replacement("127.0.0.1", port, ca, seed, true, 0);
            auto list = command();
            list.mutable_list_sessions()->set_page_size(1);
            struct Barrier { Id request; bool reached = false; } barrier{id(list.request_id())};
            replacement.context = &barrier;
            replacement.callback = [](void *p, const Notice &n) {
                auto &b = *static_cast<Barrier *>(p);
                const auto *r = std::get_if<events::Receipt>(&n);
                expect(r && r->request == b.request && r->reply.has_session_list() && !b.reached,
                       "replacement received a stale receipt, dispatch, or reconcile challenge");
                b.reached = true;
            };
            peers[1] = replacement.backend.get();
            expect(unlink(hold) == 0 && replacement.backend->submit(list) == Submit::queued &&
                   bench_v2::drive(peers, deadline, [&] { return barrier.reached && ms.completed_terminal; }),
                   "replacement did not drain behind the retired association");
            expect(!tool.acked && !tool.job->acknowledged, "association loss confirmed an undelivered receipt");
        }
        expect(ms.binary_final && ms.observations == 1 && ms.open_tools.size() == 1 &&
               !tool.job->serialized_completion.empty(), "binary result was lost or redispatched");
        audit_row(audit, {0, tool.address, tool.job->signed_digest}, fixture.chunks);
    }
    audit.close();
    expect(bool(audit), "cannot write signed settlement loss audit");
}

void recover_batch(const char *ca, unsigned port, const char *seed, unsigned count)
{
    Peer peer("127.0.0.1", port, ca, seed, true);
    std::vector<wire::Attempt> recovered;
    peer.context = &recovered;
    peer.callback = [](void *ctx, const Notice &n) {
        auto &seen = *static_cast<std::vector<wire::Attempt> *>(ctx);
        if (const auto *ready = std::get_if<events::ToolReady>(&n)) {
            expect(ready->preface.mode == wire::ToolMode::reconcile, "worker loss produced an invalid challenge");
            expect(std::ranges::find(seen, ready->preface.attempt) == seen.end(), "duplicate recovery challenge");
            seen.push_back(ready->preface.attempt);
        }
        expect(!std::holds_alternative<events::ToolRecord>(n), "reconciliation delivered arguments");
    };
    expect(peer.until(Clock::now() + control_timeout, [&] { return recovered.size() == count; }),
           "missing recovery challenge");
    for (const auto &ref : recovered)
        std::cout << ref.operation << ',' << ref.attempt << ',' << ref.generation << '\n';
}

void run_long_tool(const char *ca, unsigned port, const char *seed, const char *evidence, unsigned sleep_ms)
{
    Fixture fixture(1, evidence);
    Peer clientA("127.0.0.1", port, ca, seed, false, 1);
    Peer runnerA("127.0.0.1", port, ca, seed, true, 0);
    Peer clientB("127.0.0.1", port, ca, seed, false, 2);

    MultiSession msA{fixture, {}, &clientA, &runnerA};
    msA.slow_delay = std::chrono::milliseconds(sleep_ms);
    msA.slow_path = "slow_tool.txt";
    clientA.bind(msA.session);
    clientA.context = runnerA.context = &msA;
    clientA.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };
    runnerA.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_runner(n); };

    MultiSession msB{fixture, {}, &clientB, nullptr};
    clientB.bind(msB.session);
    clientB.context = &msB;
    clientB.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };

    Backend *peers[] = {clientA.backend.get(), runnerA.backend.get(), clientB.backend.get()};
    const auto deadline = Clock::now() + std::chrono::milliseconds(sleep_ms) + 15s;

    msA.submit_prompt("m4_long_tool");
    expect(bench_v2::drive(peers, deadline, [&] {
        unsigned d = 0;
        for (const auto &t : msA.open_tools) if (t.dispatched) ++d;
        return d == 2;
    }), "long-tool batch did not dispatch both slow and fast tools concurrently");

    PendingTool *slow_t = nullptr, *fast_t = nullptr;
    for (auto &t : msA.open_tools) {
        if (t.args_json.find("slow_tool.txt") != std::string::npos) slow_t = &t;
        else fast_t = &t;
    }
    expect(slow_t && fast_t, "could not identify slow and fast tools");
    expect(bench_v2::drive(peers, deadline, [&] { return msA.send_tool_reply(*fast_t); }), "send fast tool reply");
    expect(bench_v2::drive(peers, deadline, [&] { return msA.observations == 1 && fast_t->acked; }),
           "fast tool observation did not arrive immediately while slow tool running");
    expect(!msA.completed_terminal, "turn resumed while slow tool still running");

    // While slow_t sleeps (past >2x quic_idle_timeout_ms!), run 5 rapid turns on Session B.
    unsigned fast_turns = 0;
    const auto fast_start = Clock::now();
    for (unsigned i = 0; i < 5; ++i) {
        msB.submit_prompt("m4_fast_ping " + std::to_string(i));
        expect(bench_v2::drive(peers, Clock::now() + 5s, [&] { return msB.completed_terminal; }),
               "concurrent fast session blocked while slow tool running");
        ++fast_turns;
    }
    const auto fast_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - fast_start).count();
    expect(fast_ms < static_cast<long long>(sleep_ms),
           "fast session did not complete before slow tool finished");

    // Keep pumping QUIC until slow_t->ready_at (proving QUIC keepalive keeps idle runner alive!).
    while (Clock::now() < slow_t->ready_at) {
        (void)bench_v2::drive(peers, std::min(slow_t->ready_at, Clock::now() + 100ms), [] { return false; });
    }
    expect(!msA.completed_terminal, "turn completed prematurely during slow tool sleep");

    // Now settle slow_t on the SAME kept-alive QUIC connection!
    expect(bench_v2::drive(peers, deadline, [&] { return msA.send_tool_reply(*slow_t); }),
           "slow tool could not submit completion after >2x idle timeout");
    expect(bench_v2::drive(peers, deadline, [&] { return msA.completed_terminal && slow_t->acked; }),
           "long-tool turn did not complete after slow tool settled");
    std::printf("PASS: long-running tool (%u ms silent sleep >2x idle timeout kept alive, fast sibling settled immediately, %u concurrent turns in %lld ms)\n",
                sleep_ms, fast_turns, static_cast<long long>(fast_ms));
}

void run_cancel_long(const char *ca, unsigned port, const char *seed, const char *evidence, bool observe = false)
{
    Fixture fixture(1, evidence);
    Peer client("127.0.0.1", port, ca, seed, false, 1);
    Peer runner("127.0.0.1", port, ca, seed, true, 0);
    MultiSession ms{fixture, {}, &client, &runner};
    client.bind(ms.session);
    client.context = runner.context = &ms;
    client.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };
    runner.callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_runner(n); };

    Backend *peers[] = {client.backend.get(), runner.backend.get()};
    const auto deadline = Clock::now() + 15s;
    ms.defer_result = true;

    ms.submit_prompt("m4_parallel 2");
    expect(bench_v2::drive(peers, deadline, [&] {
        unsigned d = 0;
        for (const auto &t : ms.open_tools) if (t.dispatched) ++d;
        return d == 2 && ms.session.turn.execution;
    }), "cancel-long did not dispatch 2 tools");

    if (observe) {
        order_fixture_calls(ms);
        checkpoint(ms, "dispatch");
    }
    expect(bench_v2::drive(peers, deadline, [&] {
        return ms.send_cancel_prefix(ms.open_tools[0]) && ms.tool_rows == 1;
    }), "first tool could not stream output before cancellation");
    ms.submit_interrupt();
    auto ping = command();
    ping.mutable_ping();
    ms.probe_request = id(ping.request_id());
    expect(runner.backend->submit(ping) == Submit::queued &&
           bench_v2::drive(peers, deadline, [&] {
               return ms.send_cancel_prefix(ms.open_tools[1]) && ms.tool_rows == 2 && ms.pong &&
                      ms.open_tools[0].cancel_received && ms.open_tools[1].cancel_received;
           }), "full-duplex ToolCancel, sibling output, or Ping was blocked");
    expect(!ms.canceled_terminal && !ms.observations &&
           std::ranges::none_of(ms.open_tools, &PendingTool::acked),
           "ToolCancel or output was treated as settlement evidence");

    if (observe) checkpoint(ms, "interrupt");
    // Settle tool 1 -> turn must STILL not be CANCELED while tool 0 is open!
    expect(bench_v2::drive(peers, deadline, [&] { return ms.send_tool_reply(ms.open_tools[1]); }), "settle tool 1");
    expect(bench_v2::drive(peers, deadline, [&] { return ms.observations == 1 && ms.open_tools[1].acked; }),
           "tool 1 observation missing");
    expect(!ms.canceled_terminal, "M4.1 VIOLATION: turn finished canceling while tool 0 still open!");

    if (observe) checkpoint(ms, "settle");
    // Settle tool 0 -> now turn must finish CANCELED!
    expect(bench_v2::drive(peers, deadline, [&] { return ms.send_tool_reply(ms.open_tools[0]); }), "settle tool 0");
    expect(bench_v2::drive(peers, deadline, [&] { return ms.canceled_terminal && ms.open_tools[0].acked && ms.observations == 2; }),
           "turn did not reach CANCELED after all open tools joined");
    if (observe) checkpoint(ms, "finish");
    std::printf("PASS: mid-batch operator cancel (ToolCancel delivered to all open tools, CANCELED only after all joined)\n");
}

void run_multi_worker(const char *ca, unsigned port, const char *seed, const char *evidence,
                      unsigned pair_count, unsigned turns_per_pair, unsigned batch_size,
                      unsigned warm_seconds = 0, unsigned epoch_seconds = 0, const char *metadata = nullptr)
{
    Fixture fixture(1, evidence);
    struct Pair {
        std::unique_ptr<Peer> client, runner;
        std::unique_ptr<MultiSession> ms;
        unsigned completed = 0;
    };
    std::vector<Pair> pairs(pair_count);
    std::vector<Backend *> backends;
    for (unsigned i = 0; i < pair_count; ++i) {
        pairs[i].client = std::make_unique<Peer>("127.0.0.1", port, ca, seed, false, i * 2 + 1);
        pairs[i].runner = std::make_unique<Peer>("127.0.0.1", port, ca, seed, true, i * 2);
        pairs[i].ms = std::make_unique<MultiSession>(MultiSession{fixture, {}, pairs[i].client.get(), pairs[i].runner.get(), i * 2});
        pairs[i].client->bind(pairs[i].ms->session);
        pairs[i].client->context = pairs[i].runner->context = pairs[i].ms.get();
        pairs[i].client->callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_client(n); };
        pairs[i].runner->callback = [](void *p, const Notice &n) { static_cast<MultiSession *>(p)->on_runner(n); };
        backends.push_back(pairs[i].client->backend.get());
        backends.push_back(pairs[i].runner->backend.get());
    }

    if (metadata) {
        constexpr unsigned epochs = 5;
        std::array<std::uint64_t, epochs> completed{};
        std::array<std::vector<std::uint64_t>, epochs> samples;
        std::uint64_t sequence = 0, warm = 0, drain = 0;
        std::vector<Record> records;
        const auto phase = [&](Time start, Time stop, bool measuring) {
            const auto epoch = [&](Time at) {
                return static_cast<unsigned>((at - start) / std::chrono::seconds(epoch_seconds));
            };
            const auto deadline = stop + turn_timeout;
            for (;;) {
                const auto now = Clock::now();
                bool active = false;
                for (unsigned i = 0; i < pairs.size(); ++i) {
                    auto &ms = *pairs[i].ms;
                    auto &turn = ms.session.turn;
                    unsigned dispatched = 0, confirmations = 0;
                    for (const auto &recipient : pairs)
                        for (const auto &tool : recipient.ms->open_tools)
                            if (tool.address.session == ms.session.id) {
                                dispatched += tool.dispatched;
                                confirmations += tool.acked;
                            }
                    if (dispatched == batch_size) {
                        for (auto &recipient : pairs)
                            for (auto &tool : recipient.ms->open_tools)
                                if (tool.address.session == ms.session.id && !tool.settled_sent)
                                    (void)recipient.ms->send_tool_reply(tool);
                        if (ms.completed_terminal && turn.admitted != Time{} && confirmations == batch_size) {
                            const auto finished = Clock::now();
                            expect(ms.observations == batch_size, "missing durable tool observation");
                            for (auto &recipient : pairs)
                                std::erase_if(recipient.ms->open_tools, [&](const PendingTool &tool) {
                                    if (tool.address.session != ms.session.id) return false;
                                    records.push_back({i, tool.address, tool.job->signed_digest});
                                    return true;
                                });
                            if (!measuring) ++warm;
                            else if (finished >= stop) ++drain;
                            else {
                                const auto bucket = epoch(finished);
                                ++completed[bucket];
                                if (epoch(turn.start) == bucket) samples[bucket].push_back(ns(turn.start, finished));
                            }
                            turn = {};
                            ms.completed_terminal = false;
                        }
                    }
                    (void)ms.acks.normal(*ms.client, ms.session);
                    if (turn.start == Time{} && now < stop && ms.session.ack_sent == ms.session.cursor)
                        ms.submit_prompt("benchmark tool " + std::to_string(++sequence), true);
                    active |= turn.start != Time{} || ms.session.ack_confirmed != ms.session.cursor;
                }
                if (!active && now >= stop) break;
                expect(now < deadline, "independent pair phase timed out");
                (void)bench_v2::drive(backends, std::min(deadline, now + 1ms), [] { return false; });
            }
        };
        auto start = Clock::now();
        phase(start, start + std::chrono::seconds(warm_seconds), false);
        std::fprintf(stderr, "WARM DRAINED\n");
        std::fflush(stderr);
        expect(std::getchar() == '\n', "measurement barrier was not released");
        start = Clock::now();
        phase(start, start + std::chrono::seconds(epochs * epoch_seconds), true);
        std::ofstream out(metadata);
        out << audit_header;
        for (const auto &record : records) audit_row(out, record, 1);
        out.close();
        expect(bool(out), "cannot write independent pair audit");
        std::printf("kind,epoch,session,value\nwarm_completions,-,-,%llu\ndrain_completions,-,-,%llu\n",
                    static_cast<unsigned long long>(warm), static_cast<unsigned long long>(drain));
        for (unsigned i = 0; i < epochs; ++i) {
            const auto first = start + std::chrono::seconds(i * epoch_seconds);
            const auto row = [i](const char *kind, std::uint64_t n) {
                std::printf("%s,%u,-,%llu\n", kind, i, static_cast<unsigned long long>(n));
            };
            row("epoch_start_ns", ns(first));
            row("epoch_end_ns", ns(first + std::chrono::seconds(epoch_seconds)));
            row("completions", completed[i]);
            for (const auto value : samples[i]) row("turn_ns", value);
        }
        return;
    }

    const auto started = Clock::now();
    const auto deadline = started + 60s;
    const auto finished = [&](const MultiSession &ms) {
        if (!ms.completed_terminal || ms.session.turn.admitted == Time{}) return false;
        unsigned confirmations = 0;
        for (const auto &recipient : pairs)
            confirmations += std::ranges::count_if(recipient.ms->open_tools, [&](const PendingTool &tool) {
                return tool.address.session == ms.session.id && tool.acked;
            });
        return confirmations == batch_size;
    };
    for (auto &pr : pairs)
        pr.ms->submit_prompt("m4_parallel " + std::to_string(batch_size), true);

    unsigned total_done = 0;
    const unsigned goal = pair_count * turns_per_pair;
    while (total_done < goal) {
        expect(Clock::now() < deadline, "multi-worker run timed out");
        for (auto &pr : pairs) {
            for (auto &t : pr.ms->open_tools)
                if (t.dispatched && !t.settled_sent) (void)pr.ms->send_tool_reply(t);
            if (finished(*pr.ms)) {
                expect(pr.ms->observations == batch_size, "missing durable tool observation");
                // Final replay and Control settlement can arrive in either order.
                // Each runner may also be holding another session's journal.
                for (auto &recipient : pairs)
                    std::erase_if(recipient.ms->open_tools, [&](const PendingTool &tool) {
                        return tool.address.session == pr.ms->session.id;
                    });
                ++pr.completed;
                ++total_done;
                if (pr.completed < turns_per_pair)
                    pr.ms->submit_prompt("m4_parallel " + std::to_string(batch_size), true);
                else
                    pr.ms->completed_terminal = false;
            }
        }
        if (total_done >= goal) break;
        (void)bench_v2::drive(backends, std::min(deadline, Clock::now() + 2ms), [&] {
            for (const auto &pr : pairs) {
                if (finished(*pr.ms)) return true;
                for (const auto &t : pr.ms->open_tools)
                    if (t.dispatched && !t.settled_sent) return true;
            }
            return false;
        });
    }
    const double secs = std::chrono::duration<double>(Clock::now() - started).count();
    std::printf("PASS: multi-worker (%u pairs x %u turns x %u tools = %u turns / %u tools in %.3fs = %.1f turns/s, %.1f tools/s)\n",
                pair_count, turns_per_pair, batch_size, goal, goal * batch_size, secs, goal / secs, (goal * batch_size) / secs);
}
} // namespace

int main(int argc, char **argv)
{
    try {
        expect(argc >= 6, "usage: harness-m4-test MODE CA PORT SEED EVIDENCE [ARGS...]");
        const std::string_view mode = argv[1];
        const unsigned port = number(argv[3], 1, 65535);
        if (mode == "allocations" || mode == "allocations-control") {
            expect(argc == 7, "usage: allocations[-control] CA PORT SEED EVIDENCE START");
            run_allocations(argv[2], port, argv[4], argv[5], argv[6], mode == "allocations-control");
        } else if (mode == "observe-parallel") {
            run_parallel(argv[2], port, argv[4], argv[5], 2, true);
        } else if (mode == "observe-cancel") {
            run_cancel_long(argv[2], port, argv[4], argv[5], true);
        } else if (mode == "parallel") {
            expect(argc == 7, "usage: parallel CA PORT SEED EVIDENCE BATCH_SIZE");
            run_parallel(argv[2], port, argv[4], argv[5], number(argv[6], 1, 16));
        } else if (mode == "terminal" || mode == "observe-terminal") {
            expect(argc == 6, "usage: [observe-]terminal CA PORT SEED EVIDENCE");
            run_terminal(argv[2], port, argv[4], argv[5], mode == "observe-terminal");
        } else if (mode == "outcomes") {
            expect(argc == 7, "usage: outcomes CA PORT SEED EVIDENCE HOLD");
            mixed_outcomes(argv[2], port, argv[4], argv[5], argv[6]);
        } else if (mode == "settlement-loss") {
            expect(argc == 8, "usage: settlement-loss CA PORT SEED EVIDENCE HOLD AUDIT_CSV");
            settlement_loss(argv[2], port, argv[4], argv[5], argv[6], argv[7]);
        } else if (mode == "recover-batch") {
            expect(argc == 7, "usage: recover-batch CA PORT SEED EVIDENCE COUNT");
            recover_batch(argv[2], port, argv[4], number(argv[6], 1, 16));
        } else if (mode == "long-tool") {
            expect(argc == 7, "usage: long-tool CA PORT SEED EVIDENCE SLEEP_MS");
            run_long_tool(argv[2], port, argv[4], argv[5], number(argv[6], 500, 60000));
        } else if (mode == "cancel-long") {
            expect(argc == 6, "usage: cancel-long CA PORT SEED EVIDENCE");
            run_cancel_long(argv[2], port, argv[4], argv[5]);
        } else if (mode == "multi-worker-timing") {
            expect(argc == 10, "usage: multi-worker-timing CA PORT SEED EVIDENCE BATCH WARM SECONDS METADATA");
            run_multi_worker(argv[2], port, argv[4], argv[5], 4, 0, number(argv[6], 1, 2),
                             number(argv[7], 1, 3600), number(argv[8], 5, 3600), argv[9]);
        } else if (mode == "multi-worker") {
            expect(argc == 9, "usage: multi-worker CA PORT SEED EVIDENCE PAIRS TURNS BATCH_SIZE");
            run_multi_worker(argv[2], port, argv[4], argv[5],
                             number(argv[6], 1, 16), number(argv[7], 1, 500), number(argv[8], 1, 16));
        } else {
            throw std::runtime_error("unknown mode");
        }
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "harness-m4-test: %s\n", e.what());
        return 1;
    }
}
