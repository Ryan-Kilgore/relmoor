#pragma once

#include "bench_v2.hpp"
#include "bench_payload.hpp"
#include "relmoor/runner.hpp"

#include <openssl/evp.h>
#include <openssl/pem.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace bench_turn_v2 {
using bench_v2::Backend;
using bench_v2::Clock;
using bench_v2::Id;
namespace events = relmoor::events;
using bench_v2::Notice;
using bench_v2::check_connection;
using bench_v2::StreamId;
using bench_v2::Submit;
using bench_v2::bytes;
using bench_v2::coordinate;
using bench_v2::request_id;
using bench_v2::uuid;
namespace v2 = bench_v2::v2;
namespace wire = bench_v2::wire;
using namespace std::chrono_literals;
using Time = Clock::time_point;
constexpr auto control_timeout = 10s, turn_timeout = 60s;
constexpr std::uint64_t second = 1'000'000'000;
constexpr unsigned chunk_size = 16 * 1024, max_chunks = 8;
constexpr unsigned no_epoch = std::numeric_limits<unsigned>::max();
constexpr std::string_view stream_prompt = "benchmark stream", tool_answer = "bench-tool-ok";
constexpr char fixture_path[] = "bench-tool.txt";

inline void expect(bool ok, const char *message)
{
    if (!ok) throw std::runtime_error(message);
}

inline unsigned number(const char *s, unsigned min, unsigned max)
{
    const auto end = s + std::strlen(s);
    unsigned n = 0;
    const auto [p, ec] = std::from_chars(s, end, n);
    expect(ec == std::errc{} && p == end && n >= min && n <= max, "invalid numeric argument");
    return n;
}

// On Linux steady_clock and the profiler's CLOCK_MONOTONIC share an origin.
inline std::uint64_t ns(Time at)
{
    return std::chrono::duration_cast<std::chrono::nanoseconds>(at.time_since_epoch()).count();
}

inline std::uint64_t ns(Time begin, Time end) { return ns(end) - ns(begin); }

inline Id filled(std::uint8_t value) { Id id; id.fill(value); return id; }

inline std::string_view raw(const Id &id)
{
    return {reinterpret_cast<const char *>(id.data()), id.size()};
}

inline Id id(std::string_view s)
{
    Id out{};
    expect(s.size() == out.size(), "invalid UUID width");
    std::memcpy(out.data(), s.data(), out.size());
    expect(out != Id{}, "zero UUID");
    return out;
}

inline std::string hex(std::string_view raw)
{
    constexpr char digits[] = "0123456789abcdef";
    std::string out(raw.size() * 2, '\0');
    for (std::size_t i = 0; i < raw.size(); ++i) {
        const auto ch = static_cast<unsigned char>(raw[i]);
        out[2 * i] = digits[ch >> 4];
        out[2 * i + 1] = digits[ch & 15];
    }
    return out;
}

inline std::string hex(const wire::Digest &digest)
{
    return hex(std::string_view(reinterpret_cast<const char *>(digest.data()), digest.size()));
}

inline v2::ControlRequest command()
{
    v2::ControlRequest r;
    r.set_request_id(request_id());
    return r;
}

inline bool queued(Submit rc)
{
    if (rc == Submit::queued) return true;
    expect(rc == Submit::pressure, "SDK refused a benchmark submission");
    return false;
}

inline bool read_primitive(const v2::Primitive &p)
{
    return p.action() == "read_file" && p.version() == 1 && p.routing_class() == v2::EXTERNAL_RUNNER;
}

inline wire::Attempt attempt(const v2::AttemptRef &a)
{
    return {id(a.session_id()), a.execution_id(), a.operation_id(), a.attempt_id(), a.generation(), id(a.nonce())};
}

struct Fixture {
    struct File {
        int fd = memfd_create(fixture_path, MFD_CLOEXEC | MFD_ALLOW_SEALING);
        ~File() { if (fd >= 0) close(fd); }
        File() = default;
        File(const File &) = delete;
        File &operator=(const File &) = delete;
    } file;
    unsigned chunks;
    bench_v2::Key evidence{nullptr, EVP_PKEY_free};
    std::string arguments;

    Fixture(unsigned count, const char *pem) : chunks(count),
        arguments("{\"path\":\"bench-tool.txt\",\"offset\":0,\"limit\":" + std::to_string(size()) + "}")
    {
        const auto close_file = [](FILE *fp) { std::fclose(fp); };
        std::unique_ptr<FILE, decltype(close_file)> source(std::fopen(pem, "rb"), close_file);
        expect(bool(source), "cannot read evidence key");
        evidence.reset(PEM_read_PrivateKey(source.get(), nullptr, [](char *, int, int, void *) { return 0; }, nullptr));
        expect(evidence && EVP_PKEY_is_a(evidence.get(), "ED25519"), "invalid Ed25519 evidence key");
        expect(file.fd >= 0, "cannot create sealed read fixture");
        const auto &payload = bench_tool_payload();
        for (std::size_t at = 0; at < size();) {
            const auto n = write(file.fd, payload.data() + at, size() - at);
            if (n < 0 && errno == EINTR) continue;
            expect(n > 0, "cannot populate sealed read fixture");
            at += static_cast<std::size_t>(n);
        }
        expect(fcntl(file.fd, F_ADD_SEALS, F_SEAL_WRITE | F_SEAL_GROW | F_SEAL_SHRINK | F_SEAL_SEAL) == 0,
               "cannot seal read fixture");
    }

    unsigned size() const { return chunks * chunk_size; }
    static std::string_view block(unsigned zero_based)
    {
        return {bench_tool_payload().data() + zero_based * chunk_size, chunk_size};
    }

    void read(std::span<std::uint8_t> dst) const
    {
        for (std::size_t at = 0; at < dst.size();) {
            const auto n = pread(file.fd, dst.data() + at, dst.size() - at, at);
            if (n < 0 && errno == EINTR) continue;
            expect(n > 0, "fixture read did not drain");
            at += static_cast<std::size_t>(n);
        }
    }

    relmoor::RunnerApproval approval()
    {
        // This is a fixed qualification fixture, not a general JSON or workspace runner.
        return {this, [](void *ctx, const relmoor::RunnerInvocation &invocation) noexcept {
            const auto &f = *static_cast<Fixture *>(ctx);
            return invocation.intent.primitive.action == "read_file" && invocation.intent.primitive.version == 1 &&
                   !invocation.intent.snapshot_sha256 && invocation.arguments_json == f.arguments;
        }};
    }
};

// One bounded synthetic journal slot retains the exact signed result for replay.
struct Job {
    wire::Attempt address{};
    StreamId stream = -1;
    v2::ToolDispatch dispatch;
    std::optional<relmoor::RunnerIntent> intent;
    std::optional<relmoor::SavedRunnerResult> pinned;
    std::span<const relmoor::RunnerChunk> saved_chunks;
    Id completion_id{};
    wire::Digest signed_digest{};
    std::string serialized_completion;
    std::array<std::uint8_t, max_chunks * chunk_size> payload;
    std::array<relmoor::RunnerChunk, max_chunks> chunks;
    relmoor::Runner runner;
    relmoor::RunnerPermit permit;
    relmoor::RunnerReply reply;
    v2::RunnerToolRecord pending;
    unsigned next = 0;
    bool recorded = false, acknowledged = false, confirmation = false;

    explicit Job(Fixture &f) : runner({filled(1), filled(2), coordinate(0x42, 0), coordinate(0x52, 0),
                                      coordinate(0x4f, 0), 1, 1, 1}, *f.evidence, journal()) {}

    relmoor::RunnerJournal journal()
    {
        return {this,
            [](void *ctx, const relmoor::RunnerInvocation &inv) noexcept {
                auto &j = *static_cast<Job *>(ctx);
                if (j.intent) {
                    const auto &a = *j.intent;
                    const auto &b = inv.intent;
                    return a.address == b.address && a.identity == b.identity && a.primitive.action == b.primitive.action &&
                           a.primitive.version == b.primitive.version && a.arguments_sha256 == b.arguments_sha256 &&
                           a.snapshot_sha256 == b.snapshot_sha256 ? relmoor::RunnerInsert::exact : relmoor::RunnerInsert::conflict;
                }
                j.intent = inv.intent;
                j.intent->primitive.action = "read_file"; // no borrowed callback storage
                return relmoor::RunnerInsert::inserted;
            },
            [](void *ctx, const relmoor::RunnerIntent &intent, std::span<const relmoor::RunnerChunk> chunks,
               const v2::ToolCompletion &completion) noexcept {
                auto &j = *static_cast<Job *>(ctx);
                const auto &request = completion.request_id();
                const auto &digest = completion.chunk_sha256();
                if (!j.intent || j.intent->address != intent.address || j.intent->identity != intent.identity ||
                    !j.serialized_completion.empty() || chunks.data() != j.chunks.data() ||
                    request.size() != j.completion_id.size() || digest.size() != j.signed_digest.size()) return false;
                try {
                    if (!completion.SerializeToString(&j.serialized_completion)) return false;
                    j.saved_chunks = chunks;
                    std::memcpy(j.completion_id.data(), request.data(), request.size());
                    std::memcpy(j.signed_digest.data(), digest.data(), digest.size());
                    return true;
                } catch (...) { return false; }
            },
            [](void *ctx, const wire::Attempt &address) noexcept -> const relmoor::SavedRunnerResult * {
                auto &j = *static_cast<Job *>(ctx);
                if (!j.intent || j.intent->address != address || j.serialized_completion.empty() || j.pinned) return nullptr;
                try {
                    v2::ToolCompletion parsed;
                    if (!parsed.ParseFromString(j.serialized_completion) || parsed.request_id() != raw(j.completion_id) ||
                        parsed.chunk_sha256() != std::string_view(reinterpret_cast<const char *>(j.signed_digest.data()),
                                                                  j.signed_digest.size())) return nullptr;
                    return &j.pinned.emplace(relmoor::SavedRunnerResult{*j.intent, j.saved_chunks, std::move(parsed)});
                } catch (...) { return nullptr; }
            },
            [](void *ctx, const relmoor::SavedRunnerResult *result) noexcept {
                auto &j = *static_cast<Job *>(ctx);
                if (j.pinned && &*j.pinned == result) j.pinned.reset();
            },
            [](void *ctx, const relmoor::RunnerIdentity &identity, const wire::Attempt &address, const Id &request) noexcept {
                auto &j = *static_cast<Job *>(ctx);
                if (!j.intent || j.intent->address != address || j.intent->identity != identity ||
                    j.serialized_completion.empty() || request != j.completion_id) return false;
                j.acknowledged = true;
                return true;
            }};
    }

    void reset()
    {
        expect(confirmation && acknowledged, "cannot retire tool before native settlement");
        reply.reset();
        pending.Clear();
        expect(!pinned, "tool journal pin is still active");
        saved_chunks = {};
        serialized_completion.clear();
        intent.reset();
        dispatch.Clear();
        address = {};
        stream = -1;
        next = 0;
        recorded = acknowledged = confirmation = false;
    }
};

struct Turn {
    std::string request, prompt;
    Time start{}, admitted{}, terminal{}, dispatch{}, read_drained{}, read_hashed{}, first_chunk{}, last_chunk{},
         last_replayed{}, submitted{}, settled{}, final{}, first_preview{}, last_preview{};
    std::uint64_t execution = 0, ordinal = 0;
    std::uint64_t offered = 0, attempt = 0, generation = 0;
    unsigned observed = 0;
    bool user_text = false, joined = false;
};

struct Session {
    Id id{}, attachment{};
    std::string fence_label;
    std::uint64_t cursor = 0, ack_sent = 0, ack_confirmed = 0;
    unsigned ack_pending = 0;
    std::uint64_t last_execution = 0, last_operation = 0, launched = 0, completed = 0;
    std::unique_ptr<Job> job;
    Turn turn;
};

struct Peer {
    std::unique_ptr<Backend> backend;
    bench_v2::Callback callback = nullptr;
    void *context = nullptr;
    std::uint64_t signal = 0;
    const unsigned roles, binding_index;
    std::optional<Id> expected_failure;
    std::string setup_request;
    Session *setup_session = nullptr;
    std::uint64_t setup_after = 0, setup_latest = 0;
    bool setup_received = false, setup_done = false;

    Peer(const char *host, unsigned port, const char *ca, const char *pairing, bool runner, unsigned index = 0,
         Id instance = {}, std::chrono::seconds request_timeout = turn_timeout)
        : roles(runner ? 3u : 1u), binding_index(index)
    {
        std::vector<v2::Primitive> primitives;
        if (runner) {
            auto &p = primitives.emplace_back();
            p.set_action("read_file");
            p.set_version(1);
            p.set_routing_class(v2::EXTERNAL_RUNNER);
        }
        auto cfg = bench_v2::config(host, port, ca, binding_index, roles, std::move(primitives), false);
        cfg.instance_id = instance;
        cfg.reconnect = false;
        cfg.request_timeout = request_timeout;
        auto pairing_key = bench_v2::key(pairing, binding_index);
        expect(bool(pairing_key), "cannot load pairing seed");
        backend = std::make_unique<Backend>(std::move(cfg), *pairing_key,
            [](void *ctx, const Notice &n) { static_cast<Peer *>(ctx)->notice(n); }, this);
        expect(until(Clock::now() + control_timeout, [&] { return backend->welcome() != nullptr; }),
               "pairing timed out");
    }

    template<class Pred> bool until(Time deadline, Pred ready)
    {
        Backend *p = backend.get();
        return bench_v2::drive(std::span<Backend *const>{&p, 1}, deadline, ready);
    }

    void wait(Time deadline, bool pressure)
    {
        const auto before = signal;
        if (pressure) deadline = std::min(deadline, Clock::now() + 1ms);
        until(deadline, [&] { return signal != before; });
    }

    bool start_binding(Session &s, Id target, std::uint64_t after, std::uint64_t latest)
    {
        expect(!setup_session && s.attachment == Id{} && s.ack_pending == 0, "overlapping session setup");
        auto r = command();
        if (target == Id{}) {
            auto &o = *r.mutable_open_session();
            o.set_attach(true);
            s.fence_label = hex(r.request_id());
            (*o.mutable_labels())["bench_fence"] = s.fence_label;
        } else {
            auto &a = *r.mutable_attach_session();
            a.set_session_id(target.data(), target.size());
            a.set_after_sequence(after);
        }
        if (!queued(backend->submit(r))) return false;
        setup_request = std::move(*r.mutable_request_id());
        setup_session = &s;
        setup_after = after;
        setup_latest = latest;
        setup_received = setup_done = false;
        s.id = target;
        s.cursor = s.ack_sent = s.ack_confirmed = after;
        return true;
    }

    void finish_binding()
    {
        expect(setup_session && setup_done && setup_received, "session stream did not bind");
        setup_session = nullptr;
        setup_request.clear();
    }

    void bind(Session &s, Id target = {}, std::uint64_t after = 0)
    {
        const auto deadline = Clock::now() + control_timeout;
        while (!start_binding(s, target, after, after)) {
            expect(Clock::now() < deadline, "cannot submit session setup");
            wait(deadline, true);
        }
        expect(until(deadline, [&] { return setup_done; }), "session setup timeout");
        finish_binding();
    }

    void barrier(Session &s, const v2::ControlRequest &r)
    {
        expect(!setup_session && s.ack_pending == 0 && s.ack_confirmed == s.cursor && s.attachment != Id{},
               "session barrier before cursor drain");
        const auto deadline = Clock::now() + control_timeout;
        while (!queued(backend->submit(r))) {
            expect(Clock::now() < deadline, "cannot submit session barrier");
            wait(deadline, true);
        }
        setup_request = r.request_id();
        setup_session = &s;
        setup_received = setup_done = false;
        expect(until(deadline, [&] { return setup_done; }), "session barrier timed out");
        finish_binding();
    }

    void detach(Session &s)
    {
        auto r = command();
        auto &d = *r.mutable_detach_session();
        d.set_session_id(s.id.data(), s.id.size());
        d.set_attachment_id(s.attachment.data(), s.attachment.size());
        barrier(s, r);
    }

    void fence(Session &s)
    {
        // Read the database's latest without consuming a new attachment slot.
        expect(!s.fence_label.empty(), "missing session fence label");
        auto r = command();
        auto &l = *r.mutable_list_sessions();
        l.set_page_size(2);
        (*l.mutable_label_filter())["bench_fence"] = s.fence_label;
        barrier(s, r);
    }

    void notice(const Notice &n)
    {
        ++signal;
        if (std::holds_alternative<events::Ready>(n)) {
            const auto *w = backend->welcome();
            expect(w && w->roles() == roles && w->binding_id() == raw(coordinate(0x42, binding_index)) &&
                   w->binding_version() == 1 && w->owner_id() == raw(filled(1)) &&
                   w->workspace_id() == raw(filled(2)) &&
                   (!(roles & 2) || std::ranges::any_of(w->primitives(), read_primitive)), "unexpected benchmark Welcome");
            return;
        }
        check_connection(n);
        if (const auto *event = std::get_if<events::Replaying>(&n))
            throw std::runtime_error("unexpected SDK association/replay transition: " + std::string(event->detail));
        if (const auto *event = std::get_if<events::Receipt>(&n); event && event->reply.has_failure() &&
            expected_failure != event->request)
            throw std::runtime_error(event->reply.failure().detail());
        if (const auto *event = std::get_if<events::Receipt>(&n); event && setup_session && event->reply.request_id() == setup_request) {
            auto &s = *setup_session;
            expect(!setup_received, "repeated session setup reply");
            setup_received = true;
            if (event->reply.has_detached()) {
                expect(event->reply.detached().session_id() == raw(s.id) &&
                       event->reply.detached().attachment_id() == raw(s.attachment), "mismatched detach receipt");
                s.attachment = {};
                setup_done = true;
            } else if (event->reply.has_session_list()) {
                const auto &list = event->reply.session_list();
                expect(list.sessions_size() == 1 && list.next_page_token().empty(), "session fence label is not unique");
                const auto &v = list.sessions(0);
                expect(v.session_id() == raw(s.id) && v.workspace_id() == raw(filled(2)) &&
                       v.latest_sequence() == s.cursor && v.phase() == v2::ExecutionStatus::COMPLETED,
                       "session did not reach the exact durable terminal cursor");
                setup_done = true;
            } else {
                expect(event->reply.has_session() && s.attachment == Id{}, "unexpected session setup receipt");
                const auto &v = event->reply.session();
                const auto actual = id(v.session_id());
                expect((s.id == Id{} || actual == s.id) && v.workspace_id() == raw(filled(2)) &&
                       v.after_sequence() == setup_after && v.latest_sequence() == setup_latest,
                       "session setup did not prove expected cursor bounds");
                s.id = actual;
                s.attachment = id(v.attachment_id());
            }
            return;
        }
        if (const auto *event = std::get_if<events::SessionBound>(&n)) {
            expect(setup_session && setup_received && !setup_done && event->session == setup_session->id &&
                   event->attachment == setup_session->attachment && event->preface.after_sequence == setup_after, "mismatched session stream preface");
            setup_done = true;
            return;
        }
        expect(callback != nullptr, "unexpected record during benchmark setup");
        callback(context, n);
    }
};

struct Acks {
    struct Pending { Id request; Session *session; std::uint64_t cursor; };
    std::vector<Pending> pending;
    Acks() { pending.reserve(64); }

    bool offer(Peer &p, Session &s, std::uint64_t cursor)
    {
        expect(cursor > s.ack_sent && cursor <= s.cursor && s.attachment != Id{}, "invalid benchmark ACK progress");
        auto r = command();
        auto &a = *r.mutable_cursor_ack();
        a.set_session_id(s.id.data(), s.id.size());
        a.set_attachment_id(s.attachment.data(), s.attachment.size());
        a.set_sequence(cursor);
        if (!queued(p.backend->submit(r))) return false;
        pending.push_back({id(r.request_id()), &s, cursor});
        s.ack_sent = cursor;
        ++s.ack_pending;
        return true;
    }

    bool receive(const Notice &n)
    {
        const auto *event = std::get_if<events::Receipt>(&n);
        if (!event || !event->reply.has_acknowledged()) return false;
        const auto it = std::ranges::find(pending, event->request, &Pending::request);
        expect(it != pending.end(), "unexpected cursor receipt");
        auto &s = *it->session;
        s.ack_confirmed = std::max(s.ack_confirmed, it->cursor);
        --s.ack_pending;
        *it = pending.back();
        pending.pop_back();
        return true;
    }

    bool normal(Peer &p, Session &s)
    {
        return s.ack_sent == s.cursor || s.ack_pending || offer(p, s, s.cursor);
    }
};

struct Capture {
    static constexpr std::size_t capacity = std::size_t{1} << 30;
    static constexpr std::size_t max_parts = 2'000'000;
    struct Part { std::size_t actual, expected, size; const char *stable; char fill; };
    char *data = static_cast<char *>(mmap(nullptr, capacity, PROT_READ | PROT_WRITE,
        MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0));
    std::size_t used = 0;
    std::deque<Part> parts;

    Capture() { expect(data != MAP_FAILED, "cannot reserve mixed payload capture"); }
    ~Capture() { munmap(data, capacity); }
    Capture(const Capture &) = delete;
    Capture &operator=(const Capture &) = delete;

    void copy(std::string_view actual, std::string_view expected, char fill, bool borrow)
    {
        const auto required = actual.size() + (!fill && !borrow ? expected.size() : 0);
        expect(parts.size() < max_parts && required <= capacity - used, "mixed payload capture limit exceeded");
        auto &p = parts.emplace_back(Part{used, used + actual.size(), actual.size(), borrow ? expected.data() : nullptr, fill});
        std::memcpy(data + p.actual, actual.data(), actual.size());
        if (!fill && !borrow) std::memcpy(data + p.expected, expected.data(), expected.size());
        used += required;
    }

    void verify() const
    {
        for (const auto &p : parts) {
            const std::string_view actual(data + p.actual, p.size);
            if (p.fill) expect(actual.find_first_not_of(p.fill) == actual.npos, "mixed payload mismatch");
            else expect(actual == std::string_view(p.stable ? p.stable : data + p.expected, p.size), "mixed payload mismatch");
        }
    }
};

inline void verify_payload(Capture *capture, std::string_view actual, std::string_view expected,
                           char fill = 0, bool borrow = false)
{
    expect(fill || actual.size() == expected.size(), "incorrect durable payload length");
    if (capture) capture->copy(actual, expected, fill, borrow);
    else if (fill) expect(actual.find_first_not_of(fill) == actual.npos, "incorrect durable provider bytes");
    else expect(actual == expected, "incorrect durable payload");
}

inline void match_execution(Session &s, std::uint64_t execution)
{
    expect(execution > s.last_execution && (!s.turn.execution || s.turn.execution == execution), "execution mismatch");
    s.turn.execution = execution;
}

inline bool launch(Peer &p, Session &s, std::uint64_t &sequence, unsigned prompt_bytes, Time stop = Time::max())
{
    auto &t = s.turn;
    expect(t.start == Time{}, "cannot launch over active turn");
    if (t.request.empty()) {
        t.ordinal = ++sequence;
        t.request = request_id();
        t.prompt = s.job ? "benchmark tool " + std::to_string(t.ordinal) : std::string(stream_prompt);
        if (prompt_bytes) {
            t.prompt.push_back(' ');
            expect(t.prompt.size() <= prompt_bytes, "context prompt size too small");
            std::uint64_t random = t.ordinal;
            t.prompt.reserve(prompt_bytes);
            while (t.prompt.size() < prompt_bytes) {
                random ^= random << 13; random ^= random >> 7; random ^= random << 17;
                t.prompt.push_back(static_cast<char>('a' + random % 26));
            }
        }
    }
    v2::ControlRequest r;
    r.set_request_id(t.request);
    auto &q = *r.mutable_prompt();
    q.set_session_id(s.id.data(), s.id.size());
    q.set_text(t.prompt);
    const auto at = Clock::now();
    if (at >= stop || !queued(p.backend->submit(r))) return false;
    t.start = at;
    ++s.launched;
    return true;
}

inline void durable(Session &s, const v2::DurableEvent &e, Time at, unsigned expected,
                    const Fixture *f, Capture *capture = nullptr, bool verify_stream = true,
                    bool reconcile = false)
{
    auto &t = s.turn;
    const bool tool = bool(s.job);
    expect(t.start != Time{} && t.terminal == Time{} && e.sequence() == s.cursor + 1,
           "noncontiguous, late, or inactive durable event");
    match_execution(s, e.execution_id());
    s.cursor = e.sequence();
    if (e.has_user_text()) {
        expect(!t.user_text, "duplicate durable prompt");
        verify_payload(capture, e.user_text().text(), t.prompt);
        t.user_text = true;
    } else if (e.has_tool_offered()) {
        const auto &o = e.tool_offered();
        expect(tool && f && !t.offered && o.operation_id() > s.last_operation && o.attempt_id() && o.generation() &&
               read_primitive(o.primitive()) && o.arguments_json() == f->arguments, "unexpected durable read offer");
        t.offered = o.operation_id(); t.attempt = o.attempt_id(); t.generation = o.generation();
        const auto &a = s.job->address;
        if (a.operation) expect(a.operation == t.offered && a.attempt == t.attempt && a.generation == t.generation,
                                "live dispatch disagrees with durable read offer");
    } else if (e.has_tool_output()) {
        const auto &o = e.tool_output();
        expect(tool && f && t.dispatch != Time{} && t.offered && !t.joined && o.operation_id() == t.offered &&
               o.sequence() == t.observed + 1 && t.observed < f->chunks && o.channel() == v2::STDOUT,
               "unexpected or noncontiguous durable chunk");
        const auto &j = *s.job;
        const auto chunk = j.chunks[t.observed].bytes;
        // The immutable fixture is also compared with the drained bytes before signing.
        verify_payload(capture, o.data(), capture ? Fixture::block(t.observed) :
            std::string_view(reinterpret_cast<const char *>(chunk.data()), chunk.size()), 0, true);
        if (++t.observed == f->chunks) t.last_replayed = at;
    } else if (e.has_tool_observation()) {
        const auto &o = e.tool_observation();
        const auto &d = o.disposition();
        expect(tool && f && t.submitted != Time{} && !t.joined && o.operation_id() == t.offered &&
               t.observed == f->chunks && d.outcome() == v2::SUCCEEDED && d.final_sequence() == f->chunks &&
               !d.has_exit_code() && !d.has_signal() && !d.truncated() && d.detail().empty(), "unexpected durable tool result");
        t.joined = true;
    } else if (e.has_assistant_message()) {
        const auto &a = e.assistant_message();
        expect(t.final == Time{} && a.epoch() == (tool ? 2u : 1u) && (tool ? t.joined : a.display_text().size() == expected),
               "unexpected durable assistant final");
        if (tool || verify_stream)
            verify_payload(capture, a.display_text(), tool ? tool_answer : std::string_view{}, tool ? 0 : 'x', tool);
        t.final = at;
    } else if (e.has_status()) {
        using Phase = v2::ExecutionStatus;
        switch (e.status().phase()) {
        case Phase::COMPLETED:
            expect(t.user_text && t.final != Time{} && (!tool || (t.offered && t.joined)), "terminal turn missing durable result");
            t.terminal = at;
            break;
        case Phase::ACCEPTED: case Phase::INFERENCING: case Phase::AWAITING_RUNNER: case Phase::DISPATCHED: break;
        case Phase::RECONCILING:
            expect(reconcile && tool && !t.joined, "unexpected reconciliation during tool measurement");
            break;
        default: throw std::runtime_error("turn did not progress: " + e.status().detail());
        }
    } else expect(e.has_usage(), "non-native or unexpected durable event in seeded workload");
}

inline bool preview(Session &s, const relmoor::PreviewView &p)
{
    const auto &t = s.turn;
    // Preview is lossy and not used for success, content equality, cursors or a
    // substitute for a missing final. Ignore tool-call or stale text previews.
    if (!p.call_id.empty() || t.start == Time{} || t.terminal != Time{} || t.final != Time{} ||
        p.execution_id != t.execution || p.epoch != (s.job ? 2u : 1u)) return false;
    expect(!p.text.empty(), "empty assistant preview");
    return true;
}

inline void tool_notice(Peer &p, Session &s, Fixture &f, const Notice &n, Time at)
{
    expect(bool(s.job), "tool notice for streaming session");
    auto &j = *s.job;
    auto &t = s.turn;
    if (const auto *event = std::get_if<events::ToolLost>(&n)) {
        expect((event->preface.attempt.operation <= s.last_operation ||
               (event->preface.attempt == j.address && t.submitted != Time{})), "tool exchange lost before report submission");
        return; // Transport retirement is not a settlement ACK.
    }
    expect(t.start != Time{}, "tool notice for inactive session");
    if (const auto *event = std::get_if<events::ToolOpen>(&n)) {
        expect(event->preface.mode == wire::ToolMode::dispatch && j.stream < 0,
               "unexpected or reconciliation tool stream in quiescent benchmark");
        const auto &a = event->preface.attempt;
        expect(a.session == s.id && a.operation > s.last_operation && a.attempt && a.generation && a.nonce != Id{} &&
               (!t.offered || (t.offered == a.operation && t.attempt == a.attempt && t.generation == a.generation)),
               "stale tool grant or durable offer mismatch");
        match_execution(s, a.execution);
        j.address = a;
        j.stream = event->stream;
    } else if (const auto *event = std::get_if<events::ToolRecord>(&n)) {
        expect(event->stream == j.stream && event->preface.attempt == j.address && event->tool.has_dispatch() &&
               !j.recorded, "unexpected tool dispatch record");
        j.dispatch = event->tool.dispatch();
        j.recorded = true;
        expect(t.dispatch == Time{}, "duplicate tool dispatch");
        t.dispatch = at;
        const auto *w = p.backend->welcome();
        expect(w && j.runner.begin(*w, {j.address, wire::ToolMode::dispatch, &j.dispatch}, f.approval(), j.permit) ==
               relmoor::RunnerResult::ready, "SDK rejected the exact sealed read invocation");
        f.read({j.payload.data(), f.size()});
        for (unsigned i = 0; i < f.chunks; ++i) {
            const auto *data = j.payload.data() + i * chunk_size;
            expect(Fixture::block(i) == std::string_view(reinterpret_cast<const char *>(data), chunk_size),
                   "sealed read changed");
            j.chunks[i] = {i + 1, v2::STDOUT, {data, chunk_size}};
        }
        t.read_drained = Clock::now();
        expect(j.runner.complete(j.permit, {j.chunks.data(), f.chunks}, {v2::SUCCEEDED, {}, {}, false, {}},
                                 id(request_id()), j.reply) == relmoor::RunnerResult::ready,
               "SDK refused to sign and save drained read");
        t.read_hashed = Clock::now();
    } else if (const auto *event = std::get_if<events::ToolSettled>(&n)) {
        const auto *w = p.backend->welcome();
        expect(w && event->attempt == j.address &&
               t.submitted != Time{} && t.settled == Time{} &&
               j.runner.settled(*w, j.address, event->request) == relmoor::RunnerResult::ready,
               "native ToolSettled did not match the saved report");
        t.settled = at;
    } else if (const auto *event = std::get_if<events::Receipt>(&n)) {
        // Backend emits the specialized ToolSettled followed by the correlated receipt.
        expect(event->reply.has_tool_settled() && t.settled != Time{} && j.acknowledged && !j.confirmation,
               "unexpected tool control receipt");
        j.confirmation = true;
    } else throw std::runtime_error("unexpected cancellation or tool notice");
}

inline bool advance_tool(Peer &p, Session &s)
{
    auto &j = *s.job;
    auto &t = s.turn;
    if (!j.reply.size() || t.submitted != Time{}) return true;
    const bool fin = j.next + 1 == j.reply.size();
    const auto at = Clock::now();
    if (const auto *chunk = j.reply.chunk(j.next)) {
        expect(!fin, "chunk cannot terminate saved read observation");
        if (!queued(p.backend->send_tool_chunk(j.stream, *chunk))) return false;
    } else {
        if (j.pending.body_case() == v2::RunnerToolRecord::BODY_NOT_SET)
            expect(j.reply.make_record(j.next, j.pending), "cannot frame saved read observation");
        if (!queued(p.backend->send_tool(j.stream, j.pending, fin))) return false;
    }
    if (j.next && !fin) {
        if (t.first_chunk == Time{}) t.first_chunk = at;
        t.last_chunk = at;
    }
    if (fin) t.submitted = at;
    ++j.next;
    j.pending.Clear();
    return true;
}

inline bool admitted(Session &s, const Notice &n, Time at)
{
    const auto *event = std::get_if<events::Receipt>(&n);
    if (!event || !event->reply.has_admitted() || event->reply.request_id() != s.turn.request) return false;
    auto &t = s.turn;
    expect(t.start != Time{} && t.admitted == Time{} && event->reply.admitted().session_id() == raw(s.id),
           "unexpected prompt admission");
    match_execution(s, event->reply.admitted().execution_id());
    t.admitted = at;
    return true;
}

inline Id addressed_session(const Notice &n)
{
    return std::visit([](const auto &event) -> Id {
        if constexpr (requires { event.session; }) return event.session;
        else if constexpr (requires { event.attempt; }) return event.attempt.session;
        else if constexpr (requires { event.preface.attempt; }) return event.preface.attempt.session;
        else if constexpr (requires { event.reply; }) {
            if (event.reply.has_admitted()) return id(event.reply.admitted().session_id());
            if (event.reply.has_tool_settled()) return id(event.reply.tool_settled().ref().session_id());
        }
        throw std::runtime_error("unexpected benchmark notice or missing session address");
    }, n);
}

inline bool complete(const Session &s)
{
    const auto &t = s.turn;
    return t.admitted != Time{} && t.terminal != Time{} && (!s.job || s.job->confirmation);
}

inline Time finished(const Session &s)
{
    return std::max({s.turn.admitted, s.turn.terminal, s.turn.settled});
}

inline void retire(Session &s)
{
    expect(complete(s), "retiring incomplete turn");
    s.last_execution = s.turn.execution;
    if (s.job) {
        s.last_operation = s.job->address.operation;
        s.job->reset();
    }
    ++s.completed;
    s.turn = {};
}

struct Record { unsigned session; wire::Attempt address; wire::Digest digest; };

inline Record record(const Session &s, unsigned session)
{
    expect(s.job && !s.job->serialized_completion.empty() && complete(s), "cannot audit an unconfirmed tool turn");
    return {session, s.job->address, s.job->signed_digest};
}

inline constexpr char audit_header[] =
    "session_id,execution_id,operation_id,attempt_id,generation,chunk_count,chunk_bytes,evidence_nonce,chunk_sha256\n";

inline void audit_row(std::ostream &out, const Record &r, unsigned chunks)
{
    const auto &a = r.address;
    out << uuid(bytes(a.session)) << ',' << a.execution << ',' << a.operation << ',' << a.attempt << ','
        << a.generation << ',' << chunks << ',' << chunks * chunk_size << ',' << hex(bytes(a.nonce)) << ',' << hex(r.digest) << '\n';
}

inline std::size_t find_session(std::span<const Session> sessions, const Id &sid)
{
    const auto i = std::ranges::find(sessions, sid, &Session::id);
    expect(i != sessions.end(), "record for unknown benchmark session");
    return static_cast<std::size_t>(i - sessions.begin());
}
} // namespace bench_turn_v2
