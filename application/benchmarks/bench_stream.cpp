// Native RELMOOR streaming load against bench_provider's fixed 'x' payload.
// Preview observations are lossy. The durable AssistantMessage and its cursor
// are checked independently. Emit CSV only after the measured window and drain.
#include "bench_v2.hpp"
#include "relmoor/cursor.hpp"

#include <array>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace {
using namespace bench_v2;
using namespace std::chrono;
using namespace std::chrono_literals;
using Time = Clock::time_point;
constexpr auto turn_timeout = 60s, ping_timeout = 10s;
constexpr auto control_retry = 4ms;
constexpr auto ping_interval = 2500us;
constexpr unsigned max_sessions = 12;
constexpr std::size_t max_samples = 10'000'000;
constexpr char prompt_text[] = "benchmark stream";

unsigned number(const char *text, unsigned min, unsigned max)
{
    unsigned n;
    const auto end = text + std::strlen(text);
    const auto [p, ec] = std::from_chars(text, end, n);
    if (ec != std::errc{} || p != end || n < min || n > max)
        throw std::runtime_error("invalid numeric argument");
    return n;
}

unsigned long long ns(Clock::duration value)
{
    return static_cast<unsigned long long>(duration_cast<nanoseconds>(value).count());
}

std::string_view view(const Id &id)
{
    return {reinterpret_cast<const char *>(id.data()), id.size()};
}

Id read_id(std::string_view bytes)
{
    Id id;
    if (bytes.size() != id.size()) throw std::runtime_error("invalid identifier length");
    std::memcpy(id.data(), bytes.data(), id.size());
    if (id == Id{}) throw std::runtime_error("invalid nil identifier");
    return id;
}

enum class Metric : std::uint8_t { preview_ttft, preview_gap, preview_jitter, durable_final, ping };
constexpr const char *sample_names[] = {"preview_ttft_ns", "preview_gap_ns", "preview_jitter_ns", "durable_final_ns", "ping_ns"};
struct Sample { unsigned long long value; unsigned epoch; std::uint16_t session; Metric kind; };
struct Epoch { std::uint64_t durable_bytes = 0, preview_bytes = 0, preview_events = 0, events = 0, completions = 0, ping_censored = 0; };

struct Session {
    Id id{}, attachment{};
    v2::ControlRequest prompt, ack;
    relmoor::AckWindow window;
    std::uint64_t cursor = 0, ack_pending = 0, acked = 0;
    std::uint64_t admitted = 0, observed = 0;
    std::uint64_t after = 0, final_events = 0, final_bytes = 0;
    Time start{}, last_preview{};
    std::optional<unsigned long long> last_gap;
    bool bound = false, active = false, terminal = false, final = false, tracking = false;
};

struct ControlQueue {
    // One Prompt and one cumulative ACK per session, plus one Ping. All
    // requests outlive their queue entries, and none are modified until reply.
    std::array<const v2::ControlRequest *, 2 * max_sessions + 1> requests{};
    std::size_t head = 0, count = 0, high_water = 0;
    unsigned long long stalls = 0;
    Time retry = Time::max();

    bool send(Backend &backend, const v2::ControlRequest &r)
    {
        switch (backend.submit(r)) {
        case Submit::queued: return true;
        case Submit::pressure: ++stalls; return false;
        default: throw std::runtime_error("SDK refused benchmark control request");
        }
    }

    void push(Backend &backend, const v2::ControlRequest &r)
    {
        if (!count) {
            if (send(backend, r)) return;
            retry = Clock::now() + control_retry;
        }
        if (count == requests.size()) throw std::runtime_error("benchmark control queue capacity exceeded");
        requests[(head + count) % requests.size()] = &r;
        high_water = std::max(high_water, ++count);
    }

    void drain(Backend &backend, Time at)
    {
        if (at < retry) return;
        while (count) {
            if (!send(backend, *requests[head])) { retry = Clock::now() + control_retry; return; }
            head = (head + 1) % requests.size();
            --count;
        }
        retry = Time::max();
    }
};

struct Workload {
    std::vector<Session> sessions;
    std::vector<Epoch> totals;
    std::vector<Sample> samples;
    const std::string fixture;
    const seconds epoch_duration;
    const bool pings;
    Id sequence = read_id(request_id());
    ControlQueue controls;
    v2::ControlRequest open, ping, detach, status;
    std::optional<std::uint32_t> remaining;
    std::size_t opening = 0;
    std::uint64_t notifications = 0, warm_completions = 0, drain_completions = 0;
    Time measured{}, end{}, ping_start{}, ping_due{};

    Workload(unsigned count, unsigned epochs, unsigned expected, seconds epoch_duration, bool pings)
        : sessions(count), totals(epochs), fixture(expected, 'x'), epoch_duration(epoch_duration), pings(pings)
    {
        samples.reserve(max_samples);
        open.mutable_open_session()->set_attach(true);
        ping.mutable_ping();
    }

    void tag(v2::ControlRequest &r)
    {
        // One random starting point per run; subsequent correlations are
        // distinct without allocating or generating entropy inside the loop.
        for (auto &byte : sequence) if (++byte) {
            r.set_request_id(sequence.data(), sequence.size());
            return;
        }
        sequence.front() = 1; // Skip the nil ID on wraparound.
        r.set_request_id(sequence.data(), sequence.size());
    }

    void sample(unsigned epoch, unsigned session, Metric metric, unsigned long long value)
    {
        if (samples.size() == max_samples) throw std::runtime_error("sample limit exceeded");
        samples.push_back({value, epoch, static_cast<std::uint16_t>(session), metric});
    }

    unsigned epoch(Time at) const { return static_cast<unsigned>((at - measured) / epoch_duration); }

    void receipt(const events::Receipt &receipt, Time at)
    {
        if (receipt.reply.has_failure()) throw std::runtime_error(receipt.reply.failure().detail());
        const auto rid = view(receipt.request);
        const auto &r = receipt.reply;
        if (opening < sessions.size() && rid == open.request_id()) {
            auto &s = sessions[opening];
            if (!r.has_session() || s.id != Id{} || r.session().after_sequence() || r.session().latest_sequence())
                throw std::runtime_error("invalid new session");
            const auto sid = read_id(r.session().session_id());
            for (const auto &existing : sessions) if (existing.id == sid)
                throw std::runtime_error("duplicate session identifier");
            s.id = sid;
            s.attachment = read_id(r.session().attachment_id());
            s.prompt.mutable_prompt()->set_session_id(r.session().session_id());
            s.prompt.mutable_prompt()->set_text(prompt_text);
            s.ack.mutable_cursor_ack()->set_session_id(r.session().session_id());
            s.ack.mutable_cursor_ack()->set_attachment_id(r.session().attachment_id());
            return;
        }
        if (rid == status.request_id() && r.has_server_status()) {
            remaining = r.server_status().active_attachments();
            return;
        }
        if (rid == detach.request_id() && r.has_detached()) {
            for (auto &s : sessions) {
                if (s.bound && r.detached().session_id() == view(s.id) &&
                    r.detached().attachment_id() == view(s.attachment)) {
                    s.bound = false;
                    return;
                }
            }
            throw std::runtime_error("misaddressed detach receipt");
        }
        for (auto &s : sessions) {
            if (s.active && !s.admitted && rid == s.prompt.request_id()) {
                if (at >= s.start + turn_timeout || !r.has_admitted() || r.admitted().session_id() != view(s.id) ||
                    !r.admitted().execution_id() || (s.observed && s.observed != r.admitted().execution_id()))
                    throw std::runtime_error("invalid or late admission");
                s.admitted = r.admitted().execution_id();
                if (s.terminal) s.active = false;
                return;
            }
            if (s.ack_pending && rid == s.ack.request_id()) {
                if (!r.has_acknowledged() || !s.window.confirmed(s.ack_pending))
                    throw std::runtime_error("invalid CursorAck receipt");
                s.acked = s.ack_pending;
                s.ack_pending = 0;
                return;
            }
        }
        throw std::runtime_error("unexpected benchmark receipt");
    }

    void durable(Session &s, unsigned index, const v2::DurableEvent &e, Time at)
    {
        if (!s.active || s.terminal || at >= s.start + turn_timeout || !e.execution_id() ||
            (s.admitted && s.admitted != e.execution_id()) || (s.observed && s.observed != e.execution_id()) ||
            e.sequence() != s.cursor + 1)
            throw std::runtime_error("unexpected durable event or noncontiguous cursor");
        s.observed = e.execution_id();
        if (!s.tracking && at >= measured) { s.tracking = true; s.after = s.cursor; }
        s.cursor = e.sequence();
        auto *tot = at >= measured && at < end ? &totals[epoch(at)] : nullptr;
        if (tot) ++tot->events;
        if (e.has_assistant_message()) {
            const auto &m = e.assistant_message();
            // Compare the borrowed payload in place. No second frame-sized
            // copy or digest is needed here: every byte must be the fixture.
            if (s.final || m.epoch() != 1 || m.display_text() != fixture)
                throw std::runtime_error("duplicate or incorrect durable AssistantMessage");
            s.final = true;
            if (s.tracking) { ++s.final_events; s.final_bytes += m.display_text().size(); }
            if (tot) {
                tot->durable_bytes += m.display_text().size();
                if (s.start >= measured) sample(epoch(at), index, Metric::durable_final, ns(at - s.start));
            }
        } else if (e.has_status()) {
            const auto phase = e.status().phase();
            if (phase == v2::ExecutionStatus::COMPLETED) {
                if (!s.final) throw std::runtime_error("completed without a durable AssistantMessage");
                s.terminal = true;
                if (s.admitted) s.active = false;
                if (tot) ++tot->completions;
                else if (at < measured) ++warm_completions;
                else ++drain_completions;
            } else if (phase != v2::ExecutionStatus::ACCEPTED && phase != v2::ExecutionStatus::INFERENCING) {
                throw std::runtime_error("unexpected stream workload status: " + e.status().detail());
            }
        } else if (e.has_tool_offered() || e.has_tool_output() || e.has_tool_observation() ||
                   e.has_legacy_model_text() || e.has_legacy_tool_event()) {
            throw std::runtime_error("unexpected tool or legacy event in v2 stream workload");
        }
        s.window.due(s.cursor, at); // Start the 16-event / 16-ms window at delivery.
    }

    void preview(Session &s, unsigned index, const relmoor::PreviewView &p, Time at)
    {
        if (!s.active || s.terminal || s.final || !s.observed || s.observed != p.execution_id ||
            p.epoch != 1 || !p.call_id.empty() || p.text.empty())
            throw std::runtime_error("misaddressed or unexpected Preview");
        if (at >= measured && at < end) {
            const unsigned i = epoch(at);
            totals[i].preview_bytes += p.text.size();
            ++totals[i].preview_events;
            if (s.last_preview == Time{} && s.start >= measured) {
                sample(i, index, Metric::preview_ttft, ns(at - s.start));
            } else if (s.last_preview >= measured) {
                const auto gap = ns(at - s.last_preview);
                sample(i, index, Metric::preview_gap, gap);
                // Variation between two actual consecutive gaps in this turn.
                // Missing/dropped previews never produce synthetic timestamps.
                if (s.last_gap) {
                    const auto previous = *s.last_gap;
                    sample(i, index, Metric::preview_jitter, gap >= previous ? gap - previous : previous - gap);
                }
                s.last_gap = gap;
            }
        }
        s.last_preview = at;
    }

    static void notice(void *opaque, const Notice &n)
    {
        const auto at = Clock::now();
        auto &self = *static_cast<Workload *>(opaque);
        ++self.notifications;
        if (std::holds_alternative<events::Ready>(n)) return;
        check_connection(n);
        if (const auto *event = std::get_if<events::Replaying>(&n))
            throw std::runtime_error("benchmark lost its original association or cursor: " + std::string(event->detail));
        if (const auto *event = std::get_if<events::Pong>(&n)) {
            if (self.ping_start == Time{} || view(event->request) != self.ping.request_id())
                throw std::runtime_error("unexpected Pong");
            if (self.ping_start >= self.measured && self.ping_start < self.end) {
                if (at >= self.ping_start + ping_timeout) ++self.totals[self.epoch(self.ping_start)].ping_censored;
                else if (at < self.end) self.sample(self.epoch(at), 0, Metric::ping, ns(at - self.ping_start));
            }
            self.ping_start = {};
            return;
        }
        if (const auto *event = std::get_if<events::PingTimeout>(&n)) {
            if (self.ping_start == Time{} || view(event->request) != self.ping.request_id())
                throw std::runtime_error("unexpected Ping timeout");
            if (self.ping_start >= self.measured && self.ping_start < self.end)
                ++self.totals[self.epoch(self.ping_start)].ping_censored;
            self.ping_start = {};
            return;
        }
        if (const auto *receipt = std::get_if<events::Receipt>(&n)) { self.receipt(*receipt, at); return; }
        for (unsigned i = 0; i < self.sessions.size(); ++i) {
            auto &s = self.sessions[i];
            const auto matches = [&](const auto *event) {
                return event && s.id == event->session && s.attachment == event->attachment;
            };
            if (const auto *event = std::get_if<events::SessionBound>(&n); matches(event) && !s.bound && !event->preface.after_sequence && s.window.begin(0)) {
                s.bound = true;
                return;
            }
            if (const auto *event = std::get_if<events::Durable>(&n); matches(event) && s.bound) { self.durable(s, i, event->durable, at); return; }
            if (const auto *event = std::get_if<events::Preview>(&n); matches(event) && s.bound) { self.preview(s, i, event->preview, at); return; }
        }
        throw std::runtime_error("unexpected session attachment or SDK notice");
    }

    void run(Backend &backend, seconds warm)
    {
        Backend *peers[]{&backend};
        if (!drive(peers, Clock::now() + 10s, [&] { return backend.welcome() != nullptr; }))
            throw std::runtime_error("pairing timed out");
        for (; opening < sessions.size(); ++opening) {
            tag(open);
            if (backend.submit(open) != Submit::queued ||
                !drive(peers, Clock::now() + 10s, [&] { return sessions[opening].bound; }))
                throw std::runtime_error("attached OpenSession failed or timed out");
        }

        measured = Clock::now() + warm;
        end = measured + epoch_duration * static_cast<unsigned>(totals.size());
        auto drain_deadline = Time::max();
        for (;;) {
            auto now = Clock::now();
            controls.drain(backend, now);
            auto deadline = Time::max();
            bool active = false, all_acked = true;
            for (auto &s : sessions) {
                if (!s.active && now < end) {
                    now = Clock::now();
                    if (now < end) {
                        tag(s.prompt);
                        s.start = now;
                        s.admitted = s.observed = 0;
                        s.last_preview = {};
                        s.last_gap.reset();
                        s.active = true;
                        s.final = s.terminal = false;
                        controls.push(backend, s.prompt);
                    }
                }
                if (s.active) {
                    active = true;
                    if (now >= s.start + turn_timeout)
                        throw std::runtime_error("unfinished stream turn in session " + uuid(view(s.id)));
                    deadline = std::min(deadline, s.start + turn_timeout);
                }
                all_acked &= s.acked == s.cursor;
                if (s.window.due(s.cursor, now)) {
                    if (s.ack_pending) throw std::runtime_error("overlapping CursorAck");
                    tag(s.ack);
                    s.ack.mutable_cursor_ack()->set_sequence(s.cursor);
                    controls.push(backend, s.ack);
                    if (!s.window.sent(s.cursor, now)) throw std::runtime_error("invalid CursorAck window");
                    s.ack_pending = s.cursor;
                }
                if (const auto ack = s.window.deadline()) deadline = std::min(deadline, *ack);
            }
            now = Clock::now();
            if (pings && ping_start == Time{} && now < end && now >= ping_due) {
                tag(ping);
                ping_start = now;
                ping_due = now + ping_interval;
                controls.push(backend, ping);
            }
            if (now < end) deadline = std::min(deadline, end);
            if (pings && ping_start == Time{} && now < ping_due && now < end) deadline = std::min(deadline, ping_due);
            if (ping_start != Time{}) {
                if (now >= ping_start + turn_timeout + 1s) throw std::runtime_error("SDK did not report Ping timeout");
                deadline = std::min(deadline, ping_start + turn_timeout + 1s);
            }
            if (now >= end && !active && ping_start == Time{}) {
                // v2 Pong is I/O-local and cannot fence database ACK writes.
                // Drain through correlated ACK receipts for every exact cursor.
                if (all_acked && !controls.count) break;
                if (drain_deadline == Time::max()) drain_deadline = now + 10s;
                if (now >= drain_deadline) throw std::runtime_error("final CursorAck drain timed out");
                deadline = std::min(deadline, drain_deadline);
            }
            const auto before = notifications;
            drive(peers, std::min(deadline, controls.retry), [&] { return notifications != before; });
        }
    }

    void close_sessions(Backend &backend)
    {
        Backend *peers[]{&backend};
        for (auto &s : sessions) {
            tag(detach);
            auto *d = detach.mutable_detach_session();
            d->set_session_id(s.id.data(), s.id.size());
            d->set_attachment_id(s.attachment.data(), s.attachment.size());
            if (backend.submit(detach) != Submit::queued ||
                !drive(peers, Clock::now() + 10s, [&] { return !s.bound; }))
                throw std::runtime_error("stream benchmark detach failed or timed out");
        }
        // A Detach receipt can precede native stream retirement. This
        // isolated fixture needs every attachment slot for its mixed phase.
        const auto deadline = Clock::now() + 10s;
        status.mutable_server_status();
        do {
            tag(status);
            remaining.reset();
            if (Clock::now() >= deadline || backend.submit(status) != Submit::queued ||
                !drive(peers, deadline, [&] { return remaining.has_value(); }))
                throw std::runtime_error("stream attachment retirement failed or timed out");
            if (*remaining) drive(peers, std::min(deadline, Clock::now() + control_retry), [] { return false; });
        } while (*remaining);
        backend.pump();
    }

    void write_metadata(const char *path) const
    {
        std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> hash{EVP_MD_CTX_new(), EVP_MD_CTX_free};
        if (!hash) throw std::runtime_error("cannot allocate audit digest");
        std::ofstream out(path);
        // Keep the CSV fields used by the shared replay audit. Model counts in
        // v2 refer only to durable AssistantMessage rows, never to Previews.
        out << "session_id,after_sequence,latest_sequence,model_events,model_bytes,sha256\n";
        constexpr char digits[] = "0123456789abcdef";
        for (const auto &s : sessions) {
            if (!s.tracking || s.cursor != s.acked || s.cursor <= s.after ||
                EVP_DigestInit_ex(hash.get(), EVP_sha256(), nullptr) != 1)
                throw std::runtime_error("cannot audit unconfirmed session cursor");
            // Each observed final was compared exactly with fixture in the
            // callback. Hash those verified bytes, in order, after the drain.
            for (std::uint64_t i = 0; i < s.final_events; ++i)
                if (EVP_DigestUpdate(hash.get(), fixture.data(), fixture.size()) != 1)
                    throw std::runtime_error("cannot hash durable payload");
            unsigned char digest[32];
            unsigned length = 0;
            if (EVP_DigestFinal_ex(hash.get(), digest, &length) != 1 || length != sizeof(digest))
                throw std::runtime_error("cannot finalize durable payload digest");
            out << uuid(view(s.id)) << ',' << s.after << ',' << s.cursor << ',' << s.final_events << ',' << s.final_bytes << ',';
            for (unsigned char byte : digest) out << digits[byte >> 4] << digits[byte & 15];
            out << '\n';
        }
        out.close();
        if (!out) throw std::runtime_error("cannot write streaming audit metadata");
    }

    void write_csv() const
    {
        std::puts("kind,epoch,session,value");
        std::printf("warm_completions,-,-,%llu\n", static_cast<unsigned long long>(warm_completions));
        std::printf("drain_completions,-,-,%llu\n", static_cast<unsigned long long>(drain_completions));
        std::printf("whole_run_control_stalls,-,-,%llu\n", controls.stalls);
        std::printf("whole_run_control_queue_high_water,-,-,%zu\n", controls.high_water);
        for (unsigned i = 0; i < totals.size(); ++i) {
            const auto &tot = totals[i];
            const auto start = measured + i * epoch_duration;
            std::printf("epoch_seconds,%u,-,%lld\n", i, static_cast<long long>(epoch_duration.count()));
            std::printf("epoch_start_ns,%u,-,%llu\n", i, ns(start.time_since_epoch()));
            std::printf("epoch_end_ns,%u,-,%llu\n", i, ns((start + epoch_duration).time_since_epoch()));
            std::printf("durable_bytes,%u,-,%llu\n", i, static_cast<unsigned long long>(tot.durable_bytes));
            std::printf("preview_bytes,%u,-,%llu\n", i, static_cast<unsigned long long>(tot.preview_bytes));
            std::printf("preview_events,%u,-,%llu\n", i, static_cast<unsigned long long>(tot.preview_events));
            std::printf("ping_censored,%u,-,%llu\n", i, static_cast<unsigned long long>(tot.ping_censored));
            std::printf("events,%u,-,%llu\n", i, static_cast<unsigned long long>(tot.events));
            std::printf("completions,%u,-,%llu\n", i, static_cast<unsigned long long>(tot.completions));
        }
        for (const auto &s : samples)
            std::printf("%s,%u,%u,%llu\n", sample_names[static_cast<unsigned>(s.kind)], s.epoch,
                        static_cast<unsigned>(s.session), s.value);
        if (std::fflush(stdout) || std::ferror(stdout)) throw std::runtime_error("output failed");
    }
};
} // namespace

int main(int argc, char **argv)
{
    using namespace bench_v2;
    using namespace std::chrono;
    try {
        if (argc != 12 && argc != 13) throw std::runtime_error(
            "usage: bench_stream HOST PORT CA PAIRING_FILE WORKSPACE SESSIONS WARM_SECONDS EPOCH_SECONDS EPOCHS EXPECTED_BYTES METADATA_CSV [--ping]");
        const bool pings = argc == 13;
        if (pings && std::string_view(argv[12]) != "--ping") throw std::runtime_error("unknown option");
        const auto port = number(argv[2], 1, 65535), count = number(argv[6], 1, max_sessions);
        const auto warm = seconds(number(argv[7], 0, 3600)), duration = seconds(number(argv[8], 1, 3600));
        const auto epochs = number(argv[9], 1, 1000), expected = number(argv[10], 1, wire::max_display);
        auto pairing = key(argv[4]);
        // Use the SDK's ACK window policy, but submit ACKs explicitly so the
        // last acknowledged cursor can be proven before the SQL audit starts.
        auto cfg = config(argv[1], port, argv[3], 0, 1, {}, false);
        cfg.reconnect = false;
        cfg.request_timeout = turn_timeout;
        Workload workload(count, epochs, expected, duration, pings);
        Backend backend(std::move(cfg), *pairing, Workload::notice, &workload);
        workload.run(backend, warm);
        workload.close_sessions(backend);
        workload.write_metadata(argv[11]);
        workload.write_csv();
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "bench_stream: %s\n", e.what());
        return 1;
    }
}
