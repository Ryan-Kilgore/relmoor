#include "owned_handle.hpp"
#include "relmoor/backend.hpp"
#include "relmoor/runner.hpp"
#include "wire/lanes.hpp"
#include "wire/proof.hpp"
#include "wire/validation.hpp"
#include "relmoor/cursor.hpp"

#include "quic/session.hpp"

#include <openssl/evp.h>
#include <openssl/rand.h>

#include <algorithm>
#include <array>
#include <cstring>
#include <stdexcept>
#include <utility>

namespace relmoor {
namespace {
namespace w = harness::wire;
using Wire = harness::QuicSession;
using Time = Clock::time_point;
using namespace std::chrono_literals;
constexpr auto never = Time::max();
constexpr auto bind_timeout = 5s;
constexpr auto stream_retry = 25ms;
constexpr auto send_retry = 4ms;
constexpr unsigned slots = 39, tool_slots = 16, correlations = 64, probe_slots = 8;

// The supported Linux steady clock and the reactor both use CLOCK_MONOTONIC.
constexpr Time transport_deadline(std::optional<harness::MonoTime> expiry, Time now) noexcept {
    static_assert(std::is_same_v<Clock::duration, std::chrono::nanoseconds>);
    if (!expiry) return never;
    const auto largest = static_cast<harness::MonoTime>(never.time_since_epoch().count() - 1);
    const auto target = static_cast<Clock::rep>(std::min(*expiry, largest));
    return std::max(now, Time{Clock::duration{target}});
}
static_assert(transport_deadline({}, Time{2ns}) == never);
static_assert(transport_deadline(1, Time{2ns}) == Time{2ns});
static_assert(transport_deadline(3, Time{2ns}) == Time{3ns});
static_assert(transport_deadline(UINT64_MAX, Time{2ns}) == never - 1ns);

Id id(std::string_view bytes) noexcept {
    Id result{};
    if (bytes.size() == result.size()) std::memcpy(result.data(), bytes.data(), result.size());
    return result;
}
Id nonce() {
    Id value;
    do {
        if (RAND_bytes(value.data(), value.size()) != 1) throw std::runtime_error("cannot generate RELMOOR request ID");
    } while (value == Id{});
    return value;
}
void request_id(v2::ControlRequest &r, const Id &value) { r.set_request_id(value.data(), value.size()); }
w::Attempt attempt(const v2::AttemptRef &r) noexcept {
    return {id(r.session_id()), r.execution_id(), r.operation_id(), r.attempt_id(), r.generation(), id(r.nonce())};
}

using Request = v2::ControlRequest;
using Reply = v2::ControlReply;
namespace validation = w::validation;

bool mutation(Request::BodyCase kind) noexcept {
    switch (kind) {
    case Request::kOpenSession: case Request::kPrompt: case Request::kInterrupt:
    case Request::kCursorAck: case Request::kLoginStart: case Request::kLoginResult:
        return true;
    default:
        return false;
    }
}
struct Lane {
    Id remote{};
    StreamId stream = -1;
    bool bound() const noexcept { return remote != Id{}; }
};
struct Following {
    Id session;
    Cursor cursor;
    AckWindow ack;
    Lane lane;
    Id initial{};
    Request::BodyCase first = Request::BODY_NOT_SET;
    std::uint64_t after, preview_sequence = 0, execution = 0;
    std::uint32_t final_epoch = 0;
    Time retry = never, ack_retry = Time::min();
    bool committed = false, wanted = true, terminal = false;
    Following(Id s, std::uint64_t n) : session(s), cursor(n), after(n) {}
};
struct Watching {
    Request request;
    Lane lane;
    Time retry = never;
    bool committed = false;
};
struct Tool {
    Preface preface;
    StreamId stream;
    bool ready = false, parked = false;
};
enum class Operation { ordinary, first_session, retry_session, detach, watch, ack, tool };
struct Pending {
    Id id;
    Reply::BodyCase expected;
    Time until;
    Operation kind = Operation::ordinary;
    StreamId stream = -1, tool_stream = -1;
    unsigned slot = 0;
    std::uint64_t sequence = 0;
    bool internal = false, mutating = false;
    Attempt tool{};
};
struct Probe {
    Id id;
    std::uint64_t nonce;
    Time until;
    bool datagram;
};

// The arrays are bounded by the transport's stream and correlation ceilings.
// Slot numbers are retained only while the corresponding request is pending.
template<class Array, class Pred>
auto locate(Array &array, Pred pred) {
    return std::ranges::find_if(array, [&](auto &x) { return x && pred(*x); });
}
template<class Array>
auto vacant(Array &array) { return std::ranges::find_if(array, [](const auto &x) { return !x; }); }
} // namespace

struct Backend::State {
    Config config;
    harness::OwnedHandle<EVP_PKEY, EVP_PKEY_free> key;
    Callback callback;
    void *context;
    harness::Reactor reactor;
    std::optional<Wire> wire;
    Wire::Peer peer = 0;
    Id hello{};
    Time hello_until = never;
    std::uint64_t probe_nonce = 0;
    std::optional<v2::Welcome> identity;
    std::array<std::optional<Following>, slots> sessions;
    std::array<std::optional<Watching>, slots> watches;
    std::array<std::optional<Tool>, tool_slots> tools;
    std::array<std::optional<Probe>, probe_slots> probes;
    std::vector<Pending> pending;
    Time connect_at = Time::min();
    unsigned failures = 0;
    bool runnable = true, drop = false;

    State(Config c, EVP_PKEY &k, Callback cb, void *user)
        : config(std::move(c)), callback(cb), context(user) {
        if (config.host.empty() || !config.port || config.ca_file.empty() || config.binding == Id{} ||
            !w::valid_id(config.binding_version) || !(config.roles & 3) || (config.roles & ~3u) ||
            config.request_timeout <= 0ms || config.primitives.size() > w::max_primitives ||
            (!(config.roles & Wire::runner) && !config.primitives.empty()) || !EVP_PKEY_is_a(&k, "ED25519"))
            throw std::invalid_argument("invalid RELMOOR connection configuration");
        if (config.instance_id == Id{}) config.instance_id = nonce();
        std::ranges::sort(config.primitives, [](const auto &a, const auto &b) {
            return a.action() < b.action() || (a.action() == b.action() && a.version() < b.version());
        });
        if (EVP_PKEY_up_ref(&k) != 1) throw std::runtime_error("cannot retain RELMOOR pairing key");
        key.reset(&k);
        if (reactor.initialize() != 0) throw std::runtime_error(reactor.failed_operation());
        pending.reserve(correlations);
    }

    void note(const Notice &n) { if (callback) callback(context, n); }
    auto correlation(const Id &rid) const { return std::ranges::find(pending, rid, &Pending::id); }
    bool used(const Id &rid) const {
        return correlation(rid) != pending.end() ||
            locate(probes, [&](const Probe &p) { return p.id == rid; }) != probes.end();
    }
    Id request_id_for_retry() const {
        auto rid = nonce();
        while (used(rid)) rid = nonce();
        return rid;
    }
    auto find_session(StreamId sid) { return locate(sessions, [&](const Following &s) { return s.lane.stream == sid; }); }
    auto find_watch(StreamId sid) { return locate(watches, [&](const Watching &s) { return s.lane.stream == sid; }); }
    auto find_tool(StreamId sid) { return locate(tools, [&](const Tool &t) { return t.stream == sid; }); }
    bool subscription_room() const {
        const auto occupied = [](const auto &slot) { return slot.has_value(); };
        return std::ranges::count_if(sessions, occupied) + std::ranges::count_if(watches, occupied) < slots;
    }
    Pending remove(std::vector<Pending>::const_iterator it) {
        const auto pos = it - pending.cbegin();
        auto result = *it;
        pending[pos] = pending.back();
        pending.pop_back();
        return result;
    }
    void lost_request(const Pending &p, std::string_view why) {
        if (p.internal || p.until == never) return; // Already notified for a control tombstone.
        if (p.mutating) note(events::UnknownReceipt{p.id, why});
        else note(events::RequestLost{p.id, why});
    }
    void probe_timeout(std::optional<Probe> &slot) {
        const auto p = *slot;
        slot.reset();
        note(events::PingTimeout{p.id, p.datagram});
    }
    void reject_peer(std::string_view detail) {
        if (drop) return;
        drop = runnable = true;
        note(events::ProtocolError{detail});
    }
    void offline(std::string_view why, bool retry = true) {
        peer = 0;
        hello = {};
        hello_until = never;
        identity.reset();
        wire.reset(); // Cancels only this transport's stable reactor tokens.
        for (auto &s : sessions) if (s) {
            if (!s->wanted || !s->committed) s.reset();
            else { s->lane = {}; s->retry = Time::min(); }
        }
        for (auto &s : watches) if (s) {
            if (!s->committed) s.reset();
            else { s->lane = {}; s->retry = Time::min(); }
        }
        for (auto &t : tools) if (t) {
            note(events::ToolLost{t->stream, t->preface, why});
            t.reset();
        }
        for (auto &p : probes) if (p) probe_timeout(p);
        while (!pending.empty()) lost_request(remove(pending.cend() - 1), why);
        connect_at = never;
        if (config.reconnect && retry) {
            const auto base = std::min(4000u, 100u << std::min(failures, 6u));
            const auto jitter = nonce().front() * base / 1024u;
            connect_at = Clock::now() + std::chrono::milliseconds(base + jitter);
            failures = std::min(failures + 1, 7u);
        }
        drop = false;
        note(events::Offline{why});
    }
    void dial() {
        connect_at = never;
        Wire::Config native;
        native.active_associations = native.draining_associations = 1;
        native.datagrams = config.datagrams;
        wire.emplace(reactor, false, native);
        std::string error;
        if (!wire->connect(config.host.c_str(), config.port, config.ca_file.c_str(), error)) offline(error);
    }
    void pair(Wire::Peer assigned) {
        peer = assigned;
        const auto capabilities = config.datagrams && wire->datagrams(peer) ? w::cap_datagram : 0;
        std::array<w::Primitive, w::max_primitives> primitives;
        for (unsigned i = 0; i < config.primitives.size(); ++i)
            primitives[i] = {config.primitives[i].action(), config.primitives[i].version()};
        w::Digest exporter;
        w::Statement statement;
        w::Signature proof;
        if (!wire->exporter(peer, config.binding, exporter) || !w::sign(*key,
            w::pairing_statement({exporter, config.binding, config.binding_version, config.roles,
                                  config.instance_id, capabilities, std::span(primitives.data(), config.primitives.size())},
                                 statement), proof)) {
            offline("invalid RELMOOR pairing configuration", false);
            return;
        }
        if (RAND_bytes(reinterpret_cast<unsigned char *>(&probe_nonce), sizeof probe_nonce) != 1) {
            offline("cannot generate RELMOOR probe seed", false);
            return;
        }
        Request r;
        hello = nonce();
        request_id(r, hello);
        auto &h = *r.mutable_hello();
        h.set_binding_id(config.binding.data(), config.binding.size());
        h.set_binding_version(config.binding_version);
        h.set_roles(config.roles);
        h.set_instance_id(config.instance_id.data(), config.instance_id.size());
        h.set_capabilities(capabilities);
        h.set_pairing_proof(proof.data(), proof.size());
        for (const auto &p : config.primitives) *h.add_primitives() = p;
        if (!wire->send(peer, r)) offline("cannot queue RELMOOR Hello", false);
        else {
            hello_until = Clock::now() + bind_timeout;
            runnable = true;
        }
    }
    Pending request(const Request &r, Time now) const {
        return {.id = id(r.request_id()), .expected = validation::response_to(r.body_case()),
                .until = now + config.request_timeout, .mutating = mutation(r.body_case())};
    }
    std::optional<StreamId> send(const Request &r, Pending p, std::optional<StreamId> stream = {}) {
        if (pending.size() == correlations) return {};
        const auto sent = wire->send(peer, r, stream);
        if (!sent) return {};
        p.stream = sent->stream;
        pending.push_back(p);
        runnable = true;
        return sent->stream;
    }
    Submit ping(const Id &rid, Time now) {
        const auto slot = vacant(probes);
        if (slot == probes.end() || probe_nonce == UINT64_MAX) return Submit::pressure;
        const bool datagram = config.datagram_ping && (identity->capabilities() & w::cap_datagram);
        const auto next = probe_nonce + 1;
        if (!wire->send_probe(peer, next, datagram)) return Submit::pressure;
        probe_nonce = next;
        slot->emplace(Probe{rid, next, now + config.request_timeout, datagram});
        runnable = true;
        return Submit::queued;
    }
    Submit submit(const Request &r) {
        if (!identity || drop) return Submit::not_ready;
        const auto rid = id(r.request_id());
        if (!validation::request_fields(r) || r.has_hello() || used(rid) ||
            (!(identity->roles() & Wire::client) && !r.has_ping() && !r.has_server_status())) return Submit::invalid;
        const auto now = Clock::now();
        if (r.has_ping()) return ping(rid, now);
        const auto lane = w::request_lane(r);
        const auto *child = w::request_child(r);
        if (!lane || !child) return Submit::invalid;
        auto limit = static_cast<std::size_t>(identity->limits().max_frame_bytes());
        if (*lane == StreamKind::control) limit = std::min(limit, w::max_control_body);
        constexpr std::size_t typed_header = 1 + Id{}.size();
        if (limit < typed_header || child->ByteSizeLong() > limit - typed_header) return Submit::invalid;
        auto p = request(r, now);
        const auto incumbent = locate(sessions, [&](const Following &s) {
            return s.lane.bound() && s.initial == rid;
        });
        if (incumbent != sessions.end()) {
            auto &s = **incumbent;
            if (!s.wanted || r.body_case() != s.first || *lane != StreamKind::session) return Submit::invalid;
            p.kind = Operation::retry_session;
            p.slot = incumbent - sessions.begin();
            return send(r, p, s.lane.stream) ? Submit::queued : Submit::pressure;
        }
        if (r.has_attach_session() || (r.has_open_session() && r.open_session().attach())) {
            const auto wanted = r.has_attach_session() ? id(r.attach_session().session_id()) : Id{};
            const auto after = r.has_attach_session() ? r.attach_session().after_sequence() : 0;
            if (r.has_attach_session() && (wanted == Id{} || locate(sessions, [&](const Following &s) {
                    return s.session == wanted;
                }) != sessions.end())) return Submit::invalid; // One local cursor per session.
            if (!subscription_room()) return Submit::pressure;
            const auto free = vacant(sessions);
            p.kind = Operation::first_session;
            p.slot = free - sessions.begin();
            const auto stream = send(r, p);
            if (!stream) return Submit::pressure;
            auto &s = free->emplace(wanted, after);
            s.lane.stream = *stream;
            s.initial = rid;
            s.first = r.body_case();
            return Submit::queued;
        }
        if (r.has_watch_sessions()) {
            if (!subscription_room()) return Submit::pressure;
            const auto free = vacant(watches);
            p.kind = Operation::watch;
            p.slot = free - watches.begin();
            const auto stream = send(r, p);
            if (!stream) return Submit::pressure;
            free->emplace(Watching{.request = r, .lane = {.stream = *stream}});
            return Submit::queued;
        }
        if (r.has_detach_session() || r.has_cursor_ack()) {
            if (r.has_cursor_ack() && config.automatic_cursor_ack) return Submit::invalid;
            const auto aid = id(r.has_detach_session() ? r.detach_session().attachment_id() : r.cursor_ack().attachment_id());
            const auto sid = id(r.has_detach_session() ? r.detach_session().session_id() : r.cursor_ack().session_id());
            const auto found = locate(sessions, [&](const Following &s) {
                return s.wanted && s.lane.bound() && s.lane.remote == aid && s.session == sid;
            });
            if (found == sessions.end()) return Submit::invalid;
            auto &s = **found;
            if (r.has_cursor_ack() && r.cursor_ack().sequence() > s.cursor.delivered()) return Submit::invalid;
            if (r.has_detach_session()) {
                p.kind = Operation::detach;
                p.slot = found - sessions.begin();
            }
            if (!send(r, p, s.lane.stream)) return Submit::pressure;
            if (r.has_detach_session()) s.wanted = false;
            return Submit::queued;
        }
        return send(r, p) ? Submit::queued : Submit::pressure;
    }

    bool unwatch(StreamId sid) {
        if (!identity || drop || sid <= 0) return false;
        const auto watch = find_watch(sid);
        if (watch == watches.end()) return false;
        watch->reset(); // Local cancellation is final, even if this watch has not bound.
        std::erase_if(pending, [&](const Pending &p) { return p.stream == sid; });
        wire->reset(peer, sid, w::Code::stream_detached); // No-op after request FIN was sent.
        wire->stop(peer, sid, w::Code::stream_detached);
        runnable = true;
        return true;
    }
    void finish(StreamId sid) {
        if (!wire->finish(peer, sid)) wire->reset(peer, sid, w::Code::stream_detached);
        runnable = true;
    }
    void retire_lane(StreamId sid, std::string_view why) {
        const auto retry = Clock::now() + stream_retry;
        if (const auto found = find_session(sid); found != sessions.end()) {
            auto &s = **found;
            if (!s.wanted || !s.committed) found->reset();
            else {
                s.lane = {};
                s.retry = retry;
                note(events::Replaying{s.session, why});
            }
        }
        if (const auto watch = find_watch(sid); watch != watches.end()) {
            if (!(*watch)->committed) watch->reset();
            else { (*watch)->lane = {}; (*watch)->retry = retry; }
        }
        if (const auto found = find_tool(sid); found != tools.end()) {
            const auto p = (*found)->preface;
            found->reset();
            note(events::ToolLost{sid, p, why});
        }
        // Tool settlement is a Control expectation. It remains scoped to the
        // original attempt even after this native tool stream retires.
        for (;;) {
            const auto it = std::ranges::find(pending, sid, &Pending::stream);
            if (it == pending.end()) break;
            lost_request(remove(it), why);
        }
    }
    void abandon_lane(StreamId sid, std::string_view why) {
        if (sid <= 0) { reject_peer(why); return; }
        runnable |= wire->park(peer, sid);
        retire_lane(sid, why);
    }
    void reject_reply(StreamId sid, std::string_view why) {
        if (sid == 0) { reject_peer(why); return; }
        abandon_lane(sid, why);
        note(events::ProtocolError{why});
    }
    void reply(StreamId sid, const Reply &r) {
        const auto rid = id(r.request_id());
        if (!identity) {
            if (sid != 0 || !r.has_welcome() || rid != hello || id(r.welcome().instance_id()) != config.instance_id ||
                !wire->authorize(peer, r.welcome())) {
                reject_peer("unverified RELMOOR Welcome");
                return;
            }
            hello_until = never;
            identity = r.welcome();
            failures = 0;
            note(events::Ready{*identity});
            return;
        }
        const auto it = correlation(rid);
        const bool failed = r.has_failure();
        if (it == pending.end() || it->stream != sid || (!failed && r.body_case() != it->expected) ||
            (r.has_tool_settled() && !validation::attempt_matches(r.tool_settled().ref(), it->tool))) {
            reject_reply(sid, "misaddressed RELMOOR receipt");
            return;
        }
        const auto p = *it;
        // Keep an expired tool's exact settlement authoritative on this
        // association: UnknownReceipt reported uncertainty, not a failed join.
        if (p.until == never && p.kind != Operation::tool) { remove(it); return; }
        const bool retry = failed && r.failure().kind() != v2::Failure::CURSOR_EXPIRED &&
            (r.failure().kind() == v2::Failure::UNAVAILABLE || r.failure().retryable());
        const auto now = Clock::now();
        std::optional<events::SubscriptionPreface> bound;
        switch (p.kind) {
        case Operation::first_session:
        case Operation::retry_session: {
            auto &s = sessions[p.slot];
            const bool first = p.kind == Operation::first_session;
            const bool attaching = s->first == Request::kAttachSession;
            if (failed) {
                if (first) {
                    finish(sid);
                    if (p.internal && retry) { s->lane = {}; s->retry = now + stream_retry; }
                    else s.reset();
                }
                break;
            }
            const auto &m = r.session();
            const auto session = id(m.session_id()), remote = id(m.attachment_id());
            const bool has_attachment = !m.attachment_id().empty();
            const bool valid = session != Id{} && m.workspace_id() == identity->workspace_id() &&
                (s->session == Id{} || session == s->session) && m.after_sequence() == s->after &&
                s->after <= m.latest_sequence() && (!has_attachment || remote != Id{}) &&
                (first ? !attaching || has_attachment : remote == s->lane.remote);
            if (!valid || (first && has_attachment && locate(sessions, [&](const Following &other) {
                    return &other != &*s && (other.session == session || other.lane.remote == remote);
                }) != sessions.end())) {
                reject_reply(sid, "invalid Session reply for this lane");
                return;
            }
            if (!first) break; // Exact retry; do not bind again or reset the cursor/ACK state.
            if (!has_attachment) {
                finish(sid); // A replayed Open may return its original session headless.
                s.reset();
                break;
            }
            s->session = session;
            s->lane.remote = remote;
            s->committed = true;
            s->preview_sequence = 0;
            s->ack.begin(s->after);
            s->ack_retry = Time::min();
            bound.emplace(events::SubscriptionPreface{StreamKind::session, session, remote, s->after});
            break;
        }
        case Operation::detach: {
            auto &s = sessions[p.slot];
            if (!failed && (id(r.detached().session_id()) != s->session ||
                            id(r.detached().attachment_id()) != s->lane.remote)) {
                reject_reply(sid, "invalid Detached reply for this lane");
                return;
            }
            if (failed) s->wanted = true;
            else { finish(sid); s.reset(); }
            break;
        }
        case Operation::watch: {
            auto &s = watches[p.slot];
            if (!failed) {
                const auto remote = id(r.watch_started().watch_id());
                if (remote == Id{} || locate(watches, [&](const Watching &other) {
                        return other.lane.remote == remote;
                    }) != watches.end()) {
                    reject_reply(sid, "invalid WatchStarted reply for this lane");
                    return;
                }
                s->lane.remote = remote;
                s->committed = true;
                bound.emplace(events::SubscriptionPreface{StreamKind::rpc, {}, s->lane.remote});
            } else if (p.internal && retry) { s->lane = {}; s->retry = now + stream_retry; }
            else s.reset();
            break;
        }
        case Operation::ack:
            if (failed || !sessions[p.slot]->ack.confirmed(p.sequence)) {
                remove(it);
                abandon_lane(sid, "cursor ACK rejected");
                return;
            }
            break;
        default:
            break;
        }
        remove(it); // Free the ID before any callback may submit an exact retry.
        if (r.has_tool_settled()) {
            const auto t = find_tool(p.tool_stream);
            const auto stream = t != tools.end() && !(*t)->parked ? std::optional{p.tool_stream} : std::nullopt;
            note(events::ToolSettled{rid, p.tool, stream});
        }
        if (!p.internal || (failed && !retry)) note(events::Receipt{rid, r});
        if (bound) {
            if (bound->kind == StreamKind::session)
                note(events::SessionBound{bound->session, bound->attachment_or_watch, sid, *bound});
            else if (const auto w = find_watch(sid); w != watches.end())
                note(events::Watching{id((*w)->request.request_id()), bound->attachment_or_watch, sid, *bound});
        }
    }
    void durable(StreamId sid, const v2::DurableEvent &m) {
        const auto f = find_session(sid);
        if (f == sessions.end() || !(*f)->lane.bound()) return;
        auto &s = **f;
        switch (s.cursor.accept(m)) {
        case Cursor::Result::next:
            if (s.execution != m.execution_id()) {
                s.execution = m.execution_id();
                s.final_epoch = 0;
                s.terminal = false;
            }
            if (m.has_assistant_message()) s.final_epoch = std::max(s.final_epoch, m.assistant_message().epoch());
            if (m.has_status()) {
                using Phase = v2::ExecutionStatus;
                const auto phase = m.status().phase();
                s.terminal |= phase == Phase::COMPLETED || phase == Phase::FAILED || phase == Phase::CANCELED;
            }
            note(events::Durable{s.session, s.lane.remote, sid, m});
            break;
        case Cursor::Result::duplicate:
            break;
        case Cursor::Result::gap:
            abandon_lane(sid, "noncontiguous replay");
            break;
        case Cursor::Result::conflict:
            s.wanted = false;
            reject_peer("contradictory durable replay");
            break;
        }
    }
    void preview(const Wire::Datagram &d) {
        if (d.peer != peer || !identity || !(identity->capabilities() & w::cap_datagram)) return;
        const auto p = w::read_preview(d.bytes);
        if (!p) return;
        const auto f = find_session(p->stream);
        if (f == sessions.end()) return;
        auto &s = **f;
        if (!s.wanted || !s.lane.bound() || p->as_of != s.cursor.delivered() || p->sequence <= s.preview_sequence ||
            (s.execution && (p->execution != s.execution || p->epoch <= s.final_epoch || s.terminal))) return;
        const bool gap = p->sequence - s.preview_sequence > 1;
        s.preview_sequence = p->sequence;
        note(events::Preview{s.session, s.lane.remote, p->stream,
             {p->execution, p->epoch, p->sequence, p->as_of, gap,
              p->fields.text, p->fields.call_id, p->fields.action}});
    }
    void pong(const Wire::Probe &p) {
        const auto entry = locate(probes, [&](const Probe &v) {
            return v.nonce == p.nonce && v.datagram == p.datagram;
        });
        if (entry == probes.end()) return;
        if (Clock::now() >= (*entry)->until) { probe_timeout(*entry); return; }
        const auto rid = (*entry)->id;
        entry->reset();
        note(events::Pong{rid, p.datagram});
    }
    void tool_open(const Wire::Notice &n, const v2::ServerToolRecord *dispatch) {
        if (!n.preface || n.preface->kind != StreamKind::tool || find_tool(n.stream) != tools.end() ||
            (dispatch ? (n.preface->mode != ToolMode::dispatch || !dispatch->has_dispatch()) :
                        n.preface->mode != ToolMode::reconcile)) {
            reject_peer("invalid RELMOOR tool opener");
            return;
        }
        const auto free = vacant(tools);
        if (free == tools.end()) { runnable |= wire->park(peer, n.stream); return; }
        auto &t = free->emplace(Tool{*n.preface, n.stream});
        note(events::ToolOpen{n.stream, t.preface});
        if (t.parked) return;
        t.ready = true;
        if (dispatch) note(events::ToolRecord{n.stream, t.preface, *dispatch});
        else note(events::ToolReady{n.stream, t.preface});
    }
    void consume(const Wire::Notice &n) {
        using K = Wire::Kind;
        if (n.kind == K::connected) { pair(n.peer); return; }
        if (n.kind == K::disconnected) {
            offline(n.reason ? n.reason : "RELMOOR connection closed", n.code != static_cast<std::uint64_t>(w::Code::auth_failed));
            return;
        }
        if (n.peer != peer || !peer) return;
        if (n.kind == K::record) {
            if (const auto *r = std::get_if<Reply>(&n.record)) reply(n.stream, *r);
            else if (const auto *m = std::get_if<v2::DurableEvent>(&n.record)) durable(n.stream, *m);
            else if (const auto *d = std::get_if<v2::SessionSummaryDelta>(&n.record)) {
                const auto watch = find_watch(n.stream);
                if (watch != watches.end() && (*watch)->lane.bound())
                    note(events::Summary{id((*watch)->request.request_id()), (*watch)->lane.remote, n.stream, *d});
            } else if (const auto *m = std::get_if<v2::ServerToolRecord>(&n.record)) tool_open(n, m);
            else if (const auto *c = std::get_if<v2::ToolCancel>(&n.record)) {
                const auto t = find_tool(n.stream);
                if (t != tools.end() && !(*t)->parked && validation::attempt_matches(c->ref(), (*t)->preface.attempt))
                    note(events::ToolCancel{attempt(c->ref()), n.stream});
            } else if (const auto *p = std::get_if<Wire::Probe>(&n.record)) pong(*p);
        } else if (n.kind == K::tool_ready) tool_open(n, nullptr);
        else if (n.stream > 0) {
            const std::string_view why = n.reason ? n.reason : "RELMOOR stream retired";
            if (n.kind == K::closed) retire_lane(n.stream, why);
            else if (n.kind == K::reset || n.kind == K::stopped) abandon_lane(n.stream, why);
            else if (n.kind == K::fin && (find_session(n.stream) != sessions.end() || find_watch(n.stream) != watches.end() ||
                        std::ranges::find(pending, n.stream, &Pending::stream) != pending.end()))
                abandon_lane(n.stream, why); // Normal terminal replies precede FIN and clear their lanes.
        } else if (n.stream == 0 && (n.kind == K::closed || n.kind == K::fin || n.kind == K::reset || n.kind == K::stopped))
            reject_peer("RELMOOR Control lane retired");
    }

    void expire(Time now) {
        for (auto &p : probes) if (p && p->until <= now) probe_timeout(p);
        for (;;) {
            const auto it = std::ranges::find_if(pending, [&](const Pending &p) { return p.until <= now; });
            if (it == pending.end()) break;
            constexpr auto why = "RELMOOR reply deadline expired";
            if (it->stream != 0) abandon_lane(it->stream, why);
            else {
                // Stream 0 is shared by independent traffic; retain the scope
                // until the exact result arrives or this association ends.
                const auto p = *it;
                pending[it - pending.cbegin()].until = never;
                if (p.kind == Operation::tool) abandon_lane(p.tool_stream, why);
                lost_request(p, why);
            }
        }
    }
    void maintain(Time now) {
        for (unsigned i = 0; i < sessions.size(); ++i) if (auto &s = sessions[i]; s && s->wanted) {
            const auto cursor = s->cursor.delivered();
            if (s->lane.stream < 0 && s->retry <= now) {
                Request r;
                const auto rid = request_id_for_retry();
                request_id(r, rid);
                auto *a = r.mutable_attach_session();
                a->set_session_id(s->session.data(), s->session.size());
                a->set_after_sequence(cursor);
                auto p = request(r, now);
                p.kind = Operation::first_session;
                p.slot = i;
                p.internal = true;
                if (const auto sid = send(r, p)) {
                    s->lane.stream = *sid;
                    s->initial = rid;
                    s->first = r.body_case();
                    s->after = cursor;
                    s->retry = never;
                } else s->retry = now + send_retry;
            } else if (config.automatic_cursor_ack && s->lane.bound() && s->ack_retry <= now && s->ack.due(cursor, now)) {
                Request r;
                request_id(r, request_id_for_retry());
                auto *a = r.mutable_cursor_ack();
                a->set_session_id(s->session.data(), s->session.size());
                a->set_attachment_id(s->lane.remote.data(), s->lane.remote.size());
                a->set_sequence(cursor);
                auto p = request(r, now);
                p.kind = Operation::ack;
                p.slot = i;
                p.sequence = cursor;
                p.internal = true;
                if (send(r, p, s->lane.stream)) s->ack.sent(cursor, now);
                else s->ack_retry = now + send_retry;
            }
        }
        for (unsigned i = 0; i < watches.size(); ++i) if (auto &s = watches[i]; s && s->lane.stream < 0 && s->retry <= now) {
            auto r = s->request; // Preserve the original local Watching/Summary correlation.
            request_id(r, request_id_for_retry());
            auto p = request(r, now);
            p.kind = Operation::watch;
            p.slot = i;
            p.internal = true;
            if (const auto sid = send(r, p)) { s->lane.stream = *sid; s->retry = never; }
            else s->retry = now + send_retry;
        }
    }
    void pump() {
        runnable = false;
        if (!wire && connect_at <= Clock::now()) dial();
        if (!wire) return;
        runnable |= reactor.reap(&*wire, [](void *opaque, const harness::Reactor::Completion &c) { static_cast<Wire *>(opaque)->complete(c); });
        wire->pump(harness::monotonic_now());
        for (unsigned n = 0; n < correlations && wire && !drop; ++n) {
            auto notice = wire->take();
            if (!notice) break;
            consume(*notice);
            if (n + 1 == correlations) runnable = true;
        }
        for (unsigned n = 0; n < correlations && wire && !drop; ++n) {
            const auto datagram = wire->take_datagram();
            if (!datagram) break;
            preview(*datagram);
            if (n + 1 == correlations) runnable = true;
        }
        const auto now = Clock::now();
        if (drop) offline("RELMOOR protocol fault");
        else if (hello_until <= now) offline("RELMOOR Welcome deadline expired");
        if (wire) {
            if (identity) { expire(now); maintain(now); }
            wire->pump(harness::monotonic_now());
        }
        if (reactor.flush()) runnable = true;
        if (reactor.failure()) throw std::runtime_error(reactor.failed_operation());
    }
    std::optional<Time> deadline() const noexcept {
        if (runnable) return Clock::now();
        auto next = std::min(connect_at, hello_until);
        if (wire) next = std::min(next, transport_deadline(wire->expiry(), Clock::now()));
        for (const auto &p : pending) next = std::min(next, p.until);
        for (const auto &p : probes) if (p) next = std::min(next, p->until);
        if (identity) {
            for (const auto &s : sessions) if (s && s->wanted) {
                next = std::min(next, s->retry);
                if (config.automatic_cursor_ack && s->lane.bound()) if (const auto ack = s->ack.deadline())
                    next = std::min(next, std::max(*ack, s->ack_retry));
            }
            for (const auto &s : watches) if (s) next = std::min(next, s->retry);
        }
        return next == never ? std::nullopt : std::optional{next};
    }
    Submit send_tool(StreamId sid, const v2::RunnerToolRecord &r, bool fin) {
        if (!identity || drop) return Submit::not_ready;
        const auto t = find_tool(sid);
        if (t == tools.end() || (*t)->parked) return Submit::invalid;
        if (!(*t)->ready) return Submit::pressure;
        const bool proof = validation::expects_settlement(r);
        const auto rid = proof ? id(r.completion().request_id()) : Id{};
        if (proof && (rid == Id{} || used(rid))) return Submit::invalid;
        switch (wire->send_runner(peer, sid, r, fin, pending.size() < correlations)) {
        case Wire::RunnerSend::invalid: return Submit::invalid;
        case Wire::RunnerSend::pressure: return Submit::pressure;
        case Wire::RunnerSend::queued: break;
        }
        if (proof) pending.push_back({.id = rid, .expected = Reply::kToolSettled,
            .until = Clock::now() + config.request_timeout, .kind = Operation::tool, .stream = 0,
            .tool_stream = sid, .mutating = true, .tool = (*t)->preface.attempt});
        runnable = true;
        return Submit::queued;
    }
    Submit send_tool_chunk(StreamId sid, const RunnerChunk &chunk) {
        if (!identity || drop) return Submit::not_ready;
        const auto t = find_tool(sid);
        if (t == tools.end() || (*t)->parked ||
            (chunk.channel != v2::STDOUT && chunk.channel != v2::STDERR)) return Submit::invalid;
        if (!(*t)->ready) return Submit::pressure;
        const w::RawToolChunk raw{chunk.sequence, static_cast<std::uint8_t>(chunk.channel),
                                 {reinterpret_cast<const char *>(chunk.bytes.data()), chunk.bytes.size()}};
        switch (wire->send_runner_chunk(peer, sid, raw)) {
        case Wire::RunnerSend::invalid: return Submit::invalid;
        case Wire::RunnerSend::pressure: return Submit::pressure;
        case Wire::RunnerSend::queued: runnable = true; return Submit::queued;
        }
        std::unreachable();
    }
    bool park_tool(StreamId sid) {
        if (!identity || drop) return false;
        const auto t = find_tool(sid);
        if (t == tools.end() || (*t)->parked || !wire->park(peer, sid)) return false;
        (*t)->parked = true;
        runnable = true;
        return true;
    }
};

Backend::Backend(Config c, EVP_PKEY &k, Callback cb, void *ctx) : state_(std::make_unique<State>(std::move(c), k, cb, ctx)) {}
Backend::~Backend() = default;
int Backend::event_fd() const noexcept { return state_->reactor.event_fd(); }
std::optional<Clock::time_point> Backend::deadline() const noexcept { return state_->deadline(); }
const v2::Welcome *Backend::welcome() const noexcept { return state_->identity ? &*state_->identity : nullptr; }
void Backend::pump() { state_->pump(); }
Submit Backend::submit(const v2::ControlRequest &r) { return state_->submit(r); }
bool Backend::unwatch(StreamId sid) { return state_->unwatch(sid); }
Submit Backend::send_tool(StreamId sid, const v2::RunnerToolRecord &r, bool fin) { return state_->send_tool(sid, r, fin); }
Submit Backend::send_tool_chunk(StreamId sid, const RunnerChunk &chunk) { return state_->send_tool_chunk(sid, chunk); }
bool Backend::park_tool(StreamId sid) { return state_->park_tool(sid); }
} // namespace relmoor
