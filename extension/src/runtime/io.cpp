#include "runtime/endpoint.hpp"
#include "wire/validation.hpp"
#include "runtime/io.hpp"

#include <openssl/rand.h>
#include <algorithm>
#include <limits>
#include <utility>
#include <type_traits>

namespace harness::wire {
namespace {
constexpr MonoTime never = std::numeric_limits<MonoTime>::max();
constexpr unsigned turn_work = 64;

std::optional<Id> random_id() noexcept
{
    Id id;
    if (RAND_bytes(id.data(), static_cast<int>(id.size())) != 1 || id == Id{}) return {};
    return id;
}

relmoor::wire::ControlReply addressed(std::string_view id)
{
    relmoor::wire::ControlReply reply;
    reply.set_request_id(id.data(), id.size());
    return reply;
}
} // namespace

Io::Io(Reactor &reactor, const HarnessIdentityLimits &limits, IoWork work, std::uint64_t capabilities,
       PgBumpResource &arena)
    : arena_(arena), wire_memory_(arena, "harness QUIC transport"),
      peer_memory_(arena, "harness wire application peers"),
      control_slots_(&arena), completion_slots_(&arena),
      wire_(reactor, true, QuicSession::Config{.active_associations = limits.active_associations,
                                          .draining_associations = limits.draining_associations,
                                          .memory = &wire_memory_,
                                          .parser = {this,
                                              [](void *context, std::string_view body) {
                                                  return static_cast<Io *>(context)->parse_control(body);
                                              },
                                              [](void *context, std::string_view body) {
                                                  return static_cast<Io *>(context)->parse_completion(body);
                                              }}}),
      limits_(limits), work_(work), capabilities_(capabilities),
      attachments_(limits.attachments, limits.active_associations, arena),
      peers_(&arena), command_scratch_(arena.buffer<char>(max_body))
{
    peers_.reserve(limits.active_associations);
    for (unsigned i = 0; i < limits.active_associations; ++i) peers_.emplace_back(peer_memory_);
}

bool Io::listen(std::string_view address, std::uint16_t port, const char *cert, const char *key, std::string &error)
{
    return wire_.listen(address, port, cert, key, error);
}

const Io::Peer *Io::peer(std::uint64_t id) const noexcept
{
    if (!id) return nullptr;
    const auto slot = std::ranges::find(peers_, id, &Peer::id);
    return slot == peers_.end() ? nullptr : &*slot;
}

Io::Peer *Io::peer(std::uint64_t id) noexcept { return const_cast<Peer *>(std::as_const(*this).peer(id)); }

void Io::retire_peer(Peer &p) noexcept
{
    if (!p.id) return;
    work_.disconnect(work_.context, p.id, p.authority.generation);
    attachments_.disconnect(p.id, [&](AttachmentAddress address) noexcept {
        work_.closed(work_.context, address);
    });
    p.replies.clear();
    p.watches.clear();
    p.tools.clear();
    p.authority = {};
    p.suspended = false;
    p.pending.clear();
    p.reply_cursor = 0;
    p.instance = {};
    p.id = 0;
}

bool Io::healthy(Peer &p)
{
    const auto status = refresh_authority(generation_, p.authority);
    if (status == BindingStatus::revoked) {
        wire_.close(p.id, Code::auth_failed);
        retire_peer(p);
        return false;
    }
    const bool suspend = status != BindingStatus::current;
    if (p.suspended != suspend) {
        p.suspended = suspend;
        wire_.suspend(p.id, suspend);
    }
    return !suspend;
}

void Io::connected(std::uint64_t id, const relmoor::wire::ControlRequest &request)
{
    const auto binding = parse_id(request.hello().binding_id());
    const auto instance = parse_id(request.hello().instance_id());
    Digest exporter;
    PeerAuthority auth{};
    if (!db_ready_ || !binding || !instance || !wire_.exporter(id, *binding, exporter)) {
        wire_.close(id, Code::auth_failed);
        return;
    }
    const auto supported = wire_.datagrams(id) ? capabilities_ : capabilities_ & ~cap_datagram;
    if (!authorize_hello(generation_, request.hello(), exporter, limits_, supported, auth,
                         *welcome_reply_.mutable_welcome())) {
        wire_.close(id, Code::auth_failed);
        return;
    }
    const bool runner = (auth.binding.role_mask & HARNESS_ROLE_RUNNER) != 0;
    auto same = std::ranges::find_if(peers_, [&](const Peer &p) {
        return p.id && copy_id(p.authority.binding.binding_id) == *binding &&
            runner == bool(p.authority.binding.role_mask & HARNESS_ROLE_RUNNER) &&
            (runner || p.instance == *instance);
    });
    auto slot = same == peers_.end() ? std::ranges::find(peers_, 0, &Peer::id) : same;
    if (slot == peers_.end()) {
        wire_.close(id, Code::auth_failed);
        return;
    }
    if (slot->id) {
        wire_.close(slot->id, Code::superseded);
        retire_peer(*slot);
    }
    if (!attachments_.connect(id)) {
        wire_.close(id, Code::auth_failed);
        return;
    }
    slot->id = id;
    slot->instance = *instance;
    slot->authority = auth;
    if (!work_.connect(work_.context, id, auth) || !harness_identity_current(generation_, auth.stamp)) {
        wire_.close(id, Code::auth_failed);
        retire_peer(*slot);
        return;
    }
    welcome_reply_.set_request_id(request.request_id());
    if (!wire_.authorize(id, welcome_reply_)) {
        wire_.close(id, Code::auth_failed);
        retire_peer(*slot);
    }
}

QuicSession::ParsedControl Io::parse_control(std::string_view body)
{
    if (!free_controls_) {
        free_controls_ = &control_slots_.emplace_back(*this, arena_);
    }
    auto *slot = free_controls_;
    const auto *parsed = slot->message.parse(body);
    if (!parsed) return {nullptr, QuicSession::ControlLease{}};
    free_controls_ = slot->next;
    return {parsed, {slot, [](void *raw) noexcept {
        auto &control = *static_cast<ControlSlot *>(raw);
        control.next = control.io.free_controls_;
        control.io.free_controls_ = &control;
    }}};
}

QuicSession::ParsedCompletion Io::parse_completion(std::string_view child)
{
    if (!free_completions_) free_completions_ = &completion_slots_.emplace_back(*this, arena_);
    auto *slot = free_completions_;
    const auto *parsed = slot->message.parse(child);
    if (!parsed) return {nullptr, QuicSession::ControlLease{}};
    free_completions_ = slot->next;
    return {parsed, {slot, [](void *raw) noexcept {
        auto &completion = *static_cast<CompletionSlot *>(raw);
        completion.next = completion.io.free_completions_;
        completion.io.free_completions_ = &completion;
    }}};
}

bool Io::can_take(const QuicSession::Notice &notice) noexcept
{
    if (notice.kind != QuicSession::Kind::record) return true;
    if (const auto *probe = std::get_if<QuicSession::Probe>(&notice.record))
        return probe->datagram || wire_.control_room(notice.peer, 13);
    const auto *input = std::get_if<QuicSession::ServerIngress>(&notice.record);
    if (input && input->control == Request::kHello) return true;
    const auto *p = peer(notice.peer);
    if (!p || p->suspended || !harness_identity_current(generation_, p->authority.stamp)) return false;
    if (input && input->control == Request::kServerStatus) return wire_.control_room(notice.peer, 128);
    const bool control = input && input->control != Request::BODY_NOT_SET;
    if ((control || (input && input->settlement)) && p->pending.size() + p->replies.size() >= control_limit)
        return false;
    const auto bytes = !input ? 1 : input->completion ? 1 + input->completion->ByteSizeLong() : input->body.size();
    return work_.room(work_.context, notice.peer, bytes, control);
}

template<class T>
Io::ReplyDisposition Io::queue_reply(std::uint64_t id, std::uint64_t generation, T &&message, std::optional<AttachmentAddress> scope, bool replayed)
{
    auto *p = peer(id);
    if (!p || generation != p->authority.generation) return ReplyDisposition::consumed;
    using Type = std::remove_cvref_t<T>;
    constexpr bool proto = std::is_same_v<Type, relmoor::wire::ControlReply>;
    constexpr bool settled = std::is_same_v<Type, ToolReply>;
    const auto request = [&]() -> Id {
        if constexpr (proto) return parse_id(message.request_id()).value_or(Id{});
        else return message.request;
    }();
    const auto pending = std::ranges::find(p->pending, request, &Pending::request);
    const auto unwatch = [&] {
        if constexpr (proto)
            if (message.has_watch_started())
                if (const auto watch = parse_id(message.watch_started().watch_id())) work_.unwatch(work_.context, id, *watch);
    };
    if (pending == p->pending.end()) {
        unwatch();
        return ReplyDisposition::consumed;
    }
    if constexpr (settled) {
        if (!pending->attempt || *pending->attempt != message.attempt) return ReplyDisposition::consumed;
    } else if (pending->attempt) return ReplyDisposition::consumed;
    if (pending->dropped) {
        unwatch();
        p->pending.erase(pending);
        return ReplyDisposition::consumed;
    }
    if (p->replies.size() >= control_limit) return ReplyDisposition::defer;
    p->replies.push_back({std::forward<T>(message), request, pending->stream, pending->kind, scope, replayed,
                          pending->stream != 0 && pending->kind != Request::kCursorAck});
    p->pending.erase(pending);
    return ReplyDisposition::consumed;
}

Io::ReplyDisposition Io::reply(std::uint64_t id, std::uint64_t generation, relmoor::wire::ControlReply &&reply,
               std::optional<AttachmentAddress> scope, bool replayed)
{
    return queue_reply(id, generation, std::move(reply), scope, replayed);
}

Io::ReplyDisposition Io::reply(std::uint64_t id, std::uint64_t generation, CursorAckReply ack)
{
    return queue_reply(id, generation, ack);
}

Io::ReplyDisposition Io::reply(std::uint64_t id, std::uint64_t generation, ToolReply tool)
{
    return queue_reply(id, generation, tool);
}

Io::ReplyDisposition Io::reply(std::uint64_t id, std::uint64_t generation, SessionCommandReply result,
               std::optional<AttachmentAddress> scope, bool replayed)
{
    return queue_reply(id, generation, result, scope, replayed);
}

void Io::control(Peer &p, StreamId stream, const Request &message, std::string_view body)
{
    const auto id = parse_id(message.request_id());
    if (!id) { wire_.close(p.id, Code::protocol_error); return; }
    if (message.has_server_status()) {
        status_reply_.set_request_id(message.request_id());
        auto *status = status_reply_.mutable_server_status();
        status->set_package_version(RELMOOR_MODULE_VERSION);
        status->set_db_ready(db_ready_);
        status->set_active_associations(std::ranges::count_if(peers_, [](const Peer &a) { return a.id != 0; }));
        status->set_active_attachments(attachments_.in_use());
        std::size_t tools = 0;
        for (const auto &other : peers_) tools += other.tools.size();
        status->set_active_tool_exchanges(tools);
        status->set_backpressured(!work_.room(work_.context, p.id, 1, true));
        if (!wire_.send(p.id, stream, status_reply_)) wire_.close(p.id, Code::protocol_error);
        return;
    }

    const auto kind = message.body_case();
    const auto first_session = message.has_attach_session() || (message.has_open_session() && message.open_session().attach());
    const bool incumbent = attachments_.has_bound_stream(p.id, stream);
    const auto fail = [&](relmoor::wire::Failure::Kind kind, std::string_view detail) {
        p.replies.push_back({failure(*id, kind, detail), *id, stream, message.body_case(), {}, false, stream != 0 && !incumbent});
    };
    if (!(p.authority.binding.role_mask & HARNESS_ROLE_CLIENT)) {
        fail(relmoor::wire::Failure::FORBIDDEN, "Binding has no CLIENT role.");
        return;
    }
    const auto in_flight = std::ranges::find(p.pending, *id, &Pending::request);
    const auto queued = std::ranges::find(p.replies, *id, &Reply::request);
    if ((in_flight != p.pending.end() && (!first_session || in_flight->stream != stream || in_flight->dropped)) ||
        (queued != p.replies.end() && (!first_session || queued->stream != stream))) {
        fail(relmoor::wire::Failure::CONFLICT, "Request is already in flight on this association.");
        return;
    }
    ControlWork cmd{.peer = p.id, .attachment = {}, .request = message, .body = body};
    if (message.has_detach_session() || message.has_cursor_ack()) {
        const auto session = parse_id(message.has_detach_session() ? message.detach_session().session_id() :
                                                                    message.cursor_ack().session_id());
        const auto attachment = parse_id(message.has_detach_session() ? message.detach_session().attachment_id() :
                                                                       message.cursor_ack().attachment_id());
        if (!session || !attachment) { fail(relmoor::wire::Failure::INVALID, "Invalid attachment coordinates."); return; }
        if (message.has_detach_session()) {
            const auto detached = attachments_.detach_stream(p.id, *session, *attachment, stream);
            if (!detached) {
                fail(relmoor::wire::Failure::CONFLICT, "Attachment is not active on this association.");
                return;
            }
            work_.detach(work_.context, *detached);
            auto result = addressed(message.request_id());
            *result.mutable_detached()->mutable_session_id() = message.detach_session().session_id();
            *result.mutable_detached()->mutable_attachment_id() = message.detach_session().attachment_id();
            p.replies.push_back({std::move(result), *id, stream, kind, {}, false, true});
            return;
        }
        const auto cursor = attachments_.validate_cursor(p.id, *session, *attachment, stream,
                                                         message.cursor_ack().sequence());
        if (!cursor) {
            fail(relmoor::wire::Failure::CONFLICT, "Cursor exceeds contiguous delivery or names a retired attachment.");
            return;
        }
        cmd.attachment = cursor->first;
        cmd.attachment_id = *attachment;
        cmd.sent_through = cursor->second;
    } else if (first_session) {
        const auto digest = semantic_digest(message, command_scratch_);
        if (!digest) { fail(relmoor::wire::Failure::INVALID, "Invalid attachment command."); return; }
        const auto r = attachments_.retry(p.id, *id, *digest);
        if (std::holds_alternative<Book::PendingRetry>(r)) return;
        if (const auto *cached = std::get_if<Book::AttachedRetry>(&r)) {
            const bool headless = cached->stream != stream;
            if (headless && message.has_attach_session()) {
                fail(relmoor::wire::Failure::CONFLICT, "Attachment is already bound to a different stream.");
                return;
            }
            auto reply = cached->reply;
            if (headless) reply.attachment = {};
            p.replies.push_back({reply, *id, stream, kind, {}, false, headless});
            return;
        }
        if (std::holds_alternative<Book::Detached>(r)) {
            fail(relmoor::wire::Failure::CONFLICT, "Attachment already detached.");
            return;
        }
        if (std::holds_alternative<Book::Changed>(r)) {
            fail(relmoor::wire::Failure::CONFLICT, "Correlation key reused with different parameters.");
            return;
        }
        if (std::holds_alternative<Book::Unavailable>(r)) {
            fail(relmoor::wire::Failure::UNAVAILABLE, "Attachment capacity exhausted.");
            return;
        }
        const auto attachment = random_id();
        const auto reserved = attachment ? attachments_.reserve(generation_, p.id, *id, *digest, stream) : std::nullopt;
        if (!reserved) {
            fail(relmoor::wire::Failure::UNAVAILABLE, "No attachment slots.");
            return;
        }
        cmd.attachment = reserved;
        cmd.attachment_id = *attachment;
    }
    p.pending.push_back({*id, stream, kind});
    if (!work_.control(work_.context, cmd)) {
        p.pending.pop_back();
        if (cmd.attachment && !message.has_cursor_ack() && attachments_.close(*cmd.attachment, false).close_escrow)
            work_.closed(work_.context, *cmd.attachment);
        fail(relmoor::wire::Failure::UNAVAILABLE, "Database ingress is backpressured.");
        return;
    }
}

void Io::retire_attachment(AttachmentAddress address, bool terminal)
{
    apply_close(address, attachments_.close(address, terminal));
}

void Io::apply_close(AttachmentAddress address, Book::CloseEffect effect)
{
    if (effect.detach_escrow) work_.detach(work_.context, address);
    if (effect.close_escrow) work_.closed(work_.context, address);
    if (effect.park_stream) wire_.park(address.association, effect.stream, Code::stream_detached);
}

void Io::consume(QuicSession::Notice &&notice)
{
    auto *p = peer(notice.peer);
    if (notice.kind == QuicSession::Kind::disconnected) { if (p) retire_peer(*p); return; }
    if (notice.kind == QuicSession::Kind::record) {
        const auto *input = std::get_if<QuicSession::ServerIngress>(&notice.record);
        if (input && input->control == Request::kHello) {
            if (p) wire_.close(p->id, Code::auth_failed);
            else connected(notice.peer, *input->request);
            return;
        }
        if (!p) return;
        if (const auto *probe = std::get_if<QuicSession::Probe>(&notice.record)) {
            if (healthy(*p)) wire_.send_probe(p->id, probe->nonce, probe->datagram);
            return;
        }
        if (!healthy(*p)) {
            if (p->id && input && input->settlement) close_peer(p->id);
            else if (p->id && notice.stream) wire_.park(p->id, notice.stream);
            return;
        }
        if (input && input->request) {
            control(*p, notice.stream, *input->request, input->body);
            return;
        }
        const auto t = std::ranges::find(p->tools, notice.stream, &Tool::stream);
        const bool settlement = input && input->settlement.has_value();
        if (t == p->tools.end() || t->parked || !notice.preface || notice.preface->attempt != t->ref) {
            if (settlement) wire_.close(p->id, Code::protocol_error);
            return;
        }
        ToolWork::Input record;
        if (input && input->completion) record = input->completion.get();
        else if (input) {
            const auto chunk = read_raw_chunk(std::span<const char>(input->body), max_chunk);
            if (!chunk) throw std::runtime_error("Invalid retained runner chunk");
            record = *chunk;
        } else if (!std::holds_alternative<std::monostate>(notice.record)) {
            throw std::runtime_error("Invalid retained runner receipt");
        }
        if (work_.tool(work_.context, {p->id, t->stream, t->ref, record})) {
            if (settlement) p->pending.push_back({*input->settlement, 0, Request::BODY_NOT_SET, t->ref});
        } else {
            if (settlement) {
                wire_.close(p->id, Code::protocol_error);
                return;
            }
            // Lost local ingress after take never means no effect.
            t->parked = true;
            work_.parked(work_.context, p->id, t->ref);
            wire_.park(p->id, t->stream);
        }
        return;
    }
    if (!p || notice.stream < 0) return;
    const bool closed = notice.kind == QuicSession::Kind::closed;
    if (closed || notice.kind == QuicSession::Kind::stopped || notice.kind == QuicSession::Kind::reset)
        terminal(*p, notice.stream, closed);
}

void Io::terminal(Peer &p, StreamId stream, bool closed)
{
    bool retire_stream = false;
    for (auto &pending : p.pending)
        if (pending.stream == stream && !pending.dropped) pending.dropped = retire_stream = true;
    retire_stream |= std::erase_if(p.replies, [&](const Reply &item) {
        if (item.stream != stream) return false;
        if (const auto *message = std::get_if<relmoor::wire::ControlReply>(&item.message); message && message->has_watch_started())
            if (const auto id = parse_id(message->watch_started().watch_id())) work_.unwatch(work_.context, p.id, *id);
        return true;
    }) != 0;
    if (const auto address = attachments_.find_stream(p.id, stream)) {
        retire_attachment(*address, closed);
        return;
    }
    auto watch = std::ranges::find(p.watches, stream, &Watch::stream);
    if (watch != p.watches.end()) {
        work_.unwatch(work_.context, p.id, watch->id);
        p.watches.erase(watch);
        retire_stream = true;
    }
    auto tool = std::ranges::find(p.tools, stream, &Tool::stream);
    if (tool != p.tools.end()) {
        if (!tool->parked) {
            work_.parked(work_.context, p.id, tool->ref);
            tool->parked = true;
        }
        if (closed) p.tools.erase(tool);
        else retire_stream = true;
    }
    if (!closed && retire_stream) wire_.park(p.id, stream);
}

bool Io::flush(Peer &p)
{
    if (!healthy(p)) return false;
    bool progress = false;
    auto candidates = p.replies.size();
    while (candidates-- && !p.replies.empty()) {
        const auto index = p.reply_cursor % p.replies.size();
        auto it = p.replies.begin() + static_cast<std::ptrdiff_t>(index);
        auto &item = *it;
        if (std::find_if(p.replies.begin(), it, [&](const Reply &head) { return head.stream == item.stream; }) != it) {
            p.reply_cursor = index + 1;
            continue;
        }
        auto *session_reply = std::get_if<SessionCommandReply>(&item.message);
        const auto *cursor_reply = std::get_if<CursorAckReply>(&item.message);
        const auto *tool_reply = std::get_if<ToolReply>(&item.message);
        auto &message = session_reply ? command_replies_.make(*session_reply) :
                        cursor_reply ? command_replies_.make(*cursor_reply) :
                        tool_reply ? command_replies_.make(*tool_reply) :
                        std::get<relmoor::wire::ControlReply>(item.message);
        if (item.attachment && !attachments_.can_publish(*item.attachment, item.stream)) {
            p.replies.erase(it);
            p.reply_cursor = index;
            progress = true;
            continue;
        }
        const bool binds = item.attachment && message.has_session() && !item.replayed_open;
        const auto &watch_id = message.has_watch_started() ? message.watch_started().watch_id() : std::string_view{};
        const auto watch = watch_id.empty() ? std::optional<Id>{} : parse_id(watch_id);
        if (message.has_watch_started() && !watch) { wire_.close(p.id, Code::protocol_error); return progress; }
        if (item.attachment && !binds && message.has_session()) message.mutable_session()->clear_attachment_id();
        const auto end = wire_.send(p.id, item.stream, message, item.finish && !binds && !watch);
        if (!end) { p.reply_cursor = index + 1; continue; }
        if (binds) {
            const auto &s = message.session();
            const auto session = parse_id(s.session_id()), attachment = parse_id(s.attachment_id());
            if (!session_reply || !session || !attachment ||
                !attachments_.publish(*item.attachment, *session, *attachment, s.after_sequence(), *end, now_, *session_reply)) {
                wire_.close(p.id, Code::protocol_error);
                return progress;
            }
        } else if (item.attachment) {
            if (attachments_.close(*item.attachment, false).close_escrow)
                work_.closed(work_.context, *item.attachment);
        } else if (watch) {
            p.watches.push_back({*watch, item.stream});
        }
        p.replies.erase(it);
        p.reply_cursor = index;
        progress = true;
    }
    for (auto &tool : p.tools)
        if (tool.cancel_pending && cancel(p.id, tool.ref)) {
            tool.cancel_pending = false;
            progress = true;
        }
    return progress;
}

void Io::update_attachments()
{
    attachments_.sweep_provisional(now_, [&](std::uint64_t association, StreamId stream) noexcept {
        return wire_.acknowledged(association, stream);
    }, [&](AttachmentAddress address, Book::CloseEffect effect) {
        apply_close(address, effect);
    });
}

bool Io::pump(MonoTime now, std::uint64_t generation, bool ready)
{
    now_ = now;
    generation_ = generation;
    db_ready_ = ready;
    bool more = false;
    for (auto &p : peers_) if (p.id) {
        more |= flush(p);
        WorkerCall::check();
    }
    update_attachments();
    WorkerCall::check();
    wire_.pump(now);
    for (unsigned i = 0; i < turn_work; ++i) {
        auto notice = wire_.take_if([](void *ctx, const QuicSession::Notice &n) {
            return static_cast<Io *>(ctx)->can_take(n);
        }, this);
        WorkerCall::check();
        if (!notice) break;
        consume(std::move(*notice));
        WorkerCall::check();
        more = true;
    }
    for (auto &p : peers_) if (p.id) {
        more |= flush(p);
        WorkerCall::check();
    }
    wire_.pump(now);
    WorkerCall::check();
    return more;
}

std::optional<MonoTime> Io::expiry() const noexcept
{
    const auto deadline = std::min(wire_.expiry().value_or(never), attachments_.next_deadline().value_or(never));
    return deadline == never ? std::nullopt : std::optional{deadline};
}

bool Io::durable(AttachmentAddress address, std::uint64_t sequence, std::size_t bytes,
                 QuicSession::SessionBodyWriter write, const void *body)
{
    const auto target = attachments_.prepare_durable(address, sequence);
    if (!target) {
        switch (target.error()) {
        case Book::DurableCheck::blocked: return false;
        case Book::DurableCheck::gap: retire_attachment(address, false); break;
        case Book::DurableCheck::retired: break;
        }
        return true;
    }
    auto *p = peer(address.association);
    if (!p || !healthy(*p)) return false;
    if (!wire_.send_session_body(address.association, target->stream, sequence, bytes, write, body)) return false;
    return attachments_.record_sent(address, sequence);
}

bool Io::preview(AttachmentAddress address, std::uint64_t execution, std::uint32_t epoch,
                 std::span<const char> fields, std::uint64_t latest, bool (*claim)(void *) noexcept, void *context)
{
    const auto stream = attachments_.preview_stream(address, latest);
    auto *p = peer(address.association);
    if (!stream || !p || !healthy(*p)) return false;
    const auto preview = read_preview_fields(fields);
    if (!preview || !wire_.datagram_authorized(p->id) || !claim(context)) return false;
    return wire_.send_preview(p->id, *stream, execution, epoch, latest, *preview);
}

unsigned Io::tool_credit(std::uint64_t id) noexcept
{
    const auto *p = peer(id);
    if (!p || p->suspended || !harness_identity_current(generation_, p->authority.stamp)) return 0;
    unsigned used = 0;
    for (const auto &registered : peers_) used += registered.tools.size();
    return used >= limits_.tool_exchanges ? 0 : std::min(limits_.tool_exchanges - used, wire_.bidi_credit(id));
}

bool Io::grant(std::uint64_t id, std::uint64_t generation, const Attempt &ref,
               const relmoor::wire::ToolDispatch *dispatch, bool cancel_requested)
{
    auto *p = peer(id);
    if (!p || generation != p->authority.generation || !healthy(*p)) return false;
    auto existing = std::ranges::find(p->tools, ref, &Tool::ref);
    if (existing != p->tools.end()) return !dispatch && !existing->parked && (!cancel_requested || cancel(id, ref));
    if (!tool_credit(id)) return false;
    const auto opened = wire_.open_tool(id, Preface{.kind = StreamKind::tool,
        .mode = dispatch ? ToolMode::dispatch : ToolMode::reconcile, .attempt = ref}, dispatch);
    if (!opened) return false;
    auto &tool = p->tools.emplace_back(Tool{ref, opened->stream});
    if (cancel_requested && !cancel(id, ref)) tool.cancel_pending = true;
    return true;
}

bool Io::cancel(std::uint64_t id, const Attempt &ref)
{
    auto *p = peer(id);
    if (!p || !healthy(*p)) return false;
    const auto tool = std::ranges::find(p->tools, ref, &Tool::ref);
    if (tool == p->tools.end() || tool->parked) return false;
    auto &attempt = *cancel_message_.mutable_ref();
    attempt.set_session_id(ref.session.data(), ref.session.size());
    attempt.set_execution_id(ref.execution);
    attempt.set_operation_id(ref.operation);
    attempt.set_attempt_id(ref.attempt);
    attempt.set_generation(ref.generation);
    attempt.set_nonce(ref.nonce.data(), ref.nonce.size());
    return wire_.send_tool_cancel(id, tool->stream, cancel_message_);
}

bool Io::summary(std::uint64_t id, const Id &watch, std::string_view body)
{
    auto *p = peer(id);
    if (!p || !healthy(*p)) return false;
    const auto w = std::ranges::find(p->watches, watch, &Watch::id);
    return w != p->watches.end() && wire_.send_watch_body(id, w->stream, body.size(),
        [](const void *context, std::span<char> out) noexcept {
            const auto bytes = *static_cast<const std::string_view *>(context);
            std::memcpy(out.data(), bytes.data(), bytes.size());
            return true;
        }, &body).has_value();
}

void Io::reset_attachment(AttachmentAddress address)
{
    retire_attachment(address, false);
}

void Io::end_watch(std::uint64_t id, const Id &watch)
{
    auto *p = peer(id);
    if (!p) return;
    const auto w = std::ranges::find(p->watches, watch, &Watch::id);
    if (w != p->watches.end()) {
        wire_.reset(id, w->stream, Code::stream_aborted);
        p->watches.erase(w);
        return;
    }
    for (auto &item : p->replies) {
        auto *message = std::get_if<relmoor::wire::ControlReply>(&item.message);
        if (!message || !message->has_watch_started() || parse_id(message->watch_started().watch_id()) != watch) continue;
        const auto request = parse_id(message->request_id());
        if (!request) { close_peer(id); return; }
        *message = failure(*request, relmoor::wire::Failure::UNAVAILABLE, "Summary watch retired before publication.");
        return;
    }
}

void Io::park_tool(std::uint64_t id, const Attempt &address, bool completed)
{
    auto *p = peer(id);
    if (!p) return;
    const auto t = std::ranges::find(p->tools, address, &Tool::ref);
    if (t == p->tools.end() || t->parked) return;
    t->parked = true;
    if (completed) wire_.finish(id, t->stream);
    else wire_.park(id, t->stream);
}

void Io::close_peer(std::uint64_t id)
{
    if (auto *p = peer(id)) {
        wire_.close(id, Code::protocol_error);
        retire_peer(*p);
    }
}

void Io::retire_generation()
{
    for (auto &p : peers_) if (p.id) {
        wire_.close(p.id, Code::protocol_error);
        retire_peer(p);
        WorkerCall::check();
    }
    peers_.clear();
    peer_memory_.reset();
    for (unsigned i = 0; i < limits_.active_associations; ++i) peers_.emplace_back(peer_memory_);
}
} // namespace harness::wire
