#include "runtime/io_actor_state.hpp"

#ifdef RELMOOR_BENCH_STAGE_PROFILE
#include "stages.hpp"
#endif

namespace harness::wire {
using namespace io_actor_detail;

namespace {
bool provider_control(const relmoor::wire::ControlRequest &request) noexcept
{
    return request.has_login_start() || request.has_login_result() ||
        request.has_model_request() || request.has_account_request();
}
}

unsigned IoActor::State::pick_worker(std::uint64_t id) noexcept
{
    if (worker_count <= 1) return 0;
    const unsigned base = static_cast<unsigned>((id - 1) % worker_count);
    for (unsigned i = 0; i < worker_count; ++i) {
        const unsigned cand = (base + i) % worker_count;
        if (worker_online(cand)) return cand;
    }
    return 0;
}

IoWork IoActor::State::callbacks(State *self) noexcept
{
    return {
        .context = self,
        .room = [](void *ctx, std::uint64_t peer, std::size_t bytes, bool control) noexcept {
            return static_cast<State *>(ctx)->room(peer, bytes, control);
        },
        .connect = [](void *ctx, std::uint64_t peer, const PeerAuthority &auth) {
            return static_cast<State *>(ctx)->connect(peer, auth);
        },
        .disconnect = [](void *ctx, std::uint64_t peer, std::uint64_t gen) noexcept {
            static_cast<State *>(ctx)->disconnect(peer, gen);
        },
        .control = [](void *ctx, const ControlWork &cmd) { return static_cast<State *>(ctx)->control(cmd); },
        .tool = [](void *ctx, const ToolWork &cmd) { return static_cast<State *>(ctx)->runner(cmd); },
        .detach = [](void *ctx, AttachmentAddress address) noexcept {
            static_cast<State *>(ctx)->detach(address);
        },
        .closed = [](void *ctx, AttachmentAddress address) noexcept {
            static_cast<State *>(ctx)->closed(address);
        },
        .parked = [](void *ctx, std::uint64_t peer, const Attempt &attempt) noexcept {
            static_cast<State *>(ctx)->tool_closed(peer, attempt);
        },
        .unwatch = [](void *ctx, std::uint64_t peer, const Id &watch) noexcept {
            static_cast<State *>(ctx)->unwatch(peer, watch);
        },
    };
}

IoActor::State::Peer *IoActor::State::native_peer(std::uint64_t native) noexcept
{
    if (!native) return nullptr;
    auto p = std::ranges::find(peers, native, &Peer::native);
    return p == peers.end() ? nullptr : &*p;
}

IoActor::State::Peer *IoActor::State::routed_peer(unsigned worker, const HarnessSplitRoute &route) noexcept
{
    if (!route.association) return nullptr;
    for (auto &p : peers)
        if (p.native && p.worker == worker && p.route.generation == route.generation &&
            p.route.association == route.association && p.route.binding_epoch == route.binding_epoch)
            return &p;
    return nullptr;
}

BindingStatus IoActor::State::callback_current(Peer &p, unsigned roles) noexcept
{
    if (!p.native || p.close || p.worker >= worker_count || p.route.generation != workers[p.worker].generation ||
        (p.authority.binding.role_mask & roles) != roles) return BindingStatus::revoked;
    if (!worker_online(p.worker)) return BindingStatus::unavailable;
    const auto status = refresh_authority(generation, p.authority);
    if (status != BindingStatus::current) return status;
    if (!callback_on_worker(p.worker, harness_split_route_live, &p.route, roles)) return BindingStatus::revoked;
    return harness_identity_current(generation, p.authority.stamp) ? BindingStatus::current :
        BindingStatus::unavailable;
}

BindingStatus IoActor::State::current(Peer &p, unsigned roles)
{
    const auto status = callback_current(p, roles);
    WorkerCall::check();
    return status;
}

bool IoActor::State::room(std::uint64_t native, std::size_t bytes, bool) noexcept
{
    auto *p = native_peer(native);
    if (!p || p->notice_pending() || callback_current(*p) != BindingStatus::current || bytes > max_body) return false;
    const auto size = sizeof(Job) + bytes;
    return callback_on_worker(p->worker, harness_split_room, HARNESS_SPLIT_INGRESS, size, false);
}

HarnessSplitRoute IoActor::State::next_route(HarnessSplitRoute route)
{
    if (sequence == std::numeric_limits<std::uint64_t>::max()) throw std::runtime_error("IPC route sequence exhausted");
    route.sequence = ++sequence;
    return route;
}

bool IoActor::State::connect(std::uint64_t native, const PeerAuthority &auth)
{
    auto p = std::ranges::find(peers, 0, &Peer::native);
    if (p == peers.end() || !online() || auth.generation != generation ||
        association_high == std::numeric_limits<std::uint64_t>::max() ||
        !harness_identity_current(generation, auth.stamp)) return false;
    // Native IDs are allocated at handshake start, but authenticated Hellos
    // can finish out of order. Shared IDs are assigned at this boundary.
    const auto &b = auth.binding;
    const auto id = ++association_high;
    const unsigned w = pick_worker(id);
    if (!worker_online(w)) return false;
    const auto wgen = workers[w].generation;
    if (!on_worker(w, harness_split_room, HARNESS_SPLIT_INGRESS, sizeof(Job) + sizeof(PeerAuthority), true)) return false;
    if (!on_worker(w, harness_split_association_add, wgen, id, b.binding_id, b.binding_version, b.role_mask)) return false;
    HarnessSplitRoute key{};
    key.generation = wgen;
    key.association = id;
    key.binding_epoch = b.binding_version;
    const auto route = next_route(key);
    const auto job = Job::connected();
    const HarnessSplitPart parts[]{header(job), header(auth)};
    if (!harness_identity_current(generation, auth.stamp) ||
        on_worker(w, harness_split_send, HARNESS_SPLIT_INGRESS, &route, parts, 2, true) != HARNESS_SPLIT_OK) {
        on_worker(w, harness_split_association_retire, wgen, id);
        return false;
    }
    p->native = native;
    p->worker = w;
    p->route = association(route);
    p->authority = auth;
    return true;
}

void IoActor::State::disconnect(std::uint64_t native, std::uint64_t gen) noexcept
{
    auto *p = native_peer(native);
    if (!p || gen != generation) return;
    callback_on_worker(p->worker, harness_split_association_retire, p->route.generation, p->route.association);
    if (WorkerCall::failed()) return;
    // Stream/escrow ownership survives logical retirement until closed().
    *p = Peer(peer_memory);
}

bool IoActor::State::control(const ControlWork &cmd)
{
    auto *p = native_peer(cmd.peer);
    if (!p || current(*p, HARNESS_SPLIT_CLIENT) != BindingStatus::current) return false;
    const auto &request = cmd.request;
    if (provider_control(request)) {
        const auto route = p->route;
        const unsigned worker = p->worker;
        if (p->authority.binding.visibility_scope == HARNESS_SCOPE_HUB) {
            const auto id = parse_id(request.request_id());
            if (!id) return false;
            provider_reply(worker, route, failure(*id, relmoor::wire::Failure::FORBIDDEN, "Hub bindings cannot use provider controls."));
        } else {
            if (!provider) return false;
            provider->control(provider_scope(p->authority.binding), request,
                Provider::Reply(provider_memory, [this, worker, route](relmoor::wire::ControlReply reply) {
                    provider_reply(worker, route, std::move(reply));
                }));
        }
        return true;
    }

    auto route = p->route;
    if (cmd.attachment) {
        if (cmd.attachment->db_generation != generation || cmd.attachment->association != cmd.peer) return false;
        if (request.has_cursor_ack()) {
            const auto *e = escrow(*cmd.attachment);
            if (!e || e->reset || cmd.attachment_id != copy_id(e->route.attachment)) return false;
        } else {
            HarnessSplitRoute reserved;
            if (escrow(*cmd.attachment) ||
                on_worker(p->worker, harness_split_attachment_reserve, &route, cmd.attachment_id.data(), &reserved) != HARNESS_SPLIT_OK)
                return false;
            route = reserved;
            auto &e = attachments[static_cast<std::size_t>(p->worker) * HARNESS_SPLIT_ATTACHMENTS + (route.slot - 1)];
            if (e.route.slot) invalid_ipc();
            e.local = *cmd.attachment;
            e.route = route;
            e.worker = p->worker;
        }
    }
    route = next_route(route);
    const auto job = cmd.attachment ? Job::command(cmd.attachment->slot, cmd.attachment->incarnation, cmd.sent_through)
                                    : Job::command(0, 0, cmd.sent_through);
    const HarnessSplitPart parts[]{header(job), part(cmd.body)};
    if (!harness_identity_current(generation, p->authority.stamp) ||
        on_worker(p->worker, harness_split_send, HARNESS_SPLIT_INGRESS, &route, parts, 2u, false) != HARNESS_SPLIT_OK)
        return false;
    return true;
}

    bool IoActor::State::runner(const ToolWork &cmd)
    {
        auto *p = native_peer(cmd.peer);
        if (!p || current(*p, HARNESS_SPLIT_RUNNER) != BindingStatus::current ||
            std::ranges::find(p->tools, cmd.address, &Tool::attempt) == p->tools.end()) return false;
        const auto route = next_route(p->route);
        const auto *chunk = std::get_if<RawToolChunk>(&cmd.record);
        const auto *completion = std::get_if<const relmoor::wire::ToolCompletion *>(&cmd.record);
        const auto job = Job::run(cmd.address, completion != nullptr);
#ifdef RELMOOR_BENCH_STAGE_PROFILE
        const auto at = fixture_stage::now();
#endif
        if (!harness_identity_current(generation, p->authority.stamp)) return false;
        std::array<char, 6> subtype;
        HarnessSplitPart parts[3]{header(job)};
        unsigned count = 2;
        if (chunk) {
            if (!write_raw_chunk_header(chunk->sequence, chunk->channel, subtype)) invalid_ipc();
            parts[1] = {subtype.data(), subtype.size()};
            parts[count++] = {chunk->bytes.data(), chunk->bytes.size()};
        } else {
            subtype[0] = static_cast<char>(completion ? RunnerBody::completion : RunnerBody::receipt);
            parts[1] = {subtype.data(), 1};
            if (completion) {
                const auto body = encode(**completion, scratch.first(max_body - 1));
                if (!body) invalid_ipc();
                parts[count++] = part(*body);
            }
        }
        const bool sent = on_worker(p->worker, harness_split_send, HARNESS_SPLIT_INGRESS, &route,
                                    parts, count, false) == HARNESS_SPLIT_OK;
#ifdef RELMOOR_BENCH_STAGE_PROFILE
        if (sent && at) {
            const auto kind = completion ? fixture_stage::tool_received_completion :
                chunk ? fixture_stage::tool_received_chunk : fixture_stage::tool_received_receipt;
            fixture_stage::record(kind, {at, at, cmd.address.execution, chunk ? chunk->sequence : 1, 0,
                chunk ? chunk->bytes.size() : 0, cmd.address.operation});
        }
#endif
        return sent;
    }

void IoActor::State::defer(Peer &p, const Job &job) noexcept
{
    if (p.close) return;
    try {
        if (!p.notices) p.notices.emplace(&peer_memory);
        if (p.notices->size() == max_deferred) { p.close = true; return; }
        p.notices->push_back(job);
    } catch (...) {
        WorkerCall::fail("Cannot queue deferred route notice");
        p.close = true;
    }
}

void IoActor::State::tool_closed(std::uint64_t native, const Attempt &attempt, bool undelivered) noexcept
{
    if (auto *p = native_peer(native)) {
        if (!undelivered) std::erase_if(p->tools, [&](const Tool &t) { return t.attempt == attempt; });
        defer(*p, Job::tool_closed(attempt, undelivered));
    }
}

void IoActor::State::unwatch(std::uint64_t native, const Id &watch) noexcept
{
    if (auto *p = native_peer(native)) {
        std::erase_if(p->watches, [&](const Watch &w) { return w.id == watch; });
        defer(*p, Job::unwatch(watch));
    }
}

void IoActor::State::defer_reply(Peer &p, DeferredReply reply)
{
    if (p.close) return;
    if (!p.deferred_replies) p.deferred_replies.emplace(&peer_memory);
    if (p.deferred_replies->size() == max_pending_control) { p.close = true; return; }
    p.deferred_replies->push_back(std::move(reply));
}

void IoActor::State::finish_tool(Peer &p, const Attempt &attempt, bool complete)
{
    const auto native = p.native;
    io.park_tool(native, attempt, complete);
    if (p.native == native && std::ranges::find(p.tools, attempt, &Tool::attempt) != p.tools.end())
        tool_closed(native, attempt);
}

bool IoActor::State::publish_reply(Peer &p, DeferredReply &r)
{
    if (const auto *session = std::get_if<SessionCommandReply>(&r.body)) {
        auto result = *session;
        auto scope = r.attachment;
        if (scope) {
            const auto *entry = escrow(*scope);
            if (!entry || entry->reset) {
                scope.reset();
                if (result.has_session()) {
                    if (r.replayed_open) result.attachment = {};
                    else result.error = SessionCommandReply::Error::retired_attachment;
                }
            }
        }
        return io.reply(p.native, generation, result, scope, r.replayed_open) == Io::ReplyDisposition::consumed;
    }
    if (const auto *ack = std::get_if<CursorAckReply>(&r.body))
        return io.reply(p.native, generation, *ack) == Io::ReplyDisposition::consumed;
    const auto native = p.native;
    if (const auto *tool = std::get_if<ToolReply>(&r.body)) {
        if (io.reply(native, generation, *tool) == Io::ReplyDisposition::defer) return false;
        if (p.native == native) finish_tool(p, tool->attempt,
            tool->result == HARNESS_TOOL_SETTLED || tool->result == HARNESS_TOOL_SETTLED_REPLAY);
        return true;
    }
    const auto ended = r.end_watch;
    if (io.reply(native, generation, std::move(std::get<relmoor::wire::ControlReply>(r.body)),
                 r.attachment, r.replayed_open) == Io::ReplyDisposition::defer) return false;
    if (p.native == native && ended != Id{}) io.end_watch(native, ended);
    return true;
}

void IoActor::State::publish_or_defer(Peer &p, DeferredReply reply)
{
    if (!publish_reply(p, reply)) defer_reply(p, std::move(reply));
}

bool IoActor::State::flush_peer(Peer &p)
{
    const auto status = current(p);
    if (status == BindingStatus::revoked) {
        io.close_peer(p.native);
        return true;
    }
    if (status != BindingStatus::current) return false;
    bool more = false;
    for (unsigned n = 0; n < 8 && p.notice_pending() &&
         harness_identity_current(generation, p.authority.stamp); ++n) {
        const auto route = next_route(p.route);
        const auto rc = send_ingress(p.worker, route, p.notices->front(), true);
        if (rc == HARNESS_SPLIT_WAIT || rc == HARNESS_SPLIT_GONE) break;
        if (rc != HARNESS_SPLIT_OK) invalid_ipc();
        p.notices->pop_front();
        more = true;
    }
    if (p.deferred_replies) {
        const auto native = p.native;
        // Draining a committed mailbox must not wait for a destination
        // stream. Retry all deferred routes, including siblings of a
        // blocked head; Io owns correlations and same-stream ordering.
        auto &replies = *p.deferred_replies;
        for (auto r = replies.begin(); r != replies.end();) {
            const bool sent = publish_reply(p, *r);
            if (p.native != native) return true;
            if (sent) { r = replies.erase(r); more = true; }
            else ++r;
        }
    }
    return more;
}

void IoActor::State::deliver_control(unsigned w, const HarnessSplitView &view)
{
    auto *p = routed_peer(w, view.route);
    if (!p || p->close || !on_worker(w, harness_split_route_live, &view.route, 0)) return;
    auto data = view.data;
    const auto job = take_header<Job>(data);
    switch (job.kind()) {
    case WorkKind::cursor_ack_reply: {
        const auto reply = take_header<CursorAckReply>(data);
        if (data.size || reply.request == Id{}) invalid_ipc();
        publish_or_defer(*p, {reply});
        break;
    }
    case WorkKind::session_command_reply: {
        auto reply = take_header<SessionCommandReply>(data);
        if (data.size || reply.request == Id{}) invalid_ipc();
        auto local = attachment_scope(*p, job);
        if (local) {
            if (auto *e = escrow(view.route, local); e && !e->reset) {
                if (reply.has_session()) {
                    if (!job.replayed_open() && reply.attachment != copy_id(e->route.attachment)) {
                        p->close = true;
                        break;
                    }
                    e->session = copy_id(reply.row.session);
                }
            } else {
                local.reset();
                if (reply.has_session()) {
                    if (job.replayed_open()) reply.attachment = {};
                    else reply.error = SessionCommandReply::Error::retired_attachment;
                }
            }
        }
        publish_or_defer(*p, {reply, local, job.replayed_open()});
        break;
    }
    case WorkKind::reply: {
        auto local = attachment_scope(*p, job);
        relmoor::wire::ControlReply reply;
        if (data.size > max_body || !reply.ParseFromArray(data.data, static_cast<int>(data.size))) invalid_ipc();
        const auto *e = escrow(view.route, local);
        if (!e || e->reset) local.reset();
        if (reply.has_watch_started()) {
            const auto id = parse_id(reply.watch_started().watch_id());
            if (!id || std::ranges::find(p->watches, *id, &Watch::id) != p->watches.end()) invalid_ipc();
            if (p->watches.size() == max_tracked_watches) { p->close = true; break; }
            p->watches.push_back(Watch{*id, {}});
        }
        publish_or_defer(*p, {std::move(reply), local, job.replayed_open()});
        break;
    }
    case WorkKind::tool_reply:
        if (data.size) {
            const auto reply = take_header<ToolReply>(data);
            if (data.size || reply.request == Id{} || reply.attempt != job.attempt()) invalid_ipc();
            publish_or_defer(*p, {reply});
        } else {
            finish_tool(*p, job.attempt(), job.completed());
        }
        break;
    case WorkKind::summary: {
        auto watch = std::ranges::find(p->watches, job.watch(), &Watch::id);
        if (watch == p->watches.end()) break; // locally canceled/retired
        if (watch->pending || !data.size || data.size >= max_body) invalid_ipc();
        watch->pending.emplace(static_cast<const char *>(data.data), data.size, &peer_memory);
        break;
    }
    case WorkKind::end_watch: {
        bool deferred = false;
        if (p->deferred_replies) for (auto &pending : *p->deferred_replies) {
            const auto *reply = std::get_if<relmoor::wire::ControlReply>(&pending.body);
            if (!reply || !reply->has_watch_started() ||
                parse_id(reply->watch_started().watch_id()) != job.watch()) continue;
            pending.end_watch = job.watch();
            deferred = true;
            break;
        }
        if (!deferred) io.end_watch(p->native, job.watch());
        std::erase_if(p->watches, [&](const Watch &w) { return w.id == job.watch(); });
        break;
    }
    case WorkKind::end_attachment:
        if (auto *e = escrow(view.route, attachment_scope(*p, job)); e && !e->reset) {
            e->reset = true;
            io.reset_attachment(e->local);
        }
        break;
    default: invalid_ipc();
    }
}

bool IoActor::State::drain_control(unsigned w, std::uint64_t flushed)
{
    bool more = false;
    for (unsigned n = 0; n < turn_limit; ++n) {
        HarnessSplitView view;
        if (on_worker(w, harness_split_peek, HARNESS_SPLIT_CONTROL, &view) != HARNESS_SPLIT_OK) break;
        if (!durable(view.commit_lsn, flushed)) break;
        deliver_control(w, view);
        on_worker(w, harness_split_consume, HARNESS_SPLIT_CONTROL);
        more = true;
    }
    return more;
}

bool IoActor::State::dispatch_scope(const Peer &p, const relmoor::wire::ToolDispatch &d) const noexcept
{
    if (!d.has_primitive()) return false;
    const auto &b = p.authority.binding;
    if (parse_id(d.owner_id()) != copy_id(b.owner) || parse_id(d.workspace_id()) != copy_id(b.workspace) ||
        parse_id(d.runner_binding_id()) != copy_id(b.binding_id) ||
        parse_id(d.runner_id()) != copy_id(b.runner_id) || parse_id(d.observer_id()) != copy_id(b.observer_id) ||
        d.runner_binding_version() != b.binding_version || d.runner_incarnation() != b.runner_incarnation ||
        d.observer_key_version() != b.observer_key_version || d.primitive().routing_class() != relmoor::wire::EXTERNAL_RUNNER)
        return false;
    const auto allowed = std::span(p.authority.primitives).first(p.authority.primitive_count);
    return std::ranges::any_of(allowed, [&](const auto &primitive) {
        return primitive.version == d.primitive().version() && primitive.action == d.primitive().action();
    });
}

void IoActor::State::dispatch(unsigned w, const HarnessSplitView &view)
{
    auto *p = routed_peer(w, view.route);
    if (!p || p->close) return;
    auto data = view.data;
    const auto job = take_header<Job>(data);
    if (job.kind() == WorkKind::cancel) {
        if (data.size) invalid_ipc();
        // Dispatch and its cancellation share this FIFO. A busy or
        // WAL-gated grant cannot be overtaken by the cancellation.
        const auto tool = std::ranges::find(p->tools, job.attempt(), &Tool::attempt);
        if (tool != p->tools.end()) tool->cancel_pending = true;
        return;
    }
    if (!p->tool_credit) invalid_ipc();
    if (job.kind() == WorkKind::done_tool_credit) {
        const unsigned released = job.credits();
        if (data.size || released > p->tool_credit) invalid_ipc();
        p->tool_credit -= released;
        return;
    }
    --p->tool_credit;
    bool delivered = false;
    const auto native = p->native;
    if (job.kind() == WorkKind::dispatch) {
        const auto permit = take_header<HarnessSplitDispatch>(data);
        if (!same_route(permit.route, view.route) || permit.route.sequence != view.route.sequence ||
            permit.operation != job.attempt().operation || permit.operation_generation != job.attempt().generation)
            invalid_ipc();
        if (data.size >= max_body) invalid_ipc();
        dispatch_message.begin();
        dispatch_message.use(0, [&](relmoor::wire::ToolDispatch &message) {
            if (!parse_child(message, body_view(data))) invalid_ipc();
            if (dispatch_scope(*p, message) && current(*p, HARNESS_SPLIT_RUNNER) == BindingStatus::current &&
                io.tool_credit(native) && on_worker(w, harness_split_dispatch_claim, &permit))
                delivered = io.grant(native, generation, job.attempt(), &message, job.cancel_requested());
        });
        if (!delivered) on_worker(w, harness_split_dispatch_withdraw, &permit);
    } else if (job.kind() == WorkKind::reconcile) {
        if (data.size) invalid_ipc();
        if (current(*p, HARNESS_SPLIT_RUNNER) == BindingStatus::current && io.tool_credit(native))
            delivered = io.grant(native, generation, job.attempt(), nullptr, job.cancel_requested());
    } else invalid_ipc();

    if (p->native != native) return; // grant may retire a revoked association
    if (!delivered) {
        p->tool_retry = now + tool_retry_ns;
        tool_closed(native, job.attempt(), true);
    } else if (std::ranges::find(p->tools, job.attempt(), &Tool::attempt) == p->tools.end()) {
        p->tools.push_back(Tool{job.attempt()});
    }
}

bool IoActor::State::drain_dispatch(unsigned w, std::uint64_t flushed)
{
    bool more = false;
    for (unsigned n = 0; n < HARNESS_SPLIT_ASSOCIATIONS; ++n) {
        HarnessSplitView view;
        if (on_worker(w, harness_split_peek, HARNESS_SPLIT_DISPATCH, &view) != HARNESS_SPLIT_OK) break;
        if (!durable(view.commit_lsn, flushed)) break;
        dispatch(w, view);
        on_worker(w, harness_split_consume, HARNESS_SPLIT_DISPATCH);
        more = true;
    }
    return more;
}

bool IoActor::State::service_streams(Peer &p)
{
    if (p.tool_retry && p.tool_retry <= now) p.tool_retry = 0;
    if (current(p) != BindingStatus::current) return false;
    bool more = false;
    const auto native = p.native;
    for (auto &t : p.tools) {
        if (!t.cancel_pending) continue;
        const bool sent = io.cancel(native, t.attempt);
        if (p.native != native) return more;
        if (sent) { t.cancel_pending = false; more = true; }
    }
    for (auto &w : p.watches) {
        if (!w.pending) continue;
        const bool sent = io.summary(native, w.id, *w.pending);
        if (p.native != native) return more;
        if (!sent) continue;
        w.pending.reset();
        defer(p, Job::watch_credit(w.id));
        more = true;
    }
    const unsigned avail_credit = (p.authority.binding.role_mask & HARNESS_SPLIT_RUNNER) ?
        std::min<unsigned>(io.tool_credit(native), HARNESS_TOOL_OFFER_MAX) : 0u;
    if (p.tool_credit < avail_credit && !p.tool_retry && !p.notice_pending() &&
        harness_identity_current(generation, p.authority.stamp)) {
        const unsigned delta = avail_credit - p.tool_credit;
        const auto route = next_route(p.route);
        const auto rc = send_ingress(p.worker, route, Job::tool_credit(delta), true);
        if (rc == HARNESS_SPLIT_ERROR) invalid_ipc();
        if (rc == HARNESS_SPLIT_OK) { p.tool_credit += delta; more = true; }
    }
    return more;
}

} // namespace harness::wire
