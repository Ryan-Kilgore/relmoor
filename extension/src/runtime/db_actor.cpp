#include "runtime/db_actor_state.hpp"

namespace harness::wire {
namespace {
bool same_peer(const HarnessSplitRoute &a, const HarnessSplitRoute &b) noexcept
{
    return a.generation == b.generation && a.association == b.association && a.binding_epoch == b.binding_epoch;
}

bool same_attachment(const HarnessSplitRoute &a, const HarnessSplitRoute &b) noexcept
{
    return same_peer(a, b) && a.slot == b.slot && a.slot_generation == b.slot_generation &&
        std::memcmp(a.attachment, b.attachment, sizeof(a.attachment)) == 0;
}

bool pg_committed(int status)
{
    if (status == HARNESS_PG_COMMITTED) return true;
    if (status == HARNESS_PG_ABORTED) return false;
    throw std::runtime_error("Unusable RELMOOR database transaction state");
}

relmoor::wire::ControlReply addressed(const Id &request)
{
    relmoor::wire::ControlReply reply;
    reply.set_request_id(request.data(), request.size());
    return reply;
}

bool negotiated_primitives(const PeerAuthority &offered, const HarnessBinding &registered) noexcept
{
    if (offered.primitive_count > offered.primitives.size() || registered.primitive_count > max_primitives) return false;
    std::size_t at = 0;
    for (std::size_t i = 0; i < offered.primitive_count; ++i) {
        const auto &p = offered.primitives[i];
        if (!p.action[0] || !std::memchr(p.action, 0, sizeof(p.action)) || !p.version) return false;
        for (; at < registered.primitive_count; ++at) {
            const auto &r = registered.primitives[at];
            if (r.version == p.version && !std::strcmp(r.action, p.action)) break;
        }
        // Both lists are strictly sorted. Consuming the registry match also
        // rejects duplicates or out-of-order entries in the IPC intersection.
        if (at == registered.primitive_count) return false;
        ++at;
    }
    return true;
}
} // namespace

HarnessSplitRoute DbActor::State::downlink(const HarnessSplitRoute &ref)
{
    auto route = association(ref);
    if (++serial == 0) throw std::runtime_error("RELMOOR DB IPC sequence exhausted");
    route.sequence = serial;
    return route;
}

HarnessSplitRoute DbActor::State::execution_route(std::uint64_t execution) const noexcept
{
    HarnessSplitRoute route{};
    route.generation = generation;
    route.sequence = execution;
    return route;
}

DbActor::State::Peer *DbActor::State::find_peer(const HarnessSplitRoute &route)
{
    const auto it = std::ranges::find_if(peers, [&](const Peer &p) { return same_peer(p.route, route); });
    return it == peers.end() ? nullptr : &*it;
}

BindingStatus DbActor::State::authority(Peer &p, unsigned roles)
{
    if (!harness_split_route_live(&p.route, roles)) return BindingStatus::revoked;
    return refresh_authority(harness_split_identity_gen(), p.authority);
}

void DbActor::State::reset(std::uint64_t next)
{
    generation = next;
    recover_publications = true;
    publish_at = summary_queue_seen = summary_publication_seen = 0;
    serial = 0;
    history = harness_split_history_change();
    tool_change = harness_split_tool_change();
    ready_change = harness_split_ready_change();
    ready_work = true;
    retry_begin = retry_result = runner_batch_deadline = 0;
    std::ranges::fill(peers, Peer{});
    for (auto &w : watches) w.reset();
    replies = {};
    replay_delivery.slots = {};
    std::ranges::fill(dispatch.slots, Tool{});
    handoff.slots = {};
}

void DbActor::State::prune()
{
    for (auto &p : peers) {
        if (!p.route.association || authority(p) != BindingStatus::revoked) continue;
        for (auto &w : watches) if (w && same_peer(w->route, p.route)) w.reset();
        for (auto &t : dispatch.slots) {
            if (!same_peer(t.route, p.route)) continue;
            ToolDispatch::retire(t);
        }
        p = {};
    }
    // Includes escrow retired on failed/replayed Open, before we created
    // an actor attachment. I/O still owns its terminal/unused-credit ACK.
    for (unsigned i = 0; i < replay_delivery.slots.size(); ++i) {
        HarnessSplitRoute route;
        bool retiring;
        auto &slot = replay_delivery.slots[i];
        if (!harness_split_attachment_get(i + 1, &route, &retiring)) { slot = {}; continue; }
        if (slot.route.slot && (retiring || !same_attachment(slot.route, route))) slot = {};
        if (retiring) harness_split_attachment_ack(&route);
    }
}

bool DbActor::State::connect(const Ingress &item)
{
    auto body = item.body;
    if (body.size != sizeof(PeerAuthority) || item.route.slot || find_peer(item.route)) return true;
    auto offered = take_header<PeerAuthority>(body);
    const auto roles = offered.binding.role_mask;
    const auto id_gen = harness_split_identity_gen();
    if (offered.generation != id_gen || offered.binding.binding_version != item.route.binding_epoch ||
        !roles || (roles & ~(HARNESS_ROLE_CLIENT | HARNESS_ROLE_RUNNER)) ||
        !harness_split_association_matches(&item.route, offered.binding.binding_id, roles)) return true;
    HarnessBinding row;
    std::uint64_t stamp;
    if (!harness_identity_stamp(id_gen, &stamp)) return false;
    std::uint64_t row_stamp;
    if (!harness_identity_lookup(id_gen, offered.binding.binding_id, &row, &row_stamp))
        return harness_identity_current(id_gen, stamp);
    if (!harness_identity_current(id_gen, row_stamp)) return false;
    if (row.binding_version != item.route.binding_epoch || (row.role_mask & roles) != roles ||
        !negotiated_primitives(offered, row)) return true;
    auto free = std::ranges::find_if(peers, [](const Peer &p) { return !p.route.association; });
    if (free == peers.end()) return true;
    row.role_mask = roles;
    offered.binding = row;
    offered.stamp = row_stamp;
    free->authority = offered;
    free->route = association(item.route);
    return true;
}

bool DbActor::State::head(Ingress &out)
{
    HarnessSplitView view;
    const int status = harness_split_peek(HARNESS_SPLIT_INGRESS, &view);
    check_ipc(status);
    if (status != HARNESS_SPLIT_OK) return false;
    auto body = view.data;
    const auto job = take_header<Job>(body);
    bool prefix = view.queued == 1;
    if (view.queued <= batch_limit && view.ingress_tail.size && job.kind() == WorkKind::runner) {
        const auto tail = take_header<Job>(view.ingress_tail);
        prefix = tail.kind() == WorkKind::runner && tail.attempt() == job.attempt() && !tail.runner_terminal();
    }
    out = {view.route, job, body, prefix};
    return true;
}

void DbActor::State::consume_ingress() { harness_split_consume(HARNESS_SPLIT_INGRESS); }

bool DbActor::State::flush_replies()
{
    while (auto *r = replies.head()) {
        auto *p = find_peer(r->route);
        const auto binding = p ? authority(*p) : BindingStatus::revoked;
        if (binding == BindingStatus::unavailable) return false;
        if (binding == BindingStatus::current) {
            const auto credit = harness_split_credit(HARNESS_SPLIT_CONTROL);
            if (replies.wait_credit && *replies.wait_credit == credit) return false;
            r->route = downlink(r->route);
            const auto publish_native = [&](const auto &body) {
                const HarnessSplitPart parts[]{header(r->job), header(body)};
                return harness_split_send(HARNESS_SPLIT_CONTROL, &r->route, parts, 2, r->priority);
            };
            int status;
            if (const auto *ack = std::get_if<CursorAckReply>(&r->native)) status = publish_native(*ack);
            else if (const auto *session = std::get_if<SessionCommandReply>(&r->native)) status = publish_native(*session);
            else if (const auto *tool = std::get_if<ToolReply>(&r->native)) status = publish_native(*tool);
            else status = r->message ? send(HARNESS_SPLIT_CONTROL, r->route, r->job, *r->message, scratch, r->priority) :
                                       send(HARNESS_SPLIT_CONTROL, r->route, r->job, r->priority);
            check_ipc(status);
            if (status == HARNESS_SPLIT_WAIT) {
                replies.wait_credit = credit;
                return false;
            }
            if (status == HARNESS_SPLIT_OK && r->message && r->message->has_watch_started()) {
                const auto id = parse_id(r->message->watch_started().watch_id());
                const auto watch = id ? find_watch(r->route, *id) : watches.end();
                if (watch != watches.end()) (*watch)->started = true;
            }
        }
        replies.consume();
    }
    return true;
}

ReplayAttachment *DbActor::State::attachment(const Ingress &item)
{
    if (!item.job.incarnation() || item.route.slot > replay_delivery.slots.size()) return nullptr;
    const auto matches = [&](const ReplayAttachment &slot) {
        return slot.route.slot && same_peer(slot.route, item.route) && !slot.ending &&
            slot.local_slot == item.job.attachment_slot() && slot.incarnation == item.job.incarnation() &&
            (!item.route.slot || same_attachment(slot.route, item.route)) &&
            harness_split_route_live(&slot.route, HARNESS_SPLIT_CLIENT);
    };
    if (item.route.slot) {
        auto &slot = replay_delivery.slots[item.route.slot - 1];
        return matches(slot) ? &slot : nullptr;
    }
    // Association-scoped ACKs survive shared-slot retirement and receive
    // a correlated conflict rather than disappearing in the ingress lane.
    const auto slot = std::ranges::find_if(replay_delivery.slots, matches);
    return slot == replay_delivery.slots.end() ? nullptr : &*slot;
}

bool DbActor::State::valid_ack(const Ingress &item, const relmoor::wire::CursorAck &ack, const ReplayAttachment &slot)
{
    const auto session = parse_id(ack.session_id()), id = parse_id(ack.attachment_id());
    return session && *session == slot.session && id && *id == copy_id(slot.route.attachment) &&
        ack.sequence() <= item.job.sent_cursor() && item.job.sent_cursor() <= slot.queued;
}

unsigned DbActor::State::acks(Peer &p, const Ingress &first, const Id &request, const relmoor::wire::CursorAck &ack, unsigned budget)
{
    auto *slot = attachment(first);
    if (!slot || !valid_ack(first, ack, *slot)) {
        consume_ingress();
        replies.push_ack(first.route, ack_reply(request, HARNESS_SESSION_STALE));
        return 1;
    }
    std::array<Id, batch_limit> ids;
    unsigned count = 1;
    ids[0] = request;
    auto sequence = ack.sequence(), sent = first.job.sent_cursor();
    consume_ingress();
    for (Ingress next; count < std::min(batch_limit, budget) && head(next);) {
        if (next.job.kind() != WorkKind::command || attachment(next) != slot) break;
        const auto body = body_view(next.body);
        if (body.empty() || static_cast<std::uint8_t>(body.front()) != relmoor::wire::ControlRequest::kCursorAck) break;
        const auto &cmd = decode_control(next.body);
        const auto id = parse_id(cmd.request_id());
        if (!id || !valid_ack(next, cmd.cursor_ack(), *slot)) break;
        if (cmd.cursor_ack().sequence() > sequence) {
            sequence = cmd.cursor_ack().sequence();
            sent = next.job.sent_cursor();
        }
        ids[count++] = *id;
        consume_ingress();
    }
    const auto result = harness_split_route_live(&slot->route, HARNESS_SPLIT_CLIENT) &&
        authority(p, HARNESS_SPLIT_CLIENT) == BindingStatus::current ?
        db.ack(p.authority.binding, slot->session, sequence, sent) : HARNESS_SESSION_STALE;
    for (unsigned i = 0; i < count; ++i) replies.push_ack(first.route, ack_reply(ids[i], result));
    return count;
}

auto DbActor::State::find_watch(const HarnessSplitRoute &route, const Id &id) -> std::span<WatchSlot>::iterator
{
    return std::ranges::find_if(watches, [&](const WatchSlot &w) {
        return w && same_peer(w->route, route) && w->id == id;
    });
}

relmoor::wire::ControlReply DbActor::State::start_watch(Peer &p, const Id &request, const relmoor::wire::WatchSessions &cmd)
{
    const auto duplicate = std::ranges::find_if(watches, [&](const WatchSlot &w) {
        return w && same_peer(w->route, p.route) && w->request == request;
    });
    if (duplicate != watches.end())
        return failure(request, relmoor::wire::Failure::CONFLICT, "Summary watch request ID is already active.");
    const auto free = std::ranges::find_if(watches, [](const WatchSlot &w) { return !w; });
    if (free == watches.end()) return failure(request, relmoor::wire::Failure::UNAVAILABLE, "Summary watch capacity exhausted.");
    auto &watch = free->emplace(arena);
    if (!watch.projection.init(cmd)) {
        free->reset();
        return failure(request, relmoor::wire::Failure::INVALID, "Invalid summary watch filter.");
    }
    const Id workspace = copy_id(watch.projection.filter.workspace);
    if (p.authority.binding.visibility_scope == HARNESS_SCOPE_WORKSPACE &&
        workspace != Id{} && workspace != copy_id(p.authority.binding.workspace)) {
        free->reset();
        return failure(request, relmoor::wire::Failure::FORBIDDEN, "Summary watch is outside the binding workspace.");
    }
    const auto n = downlink(p.route).sequence;
    for (unsigned i = 0; i != 8; ++i) {
        watch.id[i] = static_cast<std::uint8_t>(generation >> (56 - 8 * i));
        watch.id[8 + i] = static_cast<std::uint8_t>(n >> (56 - 8 * i));
    }
    watch.route = p.route;
    watch.request = request;
    auto reply = addressed(request);
    reply.mutable_watch_started()->set_watch_id(watch.id.data(), watch.id.size());
    return reply;
}

void DbActor::State::interrupt(const HarnessSessionReply &session)
{
    const auto id = copy_id(session.session);
    if (session.cancel_provider)
        for (auto &inf : handoff.slots)
            if (inf.execution == session.execution && inf.session == id) inf.cancel = true;
    if (!session.cancel_runner) return;
    for (auto &t : dispatch.slots) {
        if (t.attempt.session != id || t.attempt.execution != session.execution || t.cancel != Cancel::none) continue;
        // If I/O claimed before withdrawal, the same runner receives
        // Cancel. Otherwise even this committed offer can only reconcile.
        if (t.permit.token) harness_split_dispatch_withdraw(&t.permit);
        t.cancel = Cancel::pending;
    }
}

Inference *DbActor::State::offer_begin(HarnessBeginBuffer &buffer)
{
    // A blocked polling scan delays the next scan. Ingress already owns its
    // execution and can still make the bounded, oldest-claimable probe.
    if (handoff.published) return nullptr;
    return handoff.reserve(buffer);
}

const relmoor::wire::ControlRequest &DbActor::State::decode_control(HarnessSplitPart body)
{
    if (const auto *request = control_messages.parse(body_view(body))) return *request;
    throw std::runtime_error("Invalid RELMOOR command worker message");
}

unsigned DbActor::State::command(Peer &p, const Ingress &item, unsigned budget)
{
    const auto &cmd = decode_control(item.body);
    const auto id = parse_id(cmd.request_id());
    if (!id) throw std::runtime_error("Invalid RELMOOR command correlation in IPC");
    const bool scoped = cmd.has_attach_session() || (cmd.has_open_session() && cmd.open_session().attach());
    auto reply = scoped ? Job::reply(item.job.attachment_slot(), item.job.incarnation()) : Job::reply();
    if (!(p.authority.binding.role_mask & HARNESS_ROLE_CLIENT)) {
        replies.push(item.route, reply, failure(*id, relmoor::wire::Failure::FORBIDDEN, "Binding has no CLIENT role."));
    } else if (cmd.has_cursor_ack()) {
        return acks(p, item, *id, cmd.cursor_ack(), budget);
    } else if (cmd.has_watch_sessions() && !item.route.slot) {
        replies.push(item.route, reply, start_watch(p, *id, cmd.watch_sessions()));
    } else if (scoped != !!item.route.slot || (scoped && (!item.job.incarnation() ||
               item.job.attachment_slot() >= HARNESS_SPLIT_ATTACHMENTS || item.route.slot > replay_delivery.slots.size() ||
               !harness_split_route_live(&item.route, HARNESS_SPLIT_CLIENT)))) {
        replies.push(item.route, reply, failure(*id, relmoor::wire::Failure::CONFLICT, "Attachment escrow is no longer live."));
    } else if (cmd.has_list_sessions()) {
        replies.push(item.route, reply, db.list(p.authority.binding, *id, cmd.list_sessions()), false);
    } else {
        const auto escrow = copy_id(item.route.attachment);
        const auto before_ready = harness_split_ready_change();
        HarnessBeginBuffer begin{};
        auto *slot = cmd.has_prompt() ? offer_begin(begin) : nullptr;
        auto result = db.command(p.authority.binding, cmd, scoped ? &escrow : nullptr, slot ? &begin : nullptr);
        reply = Job::session_command_reply(reply.attachment_slot(), reply.incarnation(), cmd.has_open_session() && result.row.replayed);
        if (scoped && result.has_session() && !reply.replayed_open()) {
            const auto session = copy_id(result.row.session);
            if (harness_split_attachment_session(&item.route, session.data())) {
                auto &held = replay_delivery.slots[item.route.slot - 1];
                held = {.route = item.route, .session = session, .local_slot = item.job.attachment_slot(),
                    .incarnation = item.job.incarnation(), .queued = result.row.after_sequence};
            } else {
                // Open may already have committed. Never manufacture a new
                // attachment; the immutable receipt is recoverable by retry.
                result.error = SessionCommandReply::Error::lost_attachment;
            }
        }
        if (cmd.has_interrupt() && result.error == SessionCommandReply::Error::none && result.row.outcome == HARNESS_SESSION_OK)
            interrupt(result.row);
        replies.push_session(item.route, reply, result);
        if (slot && begin.intent.disposition == HARNESS_BEGIN_INTENT) {
            handoff.publish(*slot, begin.intent, generation);
            if (!ready_work && ready_change == before_ready && harness_split_ready_change() == before_ready + 1)
                ready_change = before_ready + 1;
        }
    }
    consume_ingress();
    return 1;
}

void DbActor::State::remember_park(Peer &p, const Attempt &attempt, bool cancel_requested)
{
    const auto entries = std::span(p.parked).first(p.park_count);
    const auto seen = std::ranges::find(entries, attempt, &Parked::attempt);
    if (seen != entries.end()) seen->cancel_requested |= cancel_requested;
    else if (p.park_count < p.parked.size()) p.parked[p.park_count++] = {attempt, cancel_requested};
    else {
        p.parked[p.park_head] = {attempt, cancel_requested};
        p.park_head = (p.park_head + 1) % HARNESS_TOOL_CANDIDATE_MAX;
    }
}

void DbActor::State::tool_reply(Peer &p, const Ingress &item, RunnerOutcome result)
{
    const bool complete = result.result == HARNESS_TOOL_SETTLED || result.result == HARNESS_TOOL_SETTLED_REPLAY;
    auto *t = dispatch.find(item.job.attempt());
    if (t && same_peer(t->route, item.route)) {
        if (!complete) remember_park(p, t->attempt, t->cancel != Cancel::none);
        ToolDispatch::retire(*t);
    }
    p.tool_dirty = true;
    replies.push_tool(item.route, Job::tool_reply(item.job.attempt(), complete), result);
}

unsigned DbActor::State::runner(Peer &p, const Ingress &item, unsigned budget)
{
    if (!(p.authority.binding.role_mask & HARNESS_ROLE_RUNNER) || item.route.slot)
        throw std::runtime_error("Invalid runner ingress route");
    const auto body_type = [](const Ingress &record) {
        if (!record.body.size || record.body.size > max_body)
            throw std::runtime_error("Invalid runner worker message size");
        const auto type = static_cast<RunnerBody>(static_cast<std::uint8_t>(body_view(record.body).front()));
        if (record.job.runner_terminal() != (type == RunnerBody::completion) ||
            (type == RunnerBody::receipt && record.body.size != 1) ||
            (type != RunnerBody::receipt && type != RunnerBody::chunk && type != RunnerBody::completion))
            throw std::runtime_error("Invalid runner worker message subtype");
        return type;
    };
    const auto read_completion = [&](const Ingress &record) {
        if (const auto *message = runner_messages.parse(body_view(record.body).substr(1))) return message;
        throw std::runtime_error("Invalid runner completion worker message");
    };
    const auto read_chunk = [](const Ingress &record) {
        const auto body = body_view(record.body);
        if (const auto chunk = read_raw_chunk({body.data(), body.size()}, HARNESS_TOOL_OUTPUT_MAX)) return *chunk;
        throw std::runtime_error("Invalid raw runner chunk worker message");
    };
    const auto type = body_type(item);
    auto *t = dispatch.find(item.job.attempt());
    const bool active = t && same_peer(t->route, item.route);
    if (!active) {
        auto result = RunnerOutcome{HARNESS_TOOL_STALE, {}};
        if (type == RunnerBody::completion) {
            // A queued terminal may outlive the local slot. SQL still
            // checks the exact grant and verified proof for SETTLED_REPLAY.
            result = db.ingest(p.authority.binding, item.job.attempt(), false, {}, read_completion(item), nullptr);
        }
        consume_ingress();
        tool_reply(p, item, std::move(result));
        return 1;
    }
    // Service the socket while a bounded prefix of the same result is still
    // arriving. A terminal, another attempt, or a full batch is ready immediately.
    if (item.runner_prefix && type != RunnerBody::completion) {
        if (!runner_batch_deadline) runner_batch_deadline = now + 1'500'000;
        if (!due(runner_batch_deadline)) return 0;
    }
    runner_batch_deadline = 0;
    const bool has_receipt = type == RunnerBody::receipt;
    std::array<HarnessToolChunk, batch_limit> pieces;
    unsigned chunk_count = 0, consumed = 0;
    std::size_t bytes = 0;
    const relmoor::wire::ToolCompletion *completion = nullptr;
    const auto take_chunk = [&](const RawToolChunk &chunk) {
        // The ring slot may be reused as soon as we consume it. Only the
        // actor's batch scratch owns these bytes through the SPI call.
        auto *dst = chunk_scratch.data() + bytes;
        std::memcpy(dst, chunk.bytes.data(), chunk.bytes.size());
        pieces[chunk_count++] = {chunk.sequence, chunk.channel,
            reinterpret_cast<const std::uint8_t *>(dst), chunk.bytes.size()};
        bytes += chunk.bytes.size();
    };
    if (type == RunnerBody::chunk) take_chunk(read_chunk(item));
    if (type == RunnerBody::completion) completion = read_completion(item);
    consume_ingress();
    ++consumed;
    for (Ingress next; !completion && consumed < budget && head(next);) {
        if (next.job.kind() != WorkKind::runner || !same_peer(next.route, item.route) || next.route.slot ||
            next.job.attempt() != item.job.attempt()) break;
        const auto next_type = body_type(next);
        if (next_type == RunnerBody::chunk) {
            if (chunk_count == pieces.size()) break;
            const auto chunk = read_chunk(next);
            if (chunk.bytes.size() > chunk_scratch.size() - bytes ||
                (chunk_count && chunk.sequence != std::uint64_t{pieces[chunk_count - 1].sequence} + 1)) break;
            take_chunk(chunk);
        } else if (next_type == RunnerBody::completion) {
            completion = read_completion(next);
        } else {
            break;
        }
        consume_ingress();
        ++consumed;
    }
    HarnessBeginBuffer begin{};
    auto *slot = completion ? offer_begin(begin) : nullptr;
    auto result = authority(p, HARNESS_SPLIT_RUNNER) == BindingStatus::current ?
        db.ingest(p.authority.binding, item.job.attempt(), has_receipt, std::span(pieces).first(chunk_count),
                  completion, slot ? &begin : nullptr) :
        completion_outcome(completion, HARNESS_TOOL_STALE);
    if (completion || (result.result != HARNESS_TOOL_OK && result.result != HARNESS_TOOL_DUPLICATE))
        tool_reply(p, item, std::move(result));
    if (slot && begin.intent.disposition == HARNESS_BEGIN_INTENT)
        handoff.publish(*slot, begin.intent, generation);
    return consumed;
}

bool DbActor::State::pump_ingress(bool combined)
{
    unsigned used = 0;
    for (Ingress item; used < ingress_turn && flush_replies() && head(item);) {
        // Keep contiguous ACK/chunk batching, but let the combined worker
        // service I/O before starting another logical ingress batch.
        if (combined && used) return true;
        if (item.job.kind() == WorkKind::connect) {
            if (!connect(item)) return false;
        } else if (auto *p = find_peer(item.route)) {
            const auto status = authority(*p);
            if (status == BindingStatus::unavailable) return false;
            if (status == BindingStatus::current) {
                switch (item.job.kind()) {
                case WorkKind::command: used += command(*p, item, ingress_turn - used); continue;
                case WorkKind::runner: {
                    const auto consumed = runner(*p, item, ingress_turn - used);
                    if (!consumed) return false;
                    used += consumed;
                    continue;
                }
                case WorkKind::tool_credit:
                    if (!item.route.slot && (p->authority.binding.role_mask & HARNESS_ROLE_RUNNER)) {
                        const unsigned delta = item.job.credits();
                        p->credit += delta;
                        p->tool_dirty = true;
                        p->wrap = p->after_execution != 0;
                        p->scan_tool_change = tool_change;
                    }
                    break;
                case WorkKind::tool_closed:
                    if (auto *t = dispatch.find(item.job.attempt()); t && same_peer(t->route, item.route)) {
                        if (t->reconciled && !item.job.undelivered()) remember_park(*p, t->attempt, t->cancel != Cancel::none);
                        ToolDispatch::retire(*t);
                        p->tool_dirty = true;
                        p->retry_tool = now + retry_delay;
                        if (p->after_execution >= item.job.attempt().execution) p->wrap = true;
                    }
                    break;
                case WorkKind::watch_credit:
                    if (auto w = find_watch(item.route, item.job.watch()); w != watches.end()) (*w)->in_flight = false;
                    break;
                case WorkKind::unwatch:
                    if (auto w = find_watch(item.route, item.job.watch()); w != watches.end()) w->reset();
                    break;
                default: throw std::runtime_error("Invalid RELMOOR DB ingress work kind");
                }
            }
        }
        consume_ingress();
        ++used;
    }
    return used == ingress_turn;
}

bool DbActor::State::refresh_cancels()
{
    std::array<HarnessCancelCheck, std::tuple_size_v<decltype(handoff.slots)> + HARNESS_SPLIT_DISPATCHES> checks;
    std::size_t count = 0;
    for (const auto &inf : handoff.slots)
        if (inf.execution && !inf.cancel)
            checks[count++] = {inf.execution, inf.epoch, false};
    for (const auto &tool : dispatch.slots)
        if (tool.attempt.execution && tool.cancel == Cancel::none)
            checks[count++] = {tool.attempt.execution, 0, false};
    if (!count) return true;
    if (!pg_committed(harness_session_cancellations(checks.data(), count)))
        return false;
    auto result = checks.begin();
    for (auto &inf : handoff.slots)
        if (inf.execution && !inf.cancel)
            inf.cancel = (result++)->canceled;
    for (auto &tool : dispatch.slots)
        if (tool.attempt.execution && tool.cancel == Cancel::none && (result++)->canceled) {
            if (tool.permit.token) harness_split_dispatch_withdraw(&tool.permit);
            tool.cancel = Cancel::pending;
        }
    return true;
}

void DbActor::State::history_wake()
{
    for (auto dirty = harness_split_take_history_dirty(); dirty; dirty &= dirty - 1) {
        auto &s = replay_delivery.slots[std::countr_zero(dirty)];
        if (!s.route.slot) continue;
        s.dirty = true;
        s.latest = std::numeric_limits<std::uint64_t>::max();
        // Only this session may have moved its retained floor. A sibling's
        // encoded rows and replay-credit wait are still valid.
        s.clear_pending();
        s.wait_credit.reset();
    }

    // The inference or runner can be on a different worker than the
    // attachment (or the session may be headless).
    const auto next = harness_split_history_change();
    if (next != history) {
        if (refresh_cancels()) history = next;
        else due(now + retry_delay);
    }
}

void DbActor::State::ready_wake()
{
    const auto next = harness_split_ready_change();
    if (next == ready_change) return;
    ready_change = next;
    ready_work = true;
}

void DbActor::State::tool_wake()
{
    const auto next = harness_split_tool_change();
    if (next == tool_change) return;
    tool_change = next;
    for (auto &p : peers) if (p.credit > 0) p.tool_dirty = true;
}

bool DbActor::State::due(MonoTime time)
{
    if (time <= now) return true;
    if (!deadline || time < *deadline) deadline = time;
    return false;
}

bool DbActor::State::pump_replay()
{
    unsigned used = 0;
    bool more = false;
    for (std::size_t visited = 0; visited < replay_delivery.slots.size() && used < pump_turn; ++visited) {
        auto &slot = replay_delivery.next();
        if (!slot.route.slot || !slot.dirty || !due(slot.retry_at)) continue;
        auto *p = find_peer(slot.route);
        if (!p || authority(*p, HARNESS_SPLIT_CLIENT) != BindingStatus::current) continue;
        if (!slot.ending) {
            const auto credit = harness_split_replay_credit();
            if (slot.wait_credit && *slot.wait_credit == credit) continue;
            if (slot.pending_at < slot.pending_count) {
                ++used;
                more |= slot.flush(credit);
                continue;
            }
            const auto sample = harness_split_frontier_sample(&slot.route);
            if (!sample) continue;
            ++used;
            slot.wait_credit.reset();
            auto replay = db.replay(p->authority.binding, slot.session, slot.queued);
            if (replay.state.page.outcome == HARNESS_SESSION_UNAVAILABLE) { slot.retry_at = now + retry_delay; continue; }
            if (replay.state.page.outcome != HARNESS_SESSION_OK) {
                // An expired cursor is a subscription failure, not a
                // session failure. Existing siblings retain their cursors.
                auto pending = slot.route;
                pending.sequence = slot.queued + 1;
                harness_split_replay_cancel(&pending);
                slot.ending = true;
            } else {
                more |= slot.deliver(replay, sample, credit, scratch, retained_replay, replay_messages);
                continue;
            }
        }
        const int status = send(HARNESS_SPLIT_CONTROL, downlink(slot.route),
            Job::end_attachment(slot.local_slot, slot.incarnation), true);
        check_ipc(status);
        if (status != HARNESS_SPLIT_WAIT) {
            harness_split_attachment_retire(&slot.route);
            harness_split_attachment_ack(&slot.route);
            slot = {};
        }
    }
    return more || used == pump_turn;
}


bool DbActor::State::emit_summary(void *opaque, const relmoor::wire::SessionSummaryDelta &message)
{
    auto &ctx = *static_cast<SummaryEmit *>(opaque);
    if (ctx.watch.in_flight) return false;
    ctx.attempted = true;
    const int status = send(HARNESS_SPLIT_CONTROL, ctx.self.downlink(ctx.watch.route),
        Job::summary(ctx.watch.id), message, ctx.self.scratch);
    check_ipc(status);
    return ctx.watch.in_flight = status == HARNESS_SPLIT_OK;
}

void DbActor::State::pump_publications()
{
    const auto queued = harness_split_summary_queue_change();
    if (publish_summaries && !harness_summary_has_publisher() && (recover_publications || queued != summary_queue_seen)) {
        if (!publish_at) publish_at = now + 4'000'000;
        if (due(publish_at)) {
            int consumed = 0;
            if (pg_committed(harness_session_publish_summaries(&consumed)) && consumed >= 0 && consumed < 128) {
                summary_queue_seen = queued;
                recover_publications = false;
                publish_at = 0;
            } else {
                // Yield between full batches and retry after a competing SQL publisher.
                publish_at = now + (consumed == 128 ? 1 : 4'000'000);
                due(publish_at);
            }
        }
    }
    const auto published = harness_split_summary_publication_change();
    if (published != summary_publication_seen) {
        summary_publication_seen = published;
        for (auto &w : watches) if (w) w->dirty = true;
    }
}

bool DbActor::State::pump_watches()
{
    unsigned used = 0;
    bool more = false;
    const auto credit = harness_split_credit(HARNESS_SPLIT_CONTROL);
    for (std::size_t visited = 0; visited < watches.size() && used < pump_turn; ++visited) {
        auto &slot = watches[watch_at++ % watches.size()];
        if (!slot) continue;
        auto &w = *slot;
        if (!w.started || !w.dirty || w.in_flight || !due(w.retry_at)) continue;
        auto *p = find_peer(w.route);
        if (!p || authority(*p, HARNESS_SPLIT_CLIENT) != BindingStatus::current) continue;
        if (w.wait_credit && *w.wait_credit == credit) continue;
        w.wait_credit.reset();
        ++used;
        if (!w.ending) {
            SummaryEmit emit{*this, w};
            switch (db.watch(p->authority.binding, w.projection, emit_summary, &emit)) {
            case Database::WatchResult::idle: w.dirty = false; continue;
            case Database::WatchResult::sent: more |= !w.in_flight; continue;
            case Database::WatchResult::blocked:
                if (!w.in_flight) {
                    if (emit.attempted) w.wait_credit = credit;
                    else w.retry_at = now + retry_delay; // interrupted SQL read, not an idle poll
                }
                continue;
            case Database::WatchResult::retired: w.ending = true; break;
            }
        }
        const int status = send(HARNESS_SPLIT_CONTROL, downlink(w.route),
            Job::end_watch(w.id), true);
        check_ipc(status);
        if (status == HARNESS_SPLIT_WAIT) w.wait_credit = credit;
        else slot.reset();
    }
    return more || used == pump_turn;
}

void DbActor::State::pump_cancels()
{
    for (auto &inf : handoff.slots) {
        if (!inf.cancel) continue;
        const int status = send(HARNESS_SPLIT_START, execution_route(inf.execution),
            Job::cancel_inference(inf.execution, inf.epoch), true);
        check_ipc(status);
        if (status != HARNESS_SPLIT_OK) break;
        inf = {};
    }
    for (auto &t : dispatch.slots) {
        if (t.cancel != Cancel::pending) continue;
        auto *p = find_peer(t.route);
        if (!p || authority(*p, HARNESS_SPLIT_RUNNER) != BindingStatus::current) continue;
        const int status = send(HARNESS_SPLIT_DISPATCH, downlink(t.route),
            Job::cancel_tool(t.attempt), true);
        check_ipc(status);
        if (status == HARNESS_SPLIT_WAIT) break;
        if (status == HARNESS_SPLIT_OK) t.cancel = Cancel::sent;
    }
}

bool DbActor::State::pump_credentials()
{
    for (unsigned i = 0; i != pump_turn; ++i) {
        HarnessSplitCredential key;
        HarnessSplitPart part;
        const int status = harness_split_credential_peek(&key, &part);
        check_ipc(status);
        if (status != HARNESS_SPLIT_OK) return false;
        auto &transfer = credential;
        transfer.header = {.version = 0, .status = HARNESS_CREDENTIAL_INVALID};
        bool material = false;
        if (key.generation == generation && !part.size) {
            transfer.header.status = harness_credential_load(key.owner, key.credential, &transfer.material);
            material = transfer.header.status == HARNESS_CREDENTIAL_OK;
            if (material) transfer.header.version = transfer.material.credential_version;
        } else if (key.generation == generation && part.size == sizeof(transfer.material)) {
            std::memcpy(&transfer.material, part.data, part.size);
            if (copy_id(key.owner) == copy_id(transfer.material.owner) &&
                copy_id(key.credential) == copy_id(transfer.material.credential_id) &&
                key.version && key.version == transfer.material.credential_version)
                transfer.header.status = harness_credential_update(&transfer.material, key.version, &transfer.header.version);
        }
        int sent = HARNESS_SPLIT_GONE;
        if (transfer.header.status != HARNESS_CREDENTIAL_UNUSABLE)
            sent = harness_split_credential_reply(&key, {&transfer,
                material ? sizeof(transfer) : sizeof(transfer.header)});
        harness_credential_cleanse(&transfer.material);
        if (sent != HARNESS_SPLIT_OK) harness_split_credential_consume(&key);
        check_ipc(sent);
        if (transfer.header.status == HARNESS_CREDENTIAL_UNUSABLE)
            throw std::runtime_error("Unusable RELMOOR credential store");
    }
    return true;
}

void DbActor::State::retire_inference(Inference &inference)
{
    const bool was_full = std::ranges::none_of(handoff.slots, [](const Inference &i) { return !i.execution; });
    inference = {};
    if (was_full) ready_work = true;
}

bool DbActor::State::pump_result()
{
    if (!due(retry_result)) return false;
    HarnessSplitView view;
    const int status = harness_split_peek(HARNESS_SPLIT_RESULT, &view);
    check_ipc(status);
    if (status != HARNESS_SPLIT_OK) return false;
    if (view.route.association || view.route.generation != generation)
        throw std::runtime_error("Invalid RELMOOR RESULT envelope");
    const auto execution = view.route.sequence;
    const auto find_inference = [&](std::uint32_t epoch) {
        return std::ranges::find_if(handoff.slots, [&](const Inference &i) {
            return i.execution == execution && i.epoch == epoch;
        });
    };
    if (!view.mailbox) {
        if (view.data.size != sizeof(std::uint32_t))
            throw std::runtime_error("Invalid RELMOOR RESULT receipt");
        const auto epoch = take_header<std::uint32_t>(view.data);
        const auto inf = find_inference(epoch);
        if (inf != handoff.slots.end()) retire_inference(*inf);
        harness_split_consume(HARNESS_SPLIT_RESULT);
        return view.queued > 1;
    }
    if (view.data.size != sizeof(FinalMetadata))
        throw std::runtime_error("Invalid RELMOOR RESULT metadata");
    const auto meta = take_header<FinalMetadata>(view.data);
    const auto inf = find_inference(meta.epoch);
    const bool local = inf != handoff.slots.end() && !inf->cancel;
    // The destination has no START slot for a forwarded result. PostgreSQL
    // checks the exact execution and epoch under the same locks as recovery.
    if (meta.forwarded || local) {
        HarnessSessionOutcome outcome;
        bool committed;
        if (meta.failure_kind || meta.model_size > sizeof(meta.model) || meta.detail_size > sizeof(meta.detail)) {
            constexpr std::string_view invalid = "Provider result failed without a valid detail.";
            const auto detail = meta.detail_size && meta.detail_size <= sizeof(meta.detail) ?
                std::string_view(meta.detail, meta.detail_size) : invalid;
            committed = pg_committed(harness_fail_inference(execution, meta.epoch, {detail.data(), detail.size()}, &outcome));
            if (committed && outcome == HARNESS_SESSION_INVALID)
                committed = pg_committed(harness_fail_inference(execution, meta.epoch, {invalid.data(), invalid.size()}, &outcome));
        } else {
            const HarnessFinalResult result{execution, meta.epoch,
                {static_cast<const char *>(view.output.data), view.output.size},
                {static_cast<const char *>(view.display.data), view.display.size}, {meta.model, meta.model_size},
                meta.usage, meta.openai_compatible, meta.has_calls};
            committed = pg_committed(finish_result(result, outcome));
        }
        if (!committed || outcome == HARNESS_SESSION_UNAVAILABLE) {
            // The mailbox remains DB-owned. Retrying exact epoch and
            // bytes is safe, and no alternate disposition is fabricated.
            retry_result = now + retry_delay;
            return false;
        }
        if (outcome != HARNESS_SESSION_OK && outcome != HARNESS_SESSION_STALE &&
            outcome != HARNESS_SESSION_INVALID)
            throw std::runtime_error("Unexpected RELMOOR provider-result disposition");
        if (!meta.forwarded) retire_inference(*inf);
    }
    retry_result = 0;
    harness_split_consume(HARNESS_SPLIT_RESULT);
    return view.queued > 1;
}

bool DbActor::State::pump_begin()
{
    if (!ready_work || !due(retry_begin)) return false;
    HarnessBeginBuffer buffer{};
    auto *free = offer_begin(buffer);
    if (!free) return false;
    HarnessBeginIntent intent;
    if (!pg_committed(harness_session_begin(&intent, buffer.metadata, HARNESS_BEGIN_METADATA_BYTES,
                                            buffer.input, InferenceHandoff::input_bytes))) {
        retry_begin = now + retry_delay;
        return false;
    }
    switch (intent.disposition) {
    case HARNESS_BEGIN_EMPTY: ready_work = false; return false;
    case HARNESS_BEGIN_BLOCKED: retry_begin = now + blocked_begin_delay; return false;
    case HARNESS_BEGIN_PROGRESS: return true;
    case HARNESS_BEGIN_INTENT: break;
    }
    handoff.publish(*free, intent, generation);
    return false;
}

bool DbActor::State::tick(std::uint64_t next, MonoTime time, bool combined)
{
    deadline.reset();
    handoff.published = false;
    if (!next || !harness_split_live()) return false;
    if (generation != next) reset(next);
    std::uint64_t stamp;
    if (!harness_identity_stamp(harness_split_identity_gen(), &stamp)) return false;
    now = time;
    prune();
    history_wake();
    ready_wake();
    bool more = pump_ingress(combined);
    pump_cancels();
    more |= pump_credentials();
    more |= pump_result();
    ready_wake();
    more |= pump_begin();
    history_wake();
    tool_wake();
    more |= pump_tools();
    history_wake();
    ready_wake();
    more |= pump_replay();
    pump_publications();
    more |= pump_watches();
    // A retry can first be armed during the current turn. Include it in
    // the sleep deadline even if its pump wasn't revisited this turn.
    due(retry_result);
    if (ready_work) due(retry_begin);
    for (const auto &p : peers) if (p.credit > 0 && p.tool_dirty) due(p.retry_tool);
    for (const auto &s : replay_delivery.slots) if (s.route.slot && s.dirty) due(s.retry_at);
    for (const auto &w : watches) if (w && w->dirty && !w->in_flight) due(w->retry_at);
    return more || (handoff.published && ready_work);
}

DbActor::DbActor(const HarnessIdentityLimits &limits, bool primary, MemoryContextData *parent)
    : arena_("harness DB actor", parent), state_(arena_.make<State>(limits, primary, arena_)) {}
DbActor::~DbActor() = default;

bool DbActor::tick(std::uint64_t generation, MonoTime now, bool combined) { return state_->tick(generation, now, combined); }
std::optional<MonoTime> DbActor::expiry() const noexcept { return state_->deadline; }

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
void DbActor::memory(HarnessWorkerMemory &out) const noexcept
{
    for (const auto &watch : state_->watches)
        if (watch) out.db_watch_retained += watch->memory.retained_bytes();
    const auto replay = state_->retained_replay.stats();
    out.db_replay_live = replay.live_bytes;
    out.db_replay_peak = replay.peak_bytes;
}
#endif

} // namespace harness::wire
