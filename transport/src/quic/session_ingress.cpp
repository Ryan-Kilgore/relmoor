#include "quic/session_peer.hpp"

namespace harness {
using namespace session_detail;

bool QuicSession::PeerState::expect(const Request &r, StreamId sid, bool retry) {
    if (find_pending(settlements, r.request_id()) != settlements.end()) return false;
    const auto found = find_pending(mutations, r.request_id());
    const auto type = r.body_case();
    if (found != mutations.end()) {
        if (!retry || found->stream != sid || found->request != type || found->replies >= mutation_records) return false;
        ++found->replies;
        return true;
    }
    // Bulk traffic never consumes the last Control correlation entries.
    if (mutations.size() >= max_correlations - (sid ? control_correlations : 0)) return false;
    Pending pending{id_of(r.request_id()), sid, response_to(type), type};
    if (type == Request::kAttachSession) {
        const auto &attach = r.attach_session();
        pending.scope = Pending::Scope{id_of(attach.session_id()), {}, attach.after_sequence()};
    } else if (type == Request::kDetachSession) {
        const auto &detach = r.detach_session();
        pending.scope = Pending::Scope{id_of(detach.session_id()), id_of(detach.attachment_id())};
    } else if (type == Request::kPrompt) pending.scope = Pending::Scope{id_of(r.prompt().session_id())};
    mutations.push_back(std::move(pending));
    return true;
}

bool QuicSession::PeerState::expect_settlement(const Completion &c, StreamId sid, const w::Attempt &attempt) {
    if (find_pending(mutations, c.request_id()) != mutations.end()) return false;
    const auto prior = find_pending(settlements, c.request_id());
    if (prior != settlements.end()) {
        // On a reconciling server exchange, an exact attempt can race its
        // original reply. Never let a different attempt inherit that ID.
        if (!session.server_ || prior->stream == sid || prior->attempt != attempt ||
            prior->replies >= mutation_records) return false;
        prior->stream = sid;
        ++prior->replies;
        return true;
    }
    if (settlements.size() == max_correlations) return false;
    settlements.push_back({id_of(c.request_id()), sid, Reply::kToolSettled, Request::BODY_NOT_SET, attempt});
    return true;
}

bool QuicSession::PeerState::response(StreamId sid, const Reply &m, bool remove) {
    auto &v = sid == 0 && (m.has_tool_settled() || (m.has_failure() &&
        find_pending(settlements, m.request_id()) != settlements.end())) ? settlements : mutations;
    const auto found = find_pending(v, m.request_id());
    if (found == v.end() || (&v == &mutations && found->stream != sid) ||
        (!m.has_failure() && found->reply != m.body_case()) ||
        (m.has_tool_settled() && (!found->attempt || !attempt_matches(m.tool_settled().ref(), *found->attempt)))) return false;
    if (const auto &scope = found->scope; scope) {
        if (m.has_session() && (m.session().session_id() != bytes(scope->session) ||
            (found->request == Request::kAttachSession && m.session().attachment_id().empty()) ||
            (!m.session().attachment_id().empty() && m.session().after_sequence() != scope->after))) return false;
        if (m.has_detached() && (m.detached().session_id() != bytes(scope->session) ||
            m.detached().attachment_id() != bytes(scope->attachment))) return false;
        if (m.has_admitted() && m.admitted().session_id() != bytes(scope->session)) return false;
    }
    if (remove && !--found->replies) erase(v, found);
    return true;
}

bool QuicSession::PeerState::room(const qt::Stream &s, std::size_t size) noexcept {
    if (!s.band) return session.control_room(connection.id, size);
    const auto tx = session.tx(connection.id, s.id);
    return tx && size <= tx->stream_bytes && size <= tx->association_bytes && tx->stream_records && tx->association_records;
}

std::optional<std::uint64_t> QuicSession::PeerState::send_reply(qt::Stream &s, const Reply &r, bool fin, Priority priority) {
    const auto *child = w::reply_child(r);
    if (!child) return {};
    const auto size = child->ByteSizeLong() + typed_header;
    if (size > (s.band ? identity.limits().max_frame_bytes() : w::max_control_body) || !room(s, framed_size(size))) return {};
    auto frame = typed_frame(r, *child, size);
    if (!frame) return {};
    session.transport_.queue(connection, s, std::move(*frame), fin, priority);
    return s.end;
}

std::optional<std::uint64_t> QuicSession::PeerState::send_control_failure(qt::Stream &s, const Reply &r) {
    using Failure = relmoor::wire::Failure;
    using Writer = google::protobuf::io::CodedOutputStream;
    const auto &original = r.failure();
    Failure scalars;
    scalars.set_kind(original.kind());
    scalars.set_retry_after_seconds(original.retry_after_seconds());
    scalars.set_retryable(original.retryable());
    if (original.has_min_available_sequence()) scalars.set_min_available_sequence(original.min_available_sequence());
    if (original.has_archived()) scalars.set_archived(original.archived());
    const auto scalar_size = scalars.ByteSizeLong();
    const auto size = static_cast<std::uint32_t>(utf8_prefix(original.detail(), 1024));
    constexpr std::uint32_t tag = (Failure::kDetailFieldNumber << 3) | 2; // length-delimited
    const auto body = typed_header + scalar_size + Writer::VarintSize32(tag) + Writer::VarintSize32(size) + size;
    if (body > w::max_control_body) return {};
    return send_body(s, body, [&](std::span<char> out) noexcept {
        out[0] = static_cast<char>(r.body_case());
        std::memcpy(out.data() + 1, r.request_id().data(), typed_header - 1);
        if (!serialize(scalars, out.subspan(typed_header, scalar_size))) return false;
        auto *detail = reinterpret_cast<std::uint8_t *>(out.data() + typed_header + scalar_size);
        detail = Writer::WriteVarint32ToArray(tag, detail);
        detail = Writer::WriteVarint32ToArray(size, detail);
        std::memcpy(detail, original.detail().data(), size);
        return true;
    }, false, Priority::critical);
}

std::optional<std::uint64_t> QuicSession::PeerState::send_child(qt::Stream &s, unsigned char opcode,
                                                                const google::protobuf::MessageLite &child, bool fin) {
    const auto size = child.ByteSizeLong() + 1;
    if (size > identity.limits().max_frame_bytes()) return {};
    return send_body(s, size, [&](std::span<char> out) noexcept {
        out[0] = static_cast<char>(opcode);
        return serialize(child, out.subspan(1));
    }, fin, Priority::live);
}

void QuicSession::PeerState::clear_preview(qt::Stream &s, WireStream &st) noexcept {
    if (auto *bound = std::get_if<SessionBound>(&st.phase)) {
        bound->preview.head = bound->preview.bytes.size();
    }
    preview_ready &= ~(std::uint64_t{1} << s.index);
    if (!preview_ready) connection.scheduler.datagram_ready &= ~qt::priority_bit(Priority::rpc);
}

void QuicSession::PeerState::discard_ready(qt::Stream &s, WireStream &st) noexcept {
    if (!st.ready) return;
    for (const auto &q : *st.ready) {
        retire_command(q);
        if (q.settlement) {
            const auto found = find_pending(settlements, bytes(*q.settlement));
            if (found != settlements.end() && !--found->replies) erase(settlements, found);
        }
        connection.input[s.band].remove(q.charge);
    }
    connection.resume[s.band] = true;
    st.ready.reset();
}

void QuicSession::PeerState::abandon(qt::Stream &s, WireStream &st) noexcept {
    const auto saved = st.preface();
    clear_preview(s, st);
    st.phase.emplace<Abandoned>(saved);
    st.close.fin = false;
    deadline(s.index, st, qt::never);
    st.refusal.reset();
    discard_ready(s, st);
    std::erase_if(mutations, [&](const Pending &q) { return q.stream == s.id; });
}

void QuicSession::PeerState::abort(qt::Stream &s, WireStream &st, Code why) noexcept {
    if (st.dropped()) return;
    abandon(s, st);
    st.close.reset = code(why);
    mark_notice(s.index, s.band);
    if (!s.receive_aborted) s.stop_pending = code(why);
    if (!s.fin_sent && !s.send_aborted) s.reset_pending = code(why);
}

bool QuicSession::PeerState::try_refusal(qt::Stream &s, WireStream &st) {
    const auto id = bytes(*st.refusal);
    refusal_reply.set_request_id(id.data(), id.size());
    auto &failure = *refusal_reply.mutable_failure();
    failure.set_kind(st.refusal_conflict ? relmoor::wire::Failure::CONFLICT : relmoor::wire::Failure::UNAVAILABLE);
    failure.set_retryable(!st.refusal_conflict);
    const bool terminal = s.band && !st.is_bound();
    const auto priority = !s.band ? Priority::critical : st.lane(StreamKind::rpc) ? Priority::rpc : Priority::live;
    if (!send_reply(s, refusal_reply, terminal, priority)) return false;
    session.refusal_ready_ = true;
    if (terminal) {
        if (const auto *rpc = std::get_if<RpcOpening>(&st.phase)) st.phase.emplace<RpcTerminal>(rpc->fin_seen);
        else if (std::holds_alternative<SessionOpening>(st.phase)) st.phase.emplace<SessionTerminal>();
    }
    st.refusal.reset();
    if (!s.band) connection.resume[0] = true;
    mark_notice(s.index, s.band);
    return true;
}

void QuicSession::PeerState::datagram_in(std::span<const char> payload) noexcept {
    if (!connection.datagram_authorized) return;
    if (const auto nonce = w::read_probe(payload, session.server_, true)) {
        if (session.server_) {
            if (!datagram_bucket.ready(monotonic_now())) return;
            datagram_bucket.spend();
        }
        if (!datagram_probes.full()) datagram_probes.push(*nonce);
        return;
    }
    if (session.server_ || !authorized(client) || preview_end - preview_begin == previews.size()) return;
    const auto preview = w::read_preview(payload);
    const auto *s = preview ? connection.find(preview->stream) : nullptr;
    const auto *st = s && wire[s->index] ? &*wire[s->index] : nullptr;
    const auto *bound = st ? std::get_if<SessionBound>(&st->phase) : nullptr;
    if (!bound || !bound->delivered || preview->as_of != *bound->delivered) return;
    auto &item = previews[preview_end++ % previews.size()];
    std::memcpy(item.bytes.data(), payload.data(), payload.size());
    item.size = payload.size();
}

void QuicSession::PeerState::expire_pongs(MonoTime now) noexcept {
    while (pong_count && pongs[pong_head].deadline <= now) {
        pong_head = (pong_head + 1) % pongs.size();
        --pong_count;
    }
    if (!pong_count) connection.scheduler.datagram_ready &= ~qt::priority_bit(Priority::critical);
}

std::span<const char> QuicSession::PeerState::peek_datagram(Priority priority, MonoTime now) noexcept {
    if (!connection.datagram_authorized) return {};
    if (priority == Priority::critical) {
        expire_pongs(now);
        return pong_count ? std::span<const char>{pongs[pong_head].bytes} : std::span<const char>{};
    }
    if (priority != Priority::rpc) return {};
    auto mask = std::rotr(preview_ready, int(preview_cursor));
    while (mask) {
        const auto index = (preview_cursor + unsigned(std::countr_zero(mask))) & 63U;
        mask &= mask - 1;
        auto *bound = std::get_if<SessionBound>(&wire[index]->phase);
        if (!bound || bound->preview.deadline <= now) {
            clear_preview(*connection.streams[index], *wire[index]);
            continue;
        }
        preview_cursor = index;
        auto &group = bound->preview;
        const auto *bytes = group.bytes.data() + group.head;
        const auto length = (std::size_t(static_cast<unsigned char>(bytes[0])) << 8) |
                             std::size_t(static_cast<unsigned char>(bytes[1]));
        return {bytes + 2, length};
    }
    return {};
}

void QuicSession::PeerState::consume_datagram(Priority priority) noexcept {
    if (priority == Priority::critical) {
        pong_head = (pong_head + 1) % pongs.size();
        --pong_count;
        if (!pong_count) connection.scheduler.datagram_ready &= ~qt::priority_bit(Priority::critical);
    } else if (priority == Priority::rpc) {
        auto &st = *wire[preview_cursor];
        auto *bound = std::get_if<SessionBound>(&st.phase);
        if (!bound) {
            clear_preview(*connection.streams[preview_cursor], st);
            return;
        }
        auto &group = bound->preview;
        const auto *bytes = group.bytes.data() + group.head;
        group.head += 2 + ((std::size_t(static_cast<unsigned char>(bytes[0])) << 8) |
                            std::size_t(static_cast<unsigned char>(bytes[1])));
        if (group.head == group.bytes.size()) clear_preview(*connection.streams[preview_cursor], st);
        preview_cursor = (preview_cursor + 1) & 63U;
    }
}

const char *QuicSession::PeerState::record(qt::Stream &s, WireStream &st, std::size_t charge, bool &queued) {
    const auto raw = st.rx.decoder.view();
    const auto span = std::span<const char>{raw.data(), raw.size()};
    const auto opcode = static_cast<unsigned char>(raw.front());
    const auto peer_notice = [&]<typename Message>(Message &&m, bool command = false, std::optional<w::Id> settlement = {}) {
        st.push({{Kind::record, connection.id, s.id, st.preface(), {}, std::forward<Message>(m)},
                 charge, command, settlement}, connection.owner.memory());
        mark_notice(s.index, s.band);
        queued = true;
    };
    if (!s.band && opcode == (session.server_ ? w::reliable_ping_opcode : w::reliable_pong_opcode)) {
        const auto nonce = w::read_probe(span, session.server_, false);
        if (!nonce || phase != Phase::authorized) return "invalid reliable probe";
        if (!suspended) reliable_probes.push(*nonce);
        return nullptr;
    }
    if (st.lane(StreamKind::tool)) {
        if (session.server_) {
            if (s.send_aborted || s.reset_pending || st.start_end > s.end - s.tx_pending ||
                std::holds_alternative<ToolComplete>(st.phase))
                return "tool opener not submitted or already complete";
            const auto runner_op = static_cast<w::RunnerToolOpcode>(opcode);
            if (runner_op == w::RunnerToolOpcode::receipt && raw.size() == 1) {
                if (const auto *granted = std::get_if<ToolGranted>(&st.phase)) {
                    const auto mode = granted->mode;
                    const auto attempt = granted->attempt;
                    st.phase.emplace<ToolOpen>(mode, attempt);
                } else if (!std::holds_alternative<ToolOpen>(st.phase)) {
                    return "tool receipt outside granted phase";
                }
                if (session.parser_.completion) peer_notice(std::monostate{});
                else {
                    RunnerRecord r;
                    r.mutable_receipt();
                    peer_notice(std::move(r));
                }
            } else if (runner_op == w::RunnerToolOpcode::chunk) {
                auto *open = std::get_if<ToolOpen>(&st.phase);
                const auto chunk = open ? w::read_raw_chunk(span, identity.limits().max_chunk_bytes()) : std::nullopt;
                if (!chunk || !chunk_allowed(*chunk, *open, identity.limits().max_chunk_bytes())) return "invalid raw tool chunk";
                advance(*open, *chunk);
                peer_notice(ServerIngress{st.rx.decoder.take()});
            } else if (runner_op == w::RunnerToolOpcode::completion) {
                auto *open = std::get_if<ToolOpen>(&st.phase);
                if (!open) return "invalid tool completion";
                RunnerRecord local;
                const auto parser = session.parser_;
                auto lease = parser.completion ? parser.completion(parser.context, raw.substr(1)) :
                    ParsedCompletion{nullptr, ControlLease{}};
                const auto *completion = parser.completion ? lease.get() :
                    w::parse_child(*local.mutable_completion(), raw.substr(1)) ? &local.completion() : nullptr;
                if (!completion || !completion_allowed(*completion, *open)) return "invalid tool completion";
                std::optional<w::Id> settlement;
                if (expects_settlement(*completion)) {
                    if (!expect_settlement(*completion, s.id, open->attempt)) return "tool completion correlation unavailable";
                    settlement = id_of(completion->request_id());
                }
                const auto mode = open->mode;
                const auto attempt = open->attempt;
                st.phase.emplace<ToolComplete>(mode, attempt);
                if (lease) peer_notice(ServerIngress{std::pmr::string(&connection.owner.memory()), Request::BODY_NOT_SET,
                                        settlement, {nullptr, ControlLease{}}, std::move(lease)}, false, settlement);
                else peer_notice(std::move(local), false, settlement);
            } else return "invalid runner opcode";
        } else {
            const auto server_op = static_cast<w::ServerToolOpcode>(opcode);
            if (const auto *awaiting = std::get_if<ToolAwaitingGrant>(&st.phase)) {
                if (server_op == w::ServerToolOpcode::dispatch && awaiting->mode == w::ToolMode::dispatch) {
                    relmoor::wire::ServerToolRecord r;
                    if (!w::parse_child(*r.mutable_dispatch(), raw.substr(1))) return "invalid dispatch";
                    if (!identity.scope(r.dispatch())) {
                        connection.application_error = code(Code::protocol_error);
                        return "misaddressed dispatch";
                    }
                    if (!dispatch_fields(r.dispatch(), identity, true)) return "invalid dispatch payload";
                    const auto mode = awaiting->mode;
                    const auto attempt = awaiting->attempt;
                    st.phase.emplace<ToolGranted>(mode, attempt);
                    peer_notice(std::move(r));
                } else if (server_op == w::ServerToolOpcode::reconcile_grant && raw.size() == 1 &&
                           awaiting->mode == w::ToolMode::reconcile) {
                    const auto mode = awaiting->mode;
                    const auto attempt = awaiting->attempt;
                    st.phase.emplace<ToolGranted>(mode, attempt);
                    st.push({{Kind::tool_ready, connection.id, s.id, st.preface()}, charge}, connection.owner.memory());
                    mark_notice(s.index, s.band);
                    queued = true;
                } else return "invalid tool opcode or phase";
            } else if (server_op == w::ServerToolOpcode::cancel) {
                const auto *attempt = st.tool_attempt();
                relmoor::wire::ToolCancel cancel;
                if (!attempt || !w::parse_child(cancel, raw.substr(1)) || !cancel.has_ref() ||
                    !attempt_matches(cancel.ref(), *attempt)) return "invalid cancel coordinates";
                peer_notice(std::move(cancel));
            } else return "invalid tool opcode or phase";
        }
        return nullptr;
    }
    if (opcode == w::stream_update_opcode && !session.server_) {
        if (auto *bound = std::get_if<SessionBound>(&st.phase)) {
            relmoor::wire::DurableEvent r;
            if (!w::parse_child(r, raw.substr(1)) || !event_fields(r, framed_size(raw.size())) ||
                r.sequence() != bound->event_cursor + 1) return "invalid durable event";
            bound->event_cursor = r.sequence();
            peer_notice(std::move(r));
            return nullptr;
        }
        if (std::holds_alternative<RpcWatching>(st.phase)) {
            relmoor::wire::SessionSummaryDelta r;
            if (!w::parse_child(r, raw.substr(1)) || !r.has_summary() || !summary(r.summary())) return "invalid summary update";
            peer_notice(std::move(r));
            return nullptr;
        }
    }
    const auto typed = w::read_typed(raw);
    if (!typed) return "invalid typed envelope";
    if (session.server_) {
        Request local;
        const auto parser = session.parser_;
        auto lease = parser.control ? parser.control(parser.context, raw) : ParsedControl{nullptr, ControlLease{}};
        const auto *parsed = parser.control ? lease.get() : w::parse_request(local, *typed) ? &local : nullptr;
        const auto preface = st.preface();
        if (!parsed || !preface || !request_fields(*parsed) || w::request_lane(*parsed) != preface->kind)
            return "invalid request or lane";
        const auto &r = *parsed;
        const auto type = r.body_case();
        if (r.has_hello()) {
            if (phase != Phase::negotiation || !within_negotiation()) {
                connection.application_error = code(Code::auth_failed);
                return "unexpected Hello";
            }
            hello_id = id_of(r.request_id());
            identity.offer(r.hello());
            phase = Phase::hello;
        } else {
            if (phase != Phase::authorized || (!r.has_server_status() && !(identity.roles() & client)))
                return "request outside authorized role";
            bool opening = false;
            bool session_lane = false;
            if (auto *so = std::get_if<SessionOpening>(&st.phase)) {
                session_lane = true;
                if (so->first != Request::BODY_NOT_SET || (type != Request::kAttachSession && type != Request::kOpenSession))
                    return "request outside lane phase";
                opening = true;
                so->first = type;
                so->first_id = id_of(r.request_id());
                deadline(s.index, st, qt::never);
            } else if (const auto *sb = std::get_if<SessionBound>(&st.phase)) {
                session_lane = true;
                if (type != Request::kCursorAck && type != Request::kDetachSession &&
                    (type != sb->first || r.request_id() != bytes(sb->first_id)))
                    return "request outside lane phase";
            } else if (auto *ro = std::get_if<RpcOpening>(&st.phase)) {
                if (ro->first != Request::BODY_NOT_SET) return "request outside lane phase";
                opening = true;
                ro->first = type;
                ro->first_id = id_of(r.request_id());
            } else if (!std::holds_alternative<ControlLane>(st.phase)) {
                return "request outside lane phase";
            }
            const auto pending = find_pending(mutations, r.request_id());
            const bool conflict = find_pending(settlements, r.request_id()) != settlements.end() ||
                (pending != mutations.end() && (pending->stream != s.id || pending->request != type));
            const bool reserve = opening && s.band && (session_lane || type == Request::kWatchSessions);
            // Refuse without handing the record to authority. For RPC, even this
            // response waits for the exact opening FIN.
            if (conflict || (s.band && (parked_count >= mutation_records || charge > mutation_bytes - parked_bytes)) ||
                (reserve && long_lived == long_lived_slots) || !expect(r, s.id, true)) {
                if (st.refusal) return "unconsumed request refusal";
                st.refusal = id_of(r.request_id());
                st.refusal_conflict = conflict;
                mark_notice(s.index, s.band);
                return nullptr;
            }
            if (reserve) { st.long_lived = true; ++long_lived; }
            if (s.band) { ++parked_count; parked_bytes += charge; }
        }
        if (lease) {
            auto body = !r.has_hello() && !r.has_server_status() ? st.rx.decoder.take() : std::pmr::string(&connection.owner.memory());
            peer_notice(ServerIngress{std::move(body), type, {}, std::move(lease)}, s.band);
        } else peer_notice(std::move(local), s.band);
        return nullptr;
    }
    Reply r;
    if (!w::parse_reply(r, *typed) || !reply_fields(r)) return "invalid reply";
    if (phase == Phase::hello && !s.band && r.request_id() == bytes(hello_id) && within_negotiation()) {
        if (r.has_welcome() && identity.accepts(r.welcome()) && (!(r.welcome().capabilities() & w::cap_datagram) || native_datagrams())) {
            identity.select(r.welcome());
            phase = Phase::welcome;
        } else if (!r.has_failure()) {
            connection.application_error = code(Code::auth_failed);
            return "invalid Welcome";
        }
    } else {
        if (phase != Phase::authorized || st.is_terminal() || st.start_end > s.end - s.tx_pending || !response(s.id, r, false))
            return "unexpected reply route or phase";
        if (const auto *rpc = std::get_if<RpcOpening>(&st.phase)) {
            if (r.has_session() && !r.session().attachment_id().empty()) return "second or attached RPC reply";
            const bool fin_seen = rpc->fin_seen;
            if (r.has_watch_started()) st.phase.emplace<RpcWatching>(fin_seen);
            else {
                st.phase.emplace<RpcTerminal>(fin_seen);
                deadline(s.index, st, monotonic_now() + negotiation);
            }
        } else if (std::holds_alternative<RpcWatching>(st.phase)) {
            return "second or attached RPC reply";
        } else if (const auto *so = std::get_if<SessionOpening>(&st.phase)) {
            if (!r.has_session() && !r.has_failure()) return "missing Session opening reply";
            const bool bound = r.has_session() && !r.session().attachment_id().empty();
            if (bound) {
                const auto first = so->first;
                const auto first_id = so->first_id;
                st.phase.emplace<SessionBound>(first, first_id, r.session().after_sequence(), 0,
                                               std::nullopt, PreviewGroup(connection.owner.memory()));
            } else {
                st.phase.emplace<SessionTerminal>();
            }
        } else if (std::holds_alternative<SessionBound>(st.phase)) {
            if (r.has_detached()) st.phase.emplace<SessionTerminal>();
        }
        response(s.id, r, true);
    }
    peer_notice(std::move(r));
    return nullptr;
}

qt::Connection::Read QuicSession::PeerState::read(qt::StreamAddress address, std::span<const char> &in, qt::Credit &used) {
    auto &s = *connection.streams[address.index];
    auto &st = state(address.index);
    const auto malformed = [&](const char *reason, std::size_t credit = 0) -> qt::Connection::Read {
        if (!s.band || connection.application_error) return {0, reason};
        abort(s, st, Code::stream_invalid_frame);
        in = {}; // Abort returns any uncredited suffix as connection credit.
        return {credit, nullptr};
    };
    if (st.dropped()) { in = {}; return {0, nullptr}; }
    if (!s.bidi() || (s.band && (session.server_ ? (s.local ? !st.lane(StreamKind::tool) : (s.id & 3) != 0) :
        (s.local ? !st.has_preface() : (s.id & 3) != 1)))) return malformed("illegal QUIC stream initiator");
    if (s.band && phase != Phase::authorized) {
        if (!session.server_ && phase == Phase::welcome) { st.rx.held = true; return {0, nullptr}; }
        return {0, "data before authenticated Welcome"};
    }
    st.rx.held = false;
    std::size_t credit = 0;
    if (auto *awaiting = std::get_if<AwaitingPreface>(&st.phase)) {
        if (in.empty()) return {0, nullptr};
        const auto kind = awaiting->header_size ? awaiting->header[0] : in.front();
        const auto needed = kind == 0 ? 4U : kind == 1 || kind == 4 ? 1U : kind == 2 ? 66U : 0U;
        if (!needed || (!s.band ? kind != 0 : (session.server_ ? kind != 1 && kind != 4 : kind != 2)))
            return malformed("invalid lane preface");
        const auto n = std::min(needed - awaiting->header_size, in.size());
        std::memcpy(awaiting->header.data() + awaiting->header_size, in.data(), n);
        awaiting->header_size += n;
        in = in.subspan(n);
        w::Preface p;
        std::size_t consumed;
        const auto result = w::read_preface(std::span(awaiting->header).first(awaiting->header_size), p, consumed);
        if (result == w::Parse::incomplete) return {0, nullptr};
        if (result != w::Parse::complete) return malformed("invalid preface bytes");
        if (s.band && !(identity.roles() & (p.kind == StreamKind::tool ? runner : client)))
            return malformed("preface outside verified role");
        const auto header_bytes = awaiting->header_size;
        switch (p.kind) {
        case StreamKind::control: st.phase.emplace<ControlLane>(); break;
        case StreamKind::session: st.phase.emplace<SessionOpening>(); break;
        case StreamKind::rpc: st.phase.emplace<RpcOpening>(); break;
        case StreamKind::tool: st.phase.emplace<ToolAwaitingGrant>(p.mode, p.attempt); break;
        }
        if (session.server_ && (p.kind == StreamKind::rpc || p.kind == StreamKind::session))
            deadline(s.index, st, monotonic_now() + negotiation);
        credit += header_bytes;
    }
    if (session.server_) {
        if (const auto *so = std::get_if<SessionOpening>(&st.phase);
            so && so->first == Request::BODY_NOT_SET && monotonic_now() >= st.deadline)
            return malformed("Session opening deadline", credit);
    }
    const auto trailing_forbidden = [&]() noexcept {
        if (session.server_) {
            if (const auto *ro = std::get_if<RpcOpening>(&st.phase)) return ro->first != Request::BODY_NOT_SET;
            return std::holds_alternative<RpcWatching>(st.phase) || std::holds_alternative<RpcTerminal>(st.phase);
        }
        return st.is_terminal();
    };
    if (!in.empty() && trailing_forbidden()) return malformed("trailing bytes after terminal record", credit);
    do {
        if (!s.band && phase == Phase::welcome) { st.rx.held = true; return {credit, nullptr}; }
        // Leave the next prefix unconsumed until the Control slot is released.
        if (!s.band && st.rx.decoder.at_boundary() &&
            (st.refusal || (authorized() && reliable_probes.full()))) return {credit, nullptr};
        const auto before = in.size();
        const auto max = s.band ? identity.limits().max_frame_bytes() : w::max_control_body;
        const auto r = st.rx.decoder.read(in, remaining(rx_bytes[s.band], used.bytes), used.records < rx_records[s.band], max);
        if (r.admitted) { used.add(r.admitted); st.rx.admitted = true; }
        const auto n = before - in.size();
        if (r.result == w::Parse::invalid) return malformed("invalid record length", credit);
        if (st.rx.admitted) credit += n + std::exchange(st.rx.prefix_credit, 0);
        else st.rx.prefix_credit += n;
        st.rx.blocked = r.result == w::Parse::blocked;
        if (r.result != w::Parse::complete) return {credit, nullptr};
        const auto charge = st.rx.decoder.view().size();
        st.rx.admitted = false;
        bool queued = false;
        const auto *error = record(s, st, charge, queued);
        st.rx.decoder.discard();
        if (!queued) { used.remove(charge); connection.resume[s.band] = true; }
        if (error) return malformed(error, credit);
        if (!in.empty() && ((session.server_ && st.lane(StreamKind::rpc)) || (!session.server_ && st.is_terminal())))
            return malformed("trailing bytes after terminal record", credit);
    } while (!in.empty());
    return {credit, nullptr};
}

qt::Connection::End QuicSession::PeerState::end(qt::StreamAddress a) noexcept {
    auto &s = *connection.streams[a.index];
    auto &st = state(a.index);
    if (!s.band) return {false, "premature Control FIN"};
    if (st.dropped()) return {false, nullptr};
    const bool valid_fin = [&]() noexcept {
        if (!st.has_preface() || !st.rx.decoder.at_boundary()) return false;
        if (st.lane(StreamKind::rpc)) {
            if (monotonic_now() >= st.deadline) return false;
            if (const auto *ro = std::get_if<RpcOpening>(&st.phase))
                return session.server_ && ro->first != Request::BODY_NOT_SET;
            return std::holds_alternative<RpcWatching>(st.phase) || std::holds_alternative<RpcTerminal>(st.phase);
        }
        if (st.lane(StreamKind::session)) {
            return session.server_ ? std::holds_alternative<SessionTerminal>(st.phase)
                                   : (std::holds_alternative<SessionBound>(st.phase) ||
                                      std::holds_alternative<SessionTerminal>(st.phase));
        }
        if (st.lane(StreamKind::tool)) {
            return session.server_ || !std::holds_alternative<ToolAwaitingGrant>(st.phase);
        }
        return true;
    }();
    if (!valid_fin) {
        abort(s, st, Code::stream_invalid_frame);
        return {false, nullptr};
    }
    deadline(s.index, st, qt::never);
    st.mark_rpc_fin();
    st.close.fin = true;
    mark_notice(a.index, a.band);
    return {false, nullptr};
}

const qt::Callbacks QuicSession::callbacks_{
    .room = [](void *ctx) { return static_cast<QuicSession *>(ctx)->lifecycle_.size() < lifecycle_limit; },
    .create = [](void *ctx, qt::Transport &transport, Peer id) {
        auto *state = std::pmr::polymorphic_allocator<PeerState>(&transport.memory()).new_object<PeerState>(
            *static_cast<QuicSession *>(ctx), transport, id);
        return qt::OwnedPeer(&state->connection);
    },
    .destroy = [](qt::Connection &peer) noexcept {
        std::pmr::polymorphic_allocator<PeerState>(&peer.owner.memory()).delete_object(&PeerState::of(peer));
    },
    .connected = [](qt::Connection &peer) {
        PeerState::of(peer).session.lifecycle_.push_back({Kind::connected, peer.id});
    },
    .disconnected = [](qt::Connection &peer, const char *reason) {
        auto &p = PeerState::of(peer);
        auto &ready = p.session.lifecycle_;
        std::erase_if(ready, [&](const Notice &n) { return n.peer == peer.id; });
        ready.push_back({Kind::disconnected, peer.id, -1, {}, peer.application_error, {}, reason});
        for (auto &slot : p.wire) slot.reset();
        p.notice_ready = {};
        p.reliable_probes.count = p.datagram_probes.count = p.pong_count = 0;
        p.deadline_ready = p.preview_ready = 0;
        p.preview_read = p.preview_end;
        peer.datagram_authorized = false;
        peer.scheduler.datagram_ready = 0;
    },
    .read = [](qt::Connection &peer, qt::StreamAddress address, std::span<const char> &bytes, qt::Credit &used) {
        return PeerState::of(peer).read(address, bytes, used);
    },
    .waiting = [](const qt::Connection &peer, unsigned slot) noexcept {
        const auto &s = PeerState::of(peer).wire[slot];
        return s && (s->rx.blocked || s->rx.held);
    },
    .idle = [](const qt::Connection &peer, unsigned slot) noexcept {
        const auto &s = PeerState::of(peer).wire[slot];
        return !s || (s->rx.decoder.at_boundary() && !s->queued() && !s->rx.held && !s->refusal && !s->close.any_notice());
    },
    .finish = [](qt::Connection &peer, qt::StreamAddress address) noexcept {
        return PeerState::of(peer).end(address);
    },
    .reset = [](qt::Connection &peer, qt::StreamAddress address, std::uint64_t app_error) noexcept -> const char * {
        if (!address.band) return "Control receive reset";
        auto &p = PeerState::of(peer);
        auto &st = p.state(address.index);
        auto &s = *peer.streams[address.index];
        if (!st.dropped()) {
            p.abandon(s, st);
            st.close.reset = app_error;
            if (!s.fin_sent && !s.send_aborted) s.reset_pending = app_error;
        }
        p.mark_notice(address.index, address.band);
        return nullptr;
    },
    .closed = [](qt::Connection &peer, qt::StreamAddress address, std::optional<std::uint64_t> app_error) noexcept -> const char * {
        if (!address.band) return "Control stream closed";
        auto &p = PeerState::of(peer);
        auto &st = p.state(address.index);
        auto &s = *peer.streams[address.index];
        if (app_error) {
            p.abandon(s, st);
            if (!s.received_fin) s.stop_pending = *app_error;
        }
        st.close.closed = true;
        st.close.close_code = app_error;
        p.mark_notice(address.index, address.band);
        return nullptr;
    },
    .write_stopped = [](qt::Connection &peer, qt::StreamAddress address) noexcept -> const char * {
        if (!address.band) return "Control send stopped";
        auto &p = PeerState::of(peer);
        auto &st = p.state(address.index);
        auto &s = *peer.streams[address.index];
        if (!st.dropped()) {
            p.abandon(s, st);
            st.close.stopped = true;
            if (!s.receive_aborted && !s.fin_delivered) s.stop_pending = code(Code::stream_aborted);
        }
        p.mark_notice(address.index, address.band);
        return nullptr;
    },
    .discard = [](qt::Connection &peer, qt::StreamAddress address, qt::Credit &used) noexcept {
        auto &s = PeerState::of(peer).wire[address.index];
        if (!s) return;
        if (const auto charge = s->rx.decoder.discard()) used.remove(charge);
        s->rx.clear();
    },
    .retire = [](qt::Connection &peer, unsigned slot) noexcept {
        auto &p = PeerState::of(peer);
        const auto sid = peer.streams[slot]->id;
        std::erase_if(p.mutations, [&](const Pending &q) { return q.stream == sid; });
        if (p.wire[slot] && p.wire[slot]->long_lived) --p.long_lived;
        p.wire[slot].reset();
        const auto bit = ~(std::uint64_t{1} << slot);
        p.preview_ready &= bit;
        if (!p.preview_ready) peer.scheduler.datagram_ready &= ~qt::priority_bit(Priority::rpc);
        p.deadline_ready &= bit;
        for (auto &ready : p.notice_ready) ready &= bit;
    },
    .read_datagram = [](qt::Connection &peer, std::span<const char> bytes) noexcept {
        PeerState::of(peer).datagram_in(bytes);
    },
    .peek_datagram = [](qt::Connection &peer, Priority priority, MonoTime now) noexcept {
        return PeerState::of(peer).peek_datagram(priority, now);
    },
    .consume_datagram = [](qt::Connection &peer, Priority priority) noexcept {
        PeerState::of(peer).consume_datagram(priority);
    },
};
} // namespace harness
