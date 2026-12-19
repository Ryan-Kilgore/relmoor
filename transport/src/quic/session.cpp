#include "quic/session_peer.hpp"

#include <stdexcept>

namespace harness {
using namespace session_detail;

qt::Config QuicSession::transport_config(bool server, Config c) {
    const auto limit = [](unsigned n, unsigned ceiling) {
        if (n == Config::automatic) return ceiling;
        if (n > ceiling) throw std::invalid_argument("HARNESS-LANES stream ceiling");
        return n;
    };
    const auto peer_bidi = limit(c.peer_bidi, server ? client_slots : runner_slots);
    const auto local_bidi = limit(c.local_bidi, server ? runner_slots : client_slots);
    if (!(server ? peer_bidi : local_bidi)) throw std::invalid_argument("HARNESS-LANES requires one Control stream");
    qt::Config config{w::alpn, peer_bidi, true, limit(c.peer_uni, 0), local_bidi,
                      limit(c.local_uni, 0), c.active_associations, c.draining_associations,
                      code(Code::protocol_error), true, flow_reserve, &callbacks_, this, c.memory};
    config.datagrams = c.datagrams;
    return config;
}

QuicSession::QuicSession(Reactor &r, bool server) : QuicSession(r, server, Config{}) {}
QuicSession::QuicSession(Reactor &r, bool server, Config c)
    : server_(server), parser_(c.parser), lifecycle_(c.memory),
      transport_(r, server, transport_config(server, c))
{}
QuicSession::~QuicSession() = default;

QuicSession::PeerState *QuicSession::live(Peer id) noexcept {
    auto *p = transport_.peer(id);
    return p && p->connected && !p->down ? &PeerState::of(*p) : nullptr;
}

void QuicSession::pump(MonoTime now) {
    for (const auto &peer : transport_.associations()) if (peer && peer->connected && !peer->down) {
        auto &p = PeerState::of(*peer);
        p.preview_begin = p.preview_read;
        p.expire_pongs(now);
        if (p.phase != PeerState::Phase::authorized && now >= peer->started + negotiation) {
            close(peer->id, Code::auth_failed);
            continue;
        }
        auto mask = p.deadline_ready;
        while (mask) {
            const auto index = std::countr_zero(mask);
            mask &= mask - 1;
            auto &st = *p.wire[index];
            if (now >= st.deadline) p.abort(*peer->streams[index], st, Code::stream_invalid_frame);
        }
        mask = p.preview_ready;
        while (mask) {
            const auto index = std::countr_zero(mask);
            mask &= mask - 1;
            auto &st = *p.wire[index];
            if (const auto *bound = std::get_if<SessionBound>(&st.phase); !bound || now >= bound->preview.deadline)
                p.clear_preview(*peer->streams[index], st);
        }
    }
    transport_.pump(now);
}

std::optional<MonoTime> QuicSession::expiry() const noexcept {
    if (refusal_ready_) return monotonic_now();
    auto when = transport_.expiry().value_or(qt::never);
    for (const auto &peer : transport_.associations()) if (peer && peer->connected && !peer->down) {
        const auto &p = PeerState::of(*peer);
        if (p.phase != PeerState::Phase::authorized) when = std::min(when, peer->started + negotiation);
        if (server_ && !p.suspended && p.reliable_probes.count)
            when = std::min(when, p.reliable_bucket.refill_deadline());
        auto deadlines = p.deadline_ready;
        while (deadlines) {
            when = std::min(when, p.wire[std::countr_zero(deadlines)]->deadline);
            deadlines &= deadlines - 1;
        }
        if (p.pong_count) when = std::min(when, p.pongs[p.pong_head].deadline);
        auto mask = p.preview_ready;
        while (mask) {
            const auto index = std::countr_zero(mask);
            if (const auto *bound = std::get_if<SessionBound>(&p.wire[index]->phase))
                when = std::min(when, bound->preview.deadline);
            mask &= mask - 1;
        }
    }
    return when == qt::never ? std::nullopt : std::optional{when};
}

std::optional<QuicSession::Notice> QuicSession::take_if(Permit permit, void *opaque) {
    refusal_ready_ = false;
    if (!lifecycle_.empty()) {
        auto n = std::move(lifecycle_.front());
        lifecycle_.pop_front();
        return n;
    }
    const auto &peers = transport_.associations();
    for (std::size_t i = 0; i < peers.size(); ++i) {
        const auto j = (notice_cursor_ + i) % peers.size();
        auto *p = peers[j] ? &PeerState::of(*peers[j]) : nullptr;
        if (!p || p->connection.down) continue;
        if (!p->suspended) {
            const auto probe = [&](ProbeQueue &q, bool datagram) -> std::optional<Notice> {
                if (!q.count || (!datagram && server_ && !p->reliable_bucket.ready(monotonic_now()))) return {};
                Notice n{Kind::record, p->connection.id, 0, w::Preface{}, {}, Probe{q.nonces[q.head], datagram}};
                if (permit && !permit(opaque, n)) return {};
                q.pop();
                if (!datagram) {
                    if (server_) p->reliable_bucket.spend();
                    p->connection.resume[0] = true;
                }
                notice_cursor_ = j + 1;
                return n;
            };
            if (auto n = probe(p->reliable_probes, false)) return n;
            if (auto n = probe(p->datagram_probes, true)) return n;
        }
        const auto pop = [&](WireStream &st, qt::Stream &s) -> std::optional<Notice> {
            // A refusal is a response, not a notice. It cannot run ahead of
            // the opening FIN on a one-request stream.
            if (p->suspended || st.is_rpc_waiting_for_fin(server_)) return {};
            if (!st.queued()) {
                if (st.refusal) p->try_refusal(s, st);
                return {};
            }
            auto &item = st.ready->front();
            if (permit && !permit(opaque, item.notice)) return {};
            if (!server_) {
                if (auto *bound = std::get_if<SessionBound>(&st.phase)) {
                    if (const auto *d = std::get_if<relmoor::wire::DurableEvent>(&item.notice.record))
                        bound->delivered = d->sequence();
                    else if (const auto *r = std::get_if<Reply>(&item.notice.record);
                             !bound->delivered && r && r->has_session() && !r->session().attachment_id().empty())
                        bound->delivered = r->session().after_sequence();
                }
            }
            p->retire_command(item);
            auto n = std::move(item.notice);
            transport_.retire_record(p->connection.id, s.band, s.id, item.charge, 0);
            st.ready->pop_front();
            p->mark_notice(s.index, s.band);
            notice_cursor_ = j + 1;
            return n;
        };
        const auto control = [&]() -> std::optional<Notice> {
            if (!p->notice_ready[0]) return {};
            const auto slot = unsigned(std::countr_zero(p->notice_ready[0]));
            if (auto n = pop(*p->wire[slot], *p->connection.streams[slot])) {
                p->control_turn = false;
                return n;
            }
            return {};
        };
        if (p->control_turn) if (auto n = control()) return n;
        auto mask = std::rotr(p->notice_ready[1], int(p->data_cursor));
        while (mask) {
            const auto slot = (p->data_cursor + unsigned(std::countr_zero(mask))) & 63U;
            mask &= mask - 1;
            auto &s = p->connection.streams[slot];
            auto &st = p->wire[slot];
            const auto event = [&](Kind kind, std::optional<std::uint64_t> c = {}) -> Notice {
                p->mark_notice(slot, 1);
                p->data_cursor = (slot + 1) & 63U;
                p->control_turn = true;
                notice_cursor_ = j + 1;
                return {kind, p->connection.id, s->id, st->preface(), c};
            };
            if (auto reset = std::exchange(st->close.reset, std::nullopt)) return event(Kind::reset, reset);
            if (std::exchange(st->close.stopped, false)) return event(Kind::stopped, st->close.close_code);
            if (st->close.closed && st->close.close_code) {
                st->close.closed = false;
                return event(Kind::closed, st->close.close_code);
            }
            if (st->queued() || st->refusal) {
                if (p->authorized()) if (auto n = pop(*st, *s)) {
                    p->data_cursor = (slot + 1) & 63U;
                    p->control_turn = true;
                    return n;
                }
                if (st->queued() || st->refusal) continue;
            }
            if (std::exchange(st->close.fin, false)) return event(Kind::fin);
            if (std::exchange(st->close.closed, false)) return event(Kind::closed);
        }
        if (!p->control_turn) if (auto n = control()) return n;
    }
    return {};
}

std::optional<QuicSession::Datagram> QuicSession::take_datagram() noexcept {
    const auto &peers = transport_.associations();
    for (std::size_t i = 0; i < peers.size(); ++i) {
        const auto j = (datagram_cursor_ + i) % peers.size();
        if (!peers[j] || !peers[j]->datagram_authorized) continue;
        auto &p = PeerState::of(*peers[j]);
        if (p.preview_read == p.preview_end) continue;
        const auto &item = p.previews[p.preview_read++ % p.previews.size()];
        datagram_cursor_ = j + 1;
        return Datagram{p.connection.id, std::span(item.bytes).first(item.size)};
    }
    return {};
}

bool QuicSession::exporter(Peer id, const w::Id &binding, w::Digest &out) noexcept {
    auto *p = live(id);
    return p && (!server_ || (p->phase != PeerState::Phase::negotiation && binding == p->identity.binding())) &&
           (p->phase == PeerState::Phase::authorized || p->within_negotiation()) &&
           p->connection.tls.exporter("EXPORTER-Core3-v2-Pairing", binding, out);
}

std::optional<std::uint64_t> QuicSession::authorize(Peer id, const Reply &r) {
    auto *p = live(id);
    if (!server_ || !p || p->phase != PeerState::Phase::hello || p->suspended || !p->within_negotiation() ||
        !r.has_welcome() || r.request_id() != bytes(p->hello_id) || !p->identity.accepts(r.welcome()) ||
        ((r.welcome().capabilities() & w::cap_datagram) && !p->native_datagrams())) return {};
    auto *s = p->connection.find(0);
    if (!s) return {};
    const auto offset = p->send_reply(*s, r, false, Priority::critical);
    if (!offset) return {};
    p->identity.select(r.welcome());
    p->welcome_end = *offset;
    p->phase = PeerState::Phase::authorized;
    p->datagram_authority();
    return offset;
}

bool QuicSession::authorize(Peer id, const relmoor::wire::Welcome &m) {
    auto *p = live(id);
    if (server_ || !p || p->phase != PeerState::Phase::welcome || p->suspended || !p->within_negotiation() ||
        !p->identity.matches(m)) return false;
    p->phase = PeerState::Phase::authorized;
    p->connection.resume = {true, true};
    p->datagram_authority();
    return true;
}

void QuicSession::suspend(Peer id, bool suspended) noexcept {
    auto *p = live(id);
    if (!p || p->suspended == suspended) return;
    p->suspended = suspended;
    p->datagram_authority();
    if (suspended) {
        p->reliable_probes.count = p->datagram_probes.count = p->pong_count = 0;
        p->preview_read = p->preview_end;
        p->preview_ready = 0;
        p->connection.scheduler.datagram_ready = 0;
    } else p->connection.resume[0] = true;
}

void QuicSession::close(Peer id, Code why) { transport_.close(id, code(why)); }

bool QuicSession::control_room(Peer id, std::size_t size) noexcept {
    auto *p = live(id);
    const auto *s = p ? p->connection.find(0) : nullptr;
    return s && transport_.stream_room(*s, size) && p->connection.output[0].room(0, size);
}

bool QuicSession::datagrams(Peer id) noexcept {
    const auto *p = live(id);
    return p && p->native_datagrams();
}

bool QuicSession::datagram_authorized(Peer id) noexcept {
    const auto *p = live(id);
    return p && p->connection.datagram_authorized;
}

bool QuicSession::send_probe(Peer id, std::uint64_t nonce, bool datagram) {
    auto *p = live(id);
    if (!p || !p->authorized()) return false;
    if (datagram) {
        if (!p->connection.datagram_authorized) return false;
        const auto now = monotonic_now();
        p->expire_pongs(now);
        if (p->pong_count == p->pongs.size()) return false;
        auto &entry = p->pongs[(p->pong_head + p->pong_count) % p->pongs.size()];
        if (w::write_probe(nonce, server_, true, entry.bytes) != entry.bytes.size()) return false;
        entry.deadline = now + ephemeral_ttl;
        ++p->pong_count;
        p->connection.scheduler.datagram_ready |= qt::priority_bit(Priority::critical);
        return true;
    }
    auto *s = p->connection.find(0);
    return s && p->send_body(*s, 9, [&](std::span<char> out) noexcept {
        return w::write_probe(nonce, server_, false, out) == out.size();
    }, false, Priority::critical).has_value();
}

std::optional<QuicSession::Sent> QuicSession::send(Peer id, const Request &r, std::optional<StreamId> supplied) {
    auto *p = live(id);
    if (server_ || !p || p->suspended || !request_fields(r)) return {};
    const auto lane = w::request_lane(r);
    const auto *child = w::request_child(r);
    if (!lane || !child) return {};
    const auto body = child->ByteSizeLong() + typed_header;
    const auto is_control = *lane == StreamKind::control;
    if (body > (is_control ? w::max_control_body : p->identity.limits().max_frame_bytes())) return {};
    std::array<char, w::max_preface> scratch;
    const w::Preface preface{*lane};
    if (r.has_hello()) {
        if ((supplied && *supplied != 0) || p->phase != PeerState::Phase::negotiation || !p->within_negotiation() ||
            ((r.hello().capabilities() & w::cap_datagram) && !p->native_datagrams())) return {};
        const auto prefix = preface_view(preface, scratch);
        if (!p->connection.output[0].room(0, prefix.size() + framed_size(body))) return {};
        auto frame = p->typed_frame(r, *child, body, prefix);
        if (!frame) return {};
        auto *s = transport_.open(p->connection, qt::Transport::Direction::bidi);
        if (!s || s->id != 0) return {};
        transport_.queue(p->connection, *s, std::move(*frame), false, Priority::critical);
        p->state(s->index).phase.emplace<ControlLane>();
        p->hello_id = id_of(r.request_id());
        p->identity.offer(r.hello());
        p->phase = PeerState::Phase::hello;
        return Sent{0, s->end};
    }
    if (!p->authorized(r.has_server_status() ? 0U : unsigned(client))) return {};
    const bool rpc = *lane == StreamKind::rpc, session = *lane == StreamKind::session;
    const bool long_lived = session || r.has_watch_sessions();
    const bool opening = !is_control && !supplied;
    auto *s = opening ? nullptr : p->connection.find(is_control ? 0 : *supplied);
    if (is_control && supplied && *supplied != 0) return {};
    if (opening) {
        const auto credit = transport_.credit(p->connection, qt::Transport::Direction::bidi);
        if (!credit || (long_lived && p->long_lived == long_lived_slots) ||
            (session && !r.has_attach_session() && !r.has_open_session()) ||
            framed_size(body) + 1 > p->bulk_room() || !p->bulk_slots()) return {};
    } else {
        if (!s || !p->room(*s, framed_size(body)) || rpc) return {};
        const auto &st = p->wire[s->index];
        if (!st || st->dropped()) return {};
        if (is_control) {
            if (!std::holds_alternative<ControlLane>(st->phase)) return {};
        } else if (session) {
            const auto *bound = std::get_if<SessionBound>(&st->phase);
            if (!bound || (r.body_case() != Request::kCursorAck && r.body_case() != Request::kDetachSession &&
                           (r.body_case() != bound->first || r.request_id() != bytes(bound->first_id))))
                return {};
        } else return {};
    }
    const auto prefix = opening ? preface_view(preface, scratch) : std::string_view{};
    auto frame = p->typed_frame(r, *child, body, prefix);
    if (!frame || !p->expect(r, s ? s->id : -1, false)) return {};
    if (opening) {
        s = transport_.open(p->connection, qt::Transport::Direction::bidi);
        if (!s) { p->mutations.pop_back(); return {}; }
        p->mutations.back().stream = s->id;
        auto &st = p->state(s->index);
        if (session) st.phase.emplace<SessionOpening>(r.body_case(), id_of(r.request_id()));
        else st.phase.emplace<RpcOpening>(r.body_case(), id_of(r.request_id()), false);
        if (long_lived) { st.long_lived = true; ++p->long_lived; }
    }
    transport_.queue(p->connection, *s, std::move(*frame), rpc,
                     is_control ? Priority::critical : rpc ? Priority::rpc : Priority::live);
    if (opening) p->wire[s->index]->start_end = s->end;
    return Sent{s->id, s->end};
}

std::optional<std::uint64_t> QuicSession::send(Peer id, StreamId sid, const Reply &r, bool fin) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!server_ || !s || !p->authorized() || r.has_welcome() || !reply_fields(r) || !p->response(sid, r, false)) return {};
    auto &st = p->state(s->index);
    if (st.dropped() || st.is_terminal()) return {};

    bool terminal = false;
    bool bind = false;
    bool watch = false;
    Priority priority = Priority::live;
    if (std::holds_alternative<ControlLane>(st.phase)) {
        priority = Priority::critical;
    } else if (std::holds_alternative<SessionOpening>(st.phase)) {
        bind = r.has_session() && !r.session().attachment_id().empty();
        terminal = !bind;
    } else if (std::holds_alternative<SessionBound>(st.phase)) {
        terminal = r.has_detached();
    } else if (const auto *ro = std::get_if<RpcOpening>(&st.phase)) {
        if (!ro->fin_seen || (r.has_session() && !r.session().attachment_id().empty())) return {};
        watch = r.has_watch_started();
        terminal = !watch;
        priority = Priority::rpc;
    } else {
        return {};
    }
    if (fin && !terminal) return {};
    const auto offset = !s->band && r.has_failure() && r.failure().detail().size() > 1024 ?
        p->send_control_failure(*s, r) : p->send_reply(*s, r, terminal, priority);
    if (!offset) return {};
    p->response(sid, r, true);
    if (bind) {
        const auto &so = std::get<SessionOpening>(st.phase);
        const auto first = so.first;
        const auto first_id = so.first_id;
        st.phase.emplace<SessionBound>(first, first_id, r.session().after_sequence(), r.session().latest_sequence(),
                                       std::nullopt, PreviewGroup(p->connection.owner.memory()));
    } else if (watch) {
        st.phase.emplace<RpcWatching>(true);
    } else if (terminal) {
        p->clear_preview(*s, st);
        if (std::holds_alternative<RpcOpening>(st.phase)) st.phase.emplace<RpcTerminal>(true);
        else st.phase.emplace<SessionTerminal>();
    }
    return offset;
}

unsigned QuicSession::bidi_credit(Peer id) noexcept {
    auto *p = live(id);
    const auto *control = p ? p->connection.find(0) : nullptr;
    // A peer must have received all of Welcome before its first server-opened
    // lane can be sent. A QUIC ACK is ordering only, never authentication.
    return server_ && control && p->authorized(runner) && control->acked >= p->welcome_end ?
        transport_.credit(p->connection, qt::Transport::Direction::bidi) : 0;
}

std::optional<QuicSession::Opened> QuicSession::open_tool(Peer id, const w::Preface &preface,
                                                          const relmoor::wire::ToolDispatch *dispatch) {
    auto *p = live(id);
    if (!p || !bidi_credit(id) || preface.kind != StreamKind::tool ||
        ((preface.mode == w::ToolMode::dispatch) != (dispatch != nullptr)) ||
        (dispatch && (!p->identity.scope(*dispatch) || !dispatch_fields(*dispatch, p->identity, true)))) return {};
    std::array<char, w::max_preface> scratch;
    const auto prefix = preface_view(preface, scratch);
    const auto body = 1 + (dispatch ? dispatch->ByteSizeLong() : 0);
    if (prefix.empty() || body > p->identity.limits().max_frame_bytes() ||
        prefix.size() + framed_size(body) > p->bulk_room() || !p->bulk_slots()) return {};
    auto frame = frame_body(transport_.memory(), body, [&](std::span<char> out) noexcept {
        out[0] = static_cast<char>(dispatch ? w::ServerToolOpcode::dispatch : w::ServerToolOpcode::reconcile_grant);
        return !dispatch || serialize(*dispatch, out.subspan(1));
    }, prefix);
    if (!frame) return {};
    auto *s = transport_.open(p->connection, qt::Transport::Direction::bidi);
    if (!s) return {};
    transport_.queue(p->connection, *s, std::move(*frame), false, Priority::live);
    auto &st = p->state(s->index);
    st.phase.emplace<ToolGranted>(preface.mode, preface.attempt);
    st.start_end = s->end;
    return Opened{s->id, s->end};
}

bool QuicSession::send_tool_cancel(Peer id, StreamId sid, const relmoor::wire::ToolCancel &r) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!server_ || !s || !p->authorized(runner) || !r.has_ref()) return false;
    auto &st = p->state(s->index);
    const auto *attempt = !std::holds_alternative<ToolAwaitingGrant>(st.phase) ? st.tool_attempt() : nullptr;
    return attempt && attempt_matches(r.ref(), *attempt) &&
        p->send_child(*s, static_cast<unsigned char>(w::ServerToolOpcode::cancel), r, false).has_value();
}

std::optional<QuicSession::Tx> QuicSession::tx(Peer id, StreamId sid) noexcept {
    auto *p = live(id);
    const auto *s = p ? p->connection.find(sid) : nullptr;
    if (!s || !s->can_send() || s->closed || s->send_aborted || s->finishing || s->reset_pending) return {};
    const auto connection_flow = ngtcp2_conn_get_max_data_left(p->connection.conn);
    const auto stream_flow = ngtcp2_conn_get_max_stream_data_left(p->connection.conn, sid);
    return Tx{remaining(s->band ? stream_bytes : control_bytes, s->sending),
              s->band ? p->bulk_room() : remaining(control_bytes, p->connection.output[0].bytes),
              remaining(s->band ? stream_records : control_records, s->frame_count()),
              s->band ? p->bulk_slots() : remaining(control_records, p->connection.output[0].records),
              remaining(stream_flow, s->tx_pending),
              remaining(connection_flow, p->connection.tx_pending + (s->band ? p->connection.bulk_flow_reserve : 0))};
}

std::optional<std::uint64_t> QuicSession::acknowledged(Peer id, StreamId sid) noexcept {
    auto *p = live(id);
    if (const auto *s = p ? p->connection.find(sid) : nullptr) return s->acked;
    return {};
}

std::optional<std::uint64_t> QuicSession::send_session(Peer id, StreamId sid, const relmoor::wire::DurableEvent &r, bool fin) {
    const auto body = r.ByteSizeLong();
    const auto length = framed_size(body + 1);
    if (!length || !event_fields(r, length)) return {};
    return send_session_body(id, sid, r.sequence(), body,
        [](const void *ctx, std::span<char> out) noexcept {
            return serialize(*static_cast<const relmoor::wire::DurableEvent *>(ctx), out);
        }, &r, fin);
}

std::optional<std::uint64_t> QuicSession::send_session_body(Peer id, StreamId sid, std::uint64_t sequence,
    std::size_t body, SessionBodyWriter write, const void *context, bool fin) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!server_ || !s || !write || !p->authorized(client) || body >= p->identity.limits().max_frame_bytes()) return {};
    auto &st = p->state(s->index);
    auto *bound = std::get_if<SessionBound>(&st.phase);
    if (!bound || !w::valid_id(sequence) || sequence != bound->event_cursor + 1) return {};
    const auto offset = p->send_body(*s, body + 1, [&](std::span<char> out) noexcept {
        out[0] = static_cast<char>(w::stream_update_opcode);
        return write(context, out.subspan(1));
    }, fin, sequence <= bound->replay_end ? Priority::replay : Priority::live);
    if (offset) {
        bound->event_cursor = sequence;
        p->clear_preview(*s, st);
        if (fin) st.phase.emplace<SessionTerminal>();
    }
    return offset;
}

std::optional<std::uint64_t> QuicSession::send_watch(Peer id, StreamId sid,
                                                     const relmoor::wire::SessionSummaryDelta &r, bool fin) {
    if (!r.has_summary() || !summary(r.summary())) return {};
    return send_watch_body(id, sid, r.ByteSizeLong(),
        [](const void *ctx, std::span<char> out) noexcept {
            return serialize(*static_cast<const relmoor::wire::SessionSummaryDelta *>(ctx), out);
        }, &r, fin);
}

std::optional<std::uint64_t> QuicSession::send_watch_body(Peer id, StreamId sid, std::size_t body,
    SessionBodyWriter write, const void *context, bool fin) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!server_ || !s || !write || !p->authorized(client) || body >= p->identity.limits().max_frame_bytes()) return {};
    const auto &st = p->state(s->index);
    if (!std::holds_alternative<RpcWatching>(st.phase)) return {};
    return p->send_body(*s, body + 1, [&](std::span<char> out) noexcept {
        out[0] = static_cast<char>(w::stream_update_opcode);
        return write(context, out.subspan(1));
    }, fin, Priority::rpc);
}

bool QuicSession::send_preview(Peer id, StreamId sid, std::uint64_t execution, std::uint32_t epoch,
    std::uint64_t as_of, w::PreviewFields fields) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!server_ || !s || !p->authorized(client) || !p->connection.datagram_authorized || fields.text.empty()) return false;
    auto &st = p->state(s->index);
    auto *bound = std::get_if<SessionBound>(&st.phase);
    if (!bound || bound->event_cursor != as_of) return false;
    const auto header = preview_header + fields.call_id.size() + fields.action.size();
    if (header >= w::max_datagram) return false;
    auto &group = bound->preview;
    auto sequence = group.sequence;
    group.bytes.resize_and_overwrite(w::max_preview, [&](char *output, std::size_t capacity) noexcept {
        std::size_t used = 0;
        while (used + 2 + header < capacity && !fields.text.empty() && sequence != UINT64_MAX) {
            const auto room = std::min(w::max_datagram, capacity - used - 2);
            const auto length = utf8_prefix(fields.text, room - header);
            if (!length) break;
            const auto size = w::write_preview({sid, execution, epoch, sequence + 1, as_of,
                {fields.text.substr(0, length), fields.call_id, fields.action}}, std::span(output + used + 2, room));
            if (!size) return std::size_t{0};
            output[used] = static_cast<char>(size >> 8);
            output[used + 1] = static_cast<char>(size & 255);
            used += size + 2;
            fields.text.remove_prefix(length);
            ++sequence;
        }
        return used;
    });
    if (group.bytes.empty()) { p->clear_preview(*s, st); return false; }
    group.head = 0;
    group.sequence = sequence;
    group.deadline = monotonic_now() + ephemeral_ttl;
    p->preview_ready |= std::uint64_t{1} << s->index;
    p->connection.scheduler.datagram_ready |= qt::priority_bit(Priority::rpc);
    return true;
}

QuicSession::RunnerSend QuicSession::send_runner(Peer id, StreamId sid, const RunnerRecord &r,
                                                 bool fin, bool settlement_room) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (server_ || !s || !p->authorized(runner)) return RunnerSend::invalid;
    auto &st = p->state(s->index);
    if (std::holds_alternative<ToolAwaitingGrant>(st.phase)) return RunnerSend::pressure;
    if (r.has_receipt() && !r.receipt().ByteSizeLong() && !fin) {
        if (!std::holds_alternative<ToolGranted>(st.phase) && !std::holds_alternative<ToolOpen>(st.phase))
            return RunnerSend::invalid;
        if (!p->send_body(*s, 1, [](std::span<char> out) noexcept {
                out[0] = static_cast<char>(w::RunnerToolOpcode::receipt);
                return true;
            }, false, Priority::live))
            return RunnerSend::pressure;
        if (const auto *granted = std::get_if<ToolGranted>(&st.phase)) {
            const auto mode = granted->mode;
            const auto attempt = granted->attempt;
            st.phase.emplace<ToolOpen>(mode, attempt);
        }
        return RunnerSend::queued;
    }
    auto *open = std::get_if<ToolOpen>(&st.phase);
    if (!open || !r.has_completion() || !completion_allowed(r.completion(), *open)) return RunnerSend::invalid;
    const bool settlement = expects_settlement(r.completion());
    if (settlement && (!settlement_room || !p->expect_settlement(r.completion(), sid, open->attempt)))
        return RunnerSend::pressure;
    if (!p->send_child(*s, static_cast<unsigned char>(w::RunnerToolOpcode::completion), r.completion(), fin)) {
        if (settlement) p->settlements.pop_back();
        return RunnerSend::pressure;
    }
    const auto mode = open->mode;
    const auto attempt = open->attempt;
    st.phase.emplace<ToolComplete>(mode, attempt);
    return RunnerSend::queued;
}

QuicSession::RunnerSend QuicSession::send_runner_chunk(Peer id, StreamId sid, const w::RawToolChunk &r) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (server_ || !s || !p->authorized(runner)) return RunnerSend::invalid;
    auto &st = p->state(s->index);
    auto *open = std::get_if<ToolOpen>(&st.phase);
    const auto size = r.bytes.size() + 6;
    if (!open || !chunk_allowed(r, *open, p->identity.limits().max_chunk_bytes()) ||
        size > p->identity.limits().max_frame_bytes()) return RunnerSend::invalid;
    if (!p->send_body(*s, size, [&](std::span<char> out) noexcept {
        if (!w::write_raw_chunk_header(r.sequence, r.channel, out.first<6>())) return false;
        std::memcpy(out.data() + 6, r.bytes.data(), r.bytes.size());
        return true;
    }, false, Priority::live)) return RunnerSend::pressure;
    advance(*open, r);
    return RunnerSend::queued;
}

bool QuicSession::finish(Peer id, StreamId sid) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!sid || !s || !p->authorized() || !tx(id, sid)) return false;
    const auto &st = p->wire[s->index];
    if (!st || !st->has_preface() || st->dropped() ||
        std::holds_alternative<ToolAwaitingGrant>(st->phase) ||
        (st->lane(StreamKind::session) && !std::holds_alternative<SessionTerminal>(st->phase)))
        return false;
    transport_.queue(p->connection, *s, std::pmr::string(&transport_.memory()), true,
                     st->lane(StreamKind::rpc) ? Priority::rpc : Priority::live);
    return true;
}

bool QuicSession::stop(Peer id, StreamId sid, Code why) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!sid || !s || !transport_.stop_read(p->connection, *s, code(why))) return false;
    p->abandon(*s, p->state(s->index));
    p->mark_notice(s->index, s->band);
    return true;
}

bool QuicSession::reset(Peer id, StreamId sid, Code why) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!sid || !s || s->fin_sent || !transport_.reset_write(p->connection, *s, code(why))) return false;
    p->abandon(*s, p->state(s->index));
    if (!s->receive_aborted && !s->fin_delivered) s->stop_pending = code(why);
    p->mark_notice(s->index, s->band);
    return true;
}

bool QuicSession::park(Peer id, StreamId sid, Code why) {
    auto *p = live(id);
    auto *s = p ? p->connection.find(sid) : nullptr;
    if (!sid || !s) return false;
    auto &st = p->state(s->index);
    p->abort(*s, st, why);
    if (!s->fin_delivered && !s->closed)
        if (auto pending = std::exchange(s->stop_pending, {})) transport_.stop_read(p->connection, *s, *pending);
    if (!p->connection.down)
        if (auto pending = std::exchange(s->reset_pending, {})) transport_.reset_write(p->connection, *s, *pending);
    return true;
}
} // namespace harness
