#include "quic/transport.hpp"

#include <atomic>

#include <arpa/inet.h>
#include <openssl/crypto.h>
#include <netdb.h>
#include <poll.h>
#include <unistd.h>

#include <algorithm>
#include <bit>
#include <cerrno>
#include <cstring>
#include <stdexcept>
#include <utility>

namespace harness::quic_transport {
namespace {
constexpr std::uint64_t connection_error = 0x101;
constexpr std::size_t stream_limit = 512 * 1024;
constexpr std::size_t receive_packet_capacity = 2048; // Includes headroom above our 1452-byte TX MTU.

ngtcp2_path native_path(UdpPath &path) noexcept
{
    return {{path.local.addr(), path.local.length}, {path.remote.addr(), path.remote.length},
            reinterpret_cast<void *>(static_cast<std::uintptr_t>(path.local.interface))};
}

bool equal_address(const UdpAddress &a, const UdpAddress &b) noexcept
{
    if (a.family() != b.family()) return false;
    if (a.family() == AF_INET) {
        const auto &x = *reinterpret_cast<const sockaddr_in *>(a.addr());
        const auto &y = *reinterpret_cast<const sockaddr_in *>(b.addr());
        return x.sin_port == y.sin_port && x.sin_addr.s_addr == y.sin_addr.s_addr;
    }
    const auto &x = *reinterpret_cast<const sockaddr_in6 *>(a.addr());
    const auto &y = *reinterpret_cast<const sockaddr_in6 *>(b.addr());
    return x.sin6_port == y.sin6_port && x.sin6_scope_id == y.sin6_scope_id &&
           std::memcmp(&x.sin6_addr, &y.sin6_addr, sizeof(x.sin6_addr)) == 0;
}

bool route_to(const UdpAddress &remote, UdpAddress &local) noexcept
{
    const int fd = socket(remote.family(), SOCK_DGRAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
    if (fd < 0) return false;
    sockaddr_storage storage;
    socklen_t length = sizeof(storage);
    const bool ok = connect(fd, remote.addr(), remote.length) == 0 &&
                    getsockname(fd, reinterpret_cast<sockaddr *>(&storage), &length) == 0;
    ::close(fd);
    if (!ok || !local.assign(reinterpret_cast<sockaddr *>(&storage), length)) return false;
    if (local.family() == AF_INET) reinterpret_cast<sockaddr_in *>(local.addr())->sin_port = 0;
    else reinterpret_cast<sockaddr_in6 *>(local.addr())->sin6_port = 0;
    return true;
}

} // namespace

void Stream::retain(std::span<const char> bytes) {
    if (retained_head && bytes.size() > retained.capacity() - retained.size()) {
        const auto live = retained_size();
        std::memmove(retained.data(), retained.data() + retained_head, live);
        retained.resize(live);
        retained_head = 0;
    }
    retained.append(bytes.data(), bytes.size());
}

void Stream::consume_retained(std::size_t size) noexcept {
    retained_head += size;
    if (retained_head == retained.size()) {
        retained.clear();
        retained_head = 0;
    }
}

void Stream::release_retained() noexcept {
    std::pmr::string(retained.get_allocator()).swap(retained);
    retained_head = 0;
}

std::size_t Stream::vectors(std::span<ngtcp2_vec> out) noexcept {
    const auto limit = std::min(out.size(), frame_count() - next_frame);
    std::size_t n = 0;
    for (; n < limit; ++n) {
        auto &frame = (*output)[next_frame + n];
        auto &item = frame.bytes;
        const auto skip = n == 0 ? frame_offset : 0;
        out[n] = {reinterpret_cast<std::uint8_t *>(item.data()) + skip, item.size() - skip};
    }
    return n;
}
void Stream::submitted(std::size_t count, bool fin) noexcept {
    tx_pending -= count;
    while (count) {
        const auto length = (*output)[next_frame].bytes.size();
        const auto n = std::min(count, length - frame_offset);
        count -= n;
        frame_offset += n;
        if (frame_offset == length) { ++next_frame; frame_offset = 0; }
    }
    fin_sent |= fin && next_frame == frame_count();
}
void Stream::ack(Credit &credit, std::uint64_t offset, std::uint64_t size) noexcept {
    if (offset > acked || offset + size <= acked) return;
    acked = offset + size;
    while (next_frame && output->front().end <= acked) {
        const auto span = output->front().bytes.size();
        sending -= span;
        credit.remove(span);
        output->pop_front();
        --next_frame;
    }
}
void Stream::abort_send(Credit &credit, std::size_t &connection_pending) noexcept {
    send_aborted = true;
    connection_pending -= std::exchange(tx_pending, 0);
    // Drop only buffers never submitted. A half-close does not retire any
    // plaintext references retained by ngtcp2 on the other half's timeline.
    const auto pinned = next_frame + (frame_offset != 0);
    while (frame_count() > pinned) {
        const auto size = output->back().bytes.size();
        sending -= size;
        credit.remove(size);
        output->pop_back();
    }
    if (!frame_count()) output.reset();
}
void PeerDeleter::operator()(Connection *p) const noexcept {
    ngtcp2_conn_del(p->conn);
    if (auto *callbacks = p->owner.config_.callbacks) callbacks->destroy(*p);
    else std::pmr::polymorphic_allocator<Connection>(&p->owner.memory()).delete_object(p);
}

bool Transport::can_admit() const noexcept {
    return live() < config_.active && next_peer_ != UINT64_MAX &&
        (!config_.callbacks || config_.callbacks->room(config_.context));
}
unsigned Connection::band_of(std::int64_t sid) noexcept { return sid != 0; }

void Connection::on_connected() {
    if (owner.config_.callbacks) owner.config_.callbacks->connected(*this);
}
void Connection::on_disconnected(const char *reason) {
    if (owner.config_.callbacks) owner.config_.callbacks->disconnected(*this, reason);
}
Connection::Read Connection::on_read(StreamAddress address, std::span<const char> &bytes, Credit &used) {
    if (!owner.config_.callbacks) {
        const auto n = bytes.size();
        bytes = {};
        return {n, nullptr};
    }
    return owner.config_.callbacks->read(*this, address, bytes, used);
}
bool Connection::waiting(unsigned slot) const noexcept {
    if (!owner.config_.callbacks) return false;
    return owner.config_.callbacks->waiting(*this, slot);
}
bool Connection::idle(unsigned slot) const noexcept {
    if (!owner.config_.callbacks) return true;
    return owner.config_.callbacks->idle(*this, slot);
}
Connection::End Connection::on_finish(StreamAddress address) noexcept {
    if (!owner.config_.callbacks) return {false, nullptr};
    return owner.config_.callbacks->finish(*this, address);
}
const char * Connection::on_reset(StreamAddress address, std::uint64_t app_error) noexcept {
    if (!owner.config_.callbacks) return nullptr;
    return owner.config_.callbacks->reset(*this, address, app_error);
}
const char * Connection::on_closed(StreamAddress address, std::optional<std::uint64_t> app_error) noexcept {
    if (!owner.config_.callbacks) return nullptr;
    return owner.config_.callbacks->closed(*this, address, app_error);
}
const char * Connection::on_write_stopped(StreamAddress address) noexcept {
    if (!owner.config_.callbacks) return nullptr;
    return owner.config_.callbacks->write_stopped(*this, address);
}
void Connection::on_discard(StreamAddress address, Credit &used) noexcept {
    if (owner.config_.callbacks) owner.config_.callbacks->discard(*this, address, used);
}
void Connection::on_retire(unsigned slot) noexcept {
    if (owner.config_.callbacks) owner.config_.callbacks->retire(*this, slot);
}

Stream *Connection::find(std::int64_t sid) noexcept {
    for (auto &s : streams) if (s && s->id == sid) {
#ifdef HARNESS_TRANSPORT_METRICS
        ++owner.metrics_.stream_probes[&s - streams.data() + 1];
#endif
        return &*s;
    }
#ifdef HARNESS_TRANSPORT_METRICS
    ++owner.metrics_.stream_probes[streams.size()];
#endif
    return nullptr;
}

void Connection::mark_send(Stream &s) noexcept {
    const auto bit = std::uint64_t{1} << s.index;
    auto &ready = scheduler.send_ready[unsigned(s.write_priority)];
    if (s.closed || !s.has_output()) {
        ready &= ~bit;
        return;
    }
    if (s.next_frame < s.frame_count()) {
        const auto next = (*s.output)[s.next_frame].priority;
        if (next != s.write_priority) {
            ready &= ~bit;
            s.write_priority = next;
        }
    }
    scheduler.send_ready[unsigned(s.write_priority)] |= bit;
}

Stream *Connection::add(std::int64_t sid, bool local) {
    const auto free = std::find_if(streams.begin(), streams.end(), [](const auto &s) { return !s; });
    if (free == streams.end()) return nullptr;
    return &free->emplace(sid, static_cast<unsigned>(free - streams.begin()), local, band_of(sid), owner.memory());
}

void Connection::credit(Stream &s, std::size_t size) noexcept {
    s.uncredited -= size;
    s.pending_credit += size;
    pending_credit += size;
}

int Connection::invalid(const char *message, std::optional<std::uint64_t> code) noexcept {
    protocol_error = message;
    application_error = code;
    return NGTCP2_ERR_CALLBACK_FAILURE;
}

Connection *Transport::peer(PeerId id) noexcept {
    for (auto &p : peers_) if (p && p->id == id) return p.get();
    return nullptr;
}
Connection *Transport::route(const std::uint8_t *cid, std::size_t length) noexcept {
    if (!length) return nullptr;
#ifdef HARNESS_TRANSPORT_METRICS
    unsigned probes = 0;
#endif
    for (auto &p : peers_) if (p) {
        for (auto &a : p->aliases) {
#ifdef HARNESS_TRANSPORT_METRICS
            ++probes;
#endif
            if (a.datalen == length && std::memcmp(a.data, cid, length) == 0) {
#ifdef HARNESS_TRANSPORT_METRICS
                ++metrics_.cid_probes[probes];
#endif
                return p.get();
            }
        }
    }
#ifdef HARNESS_TRANSPORT_METRICS
    ++metrics_.cid_probes[probes];
#endif
    return nullptr;
}
bool Transport::alias(Connection &p, const ngtcp2_cid &cid) noexcept {
    if (!cid.datalen || route(cid.data, cid.datalen)) return false;
    for (auto &a : p.aliases) if (!a.datalen) { a = cid; return true; }
    return false;
}
unsigned Transport::live() const noexcept {
    return std::count_if(peers_.begin(), peers_.end(), [](const auto &p) { return p && !p->down; });
}
static std::atomic<uint64_t> quic_idle_timeout_ns = 30ULL * NGTCP2_SECONDS;

Connection *Transport::admit(UdpPath path, const ngtcp2_cid &dcid, const ngtcp2_cid &scid,
                  const ngtcp2_cid *original, const char *hostname, std::string &error) {
    auto place = std::find(peers_.begin(), peers_.end(), nullptr);
    if (place == peers_.end()) {
        place = std::min_element(peers_.begin(), peers_.end(), [](const auto &a, const auto &b) {
            return a->retire < b->retire;
        });
    }
    const auto id = ++next_peer_;
    auto p = config_.callbacks ? config_.callbacks->create(config_.context, *this, id) : OwnedPeer(std::pmr::polymorphic_allocator<Connection>(&memory()).new_object<Connection>(*this, id));
    if (!alias(*p, scid) || (original && !alias(*p, *original))) { error = "QUIC connection ID collision"; return nullptr; }
    const auto callbacks = make_callbacks(server_);
    ngtcp2_settings settings;
    ngtcp2_settings_default(&settings);
    settings.initial_ts = monotonic_now();
    p->started = settings.initial_ts;
    settings.handshake_timeout = 5 * NGTCP2_SECONDS;
    settings.max_tx_udp_payload_size = mtu;
    const auto &windows = config_.receive_windows;
    settings.max_stream_window = windows.stream_ceiling;
    settings.max_window = windows.connection_ceiling;
    ngtcp2_transport_params params;
    ngtcp2_transport_params_default(&params);
    params.initial_max_streams_bidi = config_.peer_bidi;
    params.initial_max_streams_uni = config_.peer_uni;
    params.initial_max_stream_data_bidi_local = params.initial_max_stream_data_bidi_remote = windows.initial_bidi;
    params.initial_max_stream_data_uni = windows.initial_uni;
    params.initial_max_data = windows.initial_connection;
    params.max_idle_timeout = quic_idle_timeout_ns.load(std::memory_order_relaxed);
    if (config_.datagrams) params.max_datagram_frame_size = 1200;
    auto native = native_path(path);
    if (original) {
        params.original_dcid = *original;
        params.original_dcid_present = 1;
    }
    const int rc = server_ ? ngtcp2_conn_server_new(&p->conn, &dcid, &scid, &native, quic_version,
        &callbacks, &settings, &params, nullptr, p.get()) :
        ngtcp2_conn_client_new(&p->conn, &dcid, &scid, &native, quic_version,
                              &callbacks, &settings, &params, nullptr, p.get());
    if (rc) { error = ngtcp2_strerror(rc); return nullptr; }
    if (const auto *problem = p->tls.attach(tls_, p->conn, hostname)) { error = problem; return nullptr; }
    /* Enable QUIC keepalive on both client and server (at idle_timeout / 3)
     * so long-running silent tools (seconds to minutes) never hit idle expiry. */
    ngtcp2_conn_set_keep_alive_timeout(p->conn,
        std::max<uint64_t>(params.max_idle_timeout / 3, 250ULL * NGTCP2_MILLISECONDS));
    *place = std::move(p);
    return place->get();
}

ngtcp2_callbacks Transport::make_callbacks(bool server) noexcept {
    auto cb = quic_crypto_callbacks(server);
    cb.get_new_connection_id2 = [](ngtcp2_conn *, ngtcp2_cid *cid, ngtcp2_stateless_reset_token *token,
                                  std::size_t size, void *opaque) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
        if (!quic_random_cid(*cid, size) || !quic_random_bytes(token->data) || !p.owner.alias(p, *cid))
            return p.invalid("cannot allocate QUIC connection ID");
        return 0;
    };
    cb.remove_connection_id = [](ngtcp2_conn *, const ngtcp2_cid *cid, void *opaque) noexcept -> int {
        for (auto &a : static_cast<Connection *>(opaque)->aliases) {
            if (ngtcp2_cid_eq(&a, cid)) { a.datalen = 0; break; }
        }
        return 0;
    };
    cb.handshake_completed = [](ngtcp2_conn *, void *opaque) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
        if (!p.tls.negotiated()) return p.invalid("unexpected QUIC ALPN");
        if (p.owner.config_.control_flow_reserve)
            if (const auto *remote = ngtcp2_conn_get_remote_transport_params(p.conn))
                p.bulk_flow_reserve = std::min(p.owner.config_.control_flow_reserve, remote->initial_max_data / 8);
        try { p.on_connected(); }
        catch (...) { return p.invalid("cannot publish QUIC handshake"); }
        p.connected = true;
        return 0;
    };
    cb.stream_open = [](ngtcp2_conn *conn, std::int64_t sid, void *opaque) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
        auto *s = p.add(sid, false);
        if (!s || ngtcp2_conn_set_stream_user_data(conn, sid, s))
            return p.invalid("cannot bind QUIC stream slot");
        return 0;
    };
    cb.recv_stream_data = [](ngtcp2_conn *, std::uint32_t flags, std::int64_t, std::uint64_t offset,
                             const std::uint8_t *data, std::size_t n, void *opaque, void *stream) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
        if (!stream) return p.invalid("unexpected QUIC stream");
        try { return p.owner.receive(p, *static_cast<Stream *>(stream), flags, offset,
                                     {reinterpret_cast<const char *>(data), n}); }
        catch (...) { return p.invalid("cannot retain QUIC stream data"); }
    };
    cb.acked_stream_data_offset = [](ngtcp2_conn *, std::int64_t, std::uint64_t offset,
                                    std::uint64_t size, void *opaque, void *stream) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
        if (auto *s = static_cast<Stream *>(stream)) {
            const auto records = p.output[s->band].records;
            const auto acked = s->acked;
            s->ack(p.output[s->band], offset, size);
            p.writable |= p.owner.config_.strict_draining ? s->acked != acked : p.output[s->band].records != records;
        }
        return 0;
    };
    cb.extend_max_local_streams_uni = [](ngtcp2_conn *, std::uint64_t, void *opaque) noexcept -> int {
        static_cast<Connection *>(opaque)->writable = true;
        return 0;
    };
    cb.extend_max_local_streams_bidi = cb.extend_max_local_streams_uni;
    cb.extend_max_stream_data = [](ngtcp2_conn *, std::int64_t, std::uint64_t,
                                   void *opaque, void *) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
        if (p.owner.config_.strict_draining) p.writable = true;
        return 0;
    };
    cb.stream_close = [](ngtcp2_conn *, std::uint32_t flags, std::int64_t, std::uint64_t code,
                         void *opaque, void *stream) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
        if (auto *s = static_cast<Stream *>(stream)) {
            s->closed = true;
            p.mark_send(*s);
            const auto error = flags & NGTCP2_STREAM_CLOSE_FLAG_APP_ERROR_CODE_SET ?
                std::optional{code} : std::nullopt;
            if (const auto *reason = p.on_closed(s->address(), error)) return p.invalid(reason);
        }
        return 0;
    };
    cb.stream_reset = [](ngtcp2_conn *, std::int64_t, std::uint64_t, std::uint64_t code,
                         void *opaque, void *stream) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
        if (auto *s = static_cast<Stream *>(stream)) {
            if (const auto *reason = p.on_reset(s->address(), code)) return p.invalid(reason);
            abort_receive(p, *s);
        }
        return 0;
    };
    cb.recv_datagram = [](ngtcp2_conn *, std::uint32_t flags, const std::uint8_t *data,
                         std::size_t size, void *opaque) noexcept -> int {
        auto &p = *static_cast<Connection *>(opaque);
#ifdef HARNESS_TRANSPORT_METRICS
        ++p.owner.metrics_.datagrams_received;
#endif
        const auto *callbacks = p.owner.config_.callbacks;
        if (!(flags & NGTCP2_DATAGRAM_FLAG_0RTT) && size && size <= datagram_capacity &&
            p.datagram_authorized && p.owner.datagrams(p) && callbacks && callbacks->read_datagram)
            callbacks->read_datagram(p, {reinterpret_cast<const char *>(data), size});
        return 0;
    };
    return cb;
}

bool Transport::receive_bytes(Connection &p, Stream &s, std::span<const char> &bytes) {
    const auto result = p.on_read(s.address(), bytes, p.input[s.band]);
    if (result.error) {
        p.invalid(result.error);
        return false;
    }
    const auto available = s.uncredited - s.queued_credit;
    if (result.credit > available || result.queued_credit > available - result.credit) {
        p.invalid("invalid QUIC adapter receive credit");
        return false;
    }
    s.queued_credit += result.queued_credit;
    if (result.credit) p.credit(s, result.credit);
    return true;
}

int Transport::checked_fin(Connection &p, Stream &s) noexcept {
    if (!s.received_fin || s.fin_delivered || s.receive_aborted || s.retained_size()) return 0;
    const auto result = p.on_finish(s.address());
    if (result.error) return p.invalid(result.error);
    s.fin_delivered = true;
    if (result.finish_send && s.can_send()) {
        s.finishing = true;
        p.mark_send(s);
    }
    return 0;
}

void Transport::abort_receive(Connection &p, Stream &s) noexcept {
    if (s.receive_aborted) return;
    s.receive_aborted = true;
    p.pending_credit += s.uncredited - s.queued_credit;
    s.uncredited = s.queued_credit;
    p.retained_bytes -= s.retained_size();
    s.release_retained();
    p.on_discard(s.address(), p.input[s.band]);
    p.resume[s.band] = true;
}

int Transport::receive(Connection &p, Stream &s, std::uint32_t flags, std::uint64_t offset, std::span<const char> bytes) {
    if (!p.connected || p.down || (flags & NGTCP2_STREAM_DATA_FLAG_0RTT))
        return p.invalid("unexpected pre-handshake or closing-stream data");
    // ngtcp2 owns the advertised flow offsets, including autotuning.
    if (!s.can_receive() || s.receive_aborted || s.received_fin || offset != s.received)
        return p.invalid("invalid QUIC receive offset");
    s.received += bytes.size();
    s.uncredited += bytes.size();
    if (!s.retained_size() && !receive_bytes(p, s, bytes)) return NGTCP2_ERR_CALLBACK_FAILURE;
    if (!bytes.empty()) {
        const auto &windows = config_.receive_windows;
        const auto limit = windows.stream_ceiling ? windows.stream_ceiling : windows.initial_stream(s.bidi());
        if (bytes.size() > limit - s.retained_size() || bytes.size() > windows.retained_limit() - p.retained_bytes)
            return p.invalid("QUIC retained receive limit exceeded");
#ifdef HARNESS_TRANSPORT_METRICS
        metrics_.rx_appended += bytes.size();
        if (s.retained_head && bytes.size() > s.retained.capacity() - s.retained.size())
            metrics_.rx_compacted += s.retained_size();
#endif
        s.retain(bytes);
        p.retained_bytes += bytes.size();
    }
    s.received_fin = (flags & NGTCP2_STREAM_DATA_FLAG_FIN) != 0;
    return checked_fin(p, s);
}

bool Transport::apply_receive_credit(Connection &p) {
    unsigned returned_uni = 0, returned_bidi = 0;
    for (auto &slot : p.streams) {
        if (!slot) continue;
        auto &s = *slot;
        const auto shutdown = [&]() {
            if (const auto code = std::exchange(s.stop_pending, std::nullopt)) {
                if (s.closed || s.fin_delivered) abort_receive(p, s);
                else stop_read(p, s, *code);
                if (p.down) return false;
            }
            if (const auto code = std::exchange(s.reset_pending, std::nullopt)) {
                reset_write(p, s, *code);
                if (p.down) return false;
            }
            return true;
        };
        if (!shutdown()) return false;
        if (!s.receive_aborted && p.resume[s.band] && (s.retained_size() || p.waiting(s.index))) {
            std::size_t consumed;
            {
                auto left = s.retained_suffix();
                if (!receive_bytes(p, s, left)) return false;
                consumed = s.retained_size() - left.size();
            }
            s.consume_retained(consumed);
            p.retained_bytes -= consumed;
            if (!s.retained_size() && p.idle(s.index) && s.retained.capacity() > config_.receive_windows.initial_stream(s.bidi()))
                s.release_retained();
            if (checked_fin(p, s)) return false;
        }
        if (!shutdown()) return false;
        if (s.pending_credit && !s.closed && !s.received_fin && !s.receive_aborted) {
            if (ngtcp2_conn_extend_max_stream_offset(p.conn, s.id, s.pending_credit)) return false;
        }
        s.pending_credit = 0;
        // Only final ngtcp2 retirement releases the slot. In particular the
        // pin can leave a peer uni stream reset before any STREAM resident.
        if (s.closed && !s.retained_size() && p.idle(s.index)) {
            if (!s.local) {
                if (s.bidi()) ++returned_bidi;
                else ++returned_uni;
            }
            if (s.output) for (const auto &f : *s.output) p.output[s.band].remove(f.bytes.size());
            p.tx_pending -= s.tx_pending;
            p.writable |= s.can_send();
            p.on_retire(s.index);
            slot.reset();
        }
    }
    p.resume = {};
    if (returned_uni) ngtcp2_conn_extend_max_streams_uni(p.conn, returned_uni);
    if (returned_bidi && config_.replenish_peer_bidi) ngtcp2_conn_extend_max_streams_bidi(p.conn, returned_bidi);
    if (p.pending_credit) ngtcp2_conn_extend_max_offset(p.conn, std::exchange(p.pending_credit, 0));
    return true;
}

void Transport::down(Connection &p, MonoTime now, const char *reason, int liberr,
                     std::optional<std::uint64_t> app_error) {
    if (p.down) return;
    if (config_.strict_draining) {
        unsigned draining = 0;
        OwnedPeer *oldest = nullptr;
        for (auto &other : peers_) if (other && other->down) {
            ++draining;
            if (!oldest || other->retire < (*oldest)->retire) oldest = &other;
        }
        if (oldest && draining >= config_.draining) oldest->reset();
    }
    p.down = true;
    p.retire = now + std::clamp(3 * ngtcp2_conn_get_pto(p.conn), 3 * NGTCP2_MILLISECONDS, 3 * NGTCP2_SECONDS);
    if (app_error) ngtcp2_ccerr_set_application_error(&p.close_error, *app_error, nullptr, 0);
    else if (liberr == NGTCP2_ERR_CRYPTO)
        ngtcp2_ccerr_set_tls_alert(&p.close_error, ngtcp2_conn_get_tls_alert(p.conn), nullptr, 0);
    else ngtcp2_ccerr_set_liberr(&p.close_error, liberr, nullptr, 0);
    if (liberr == NGTCP2_ERR_DRAINING) {
        const auto *remote = ngtcp2_conn_get_ccerr(p.conn);
        if (remote->type == NGTCP2_CCERR_TYPE_APPLICATION) app_error = remote->error_code;
    }
    p.application_error = app_error;
    p.close_pending = liberr != NGTCP2_ERR_DRAINING && liberr != NGTCP2_ERR_IDLE_CLOSE && liberr != NGTCP2_ERR_DROP_CONN;
    p.on_disconnected(reason);
}

void Transport::fail(Connection &p, MonoTime now, int rc) {
    if (p.protocol_error) down(p, now, p.protocol_error, rc, p.application_error.value_or(config_.protocol_error));
    else if (rc == NGTCP2_ERR_DRAINING) down(p, now, "QUIC peer closed the connection", rc);
    else down(p, now, ngtcp2_strerror(rc), rc);
}

void Transport::queue_packet(Reactor::SendLease lease, const UdpPath &path, std::size_t size) {
    if (!reactor_.send(lease.token, fd_, path, size)) throw std::runtime_error("cannot submit QUIC datagram");
    *std::find(sends_.begin(), sends_.end(), 0) = lease.token;
}

void Transport::version_negotiation(const Reactor::Completion &c, const ngtcp2_version_cid &header) {
    if (c.bytes.size() < NGTCP2_MAX_UDP_PAYLOAD_SIZE || header.dcidlen < 8 || !(c.bytes[0] & 0x40)) return;
    auto lease = reactor_.reserve_send(false);
    if (!lease) return;
    std::uint8_t random;
    const auto size = quic_random_bytes({&random, 1}) ?
        ngtcp2_pkt_write_version_negotiation(lease.bytes.data(), std::min(lease.bytes.size(), c.bytes.size()),
            random, header.scid, header.scidlen, header.dcid, header.dcidlen, &quic_version, 1) : 0;
    if (size > 0) queue_packet(lease, *c.path, size);
    else reactor_.cancel(lease.token);
}

Connection *Transport::route_reset(const Reactor::Completion &c) noexcept {
    constexpr std::size_t token_size = NGTCP2_STATELESS_RESET_TOKENLEN;
    if (c.bytes.size() < NGTCP2_MIN_STATELESS_RESET_RANDLEN + token_size || !(c.bytes.front() & 0x40))
        return nullptr;
    const auto tail = c.bytes.last(token_size);
    Connection *match = nullptr;
    for (auto &p : peers_) {
        if (!p || !p->connected || p->down || p->close_pending || p->retire != never ||
            ngtcp2_conn_in_closing_period(p->conn) || ngtcp2_conn_in_draining_period(p->conn)) continue;
        // Pinned ngtcp2: current, two validating, two recently retired.
        std::array<ngtcp2_cid_token2, 5> candidates;
        const auto count = ngtcp2_conn_get_active_dcid2(p->conn, nullptr);
        if (!count || count > candidates.size()) continue;
        ngtcp2_conn_get_active_dcid2(p->conn, candidates.data());
        for (const auto &candidate : std::span(candidates).first(count)) {
            UdpPath path;
            if (!candidate.token_present || !copy_path(path, candidate.ps.path) ||
                !equal_address(path.local, c.path->local) || !equal_address(path.remote, c.path->remote)) continue;
            if (CRYPTO_memcmp(tail.data(), candidate.token.data, token_size) != 0) continue;
            if (match) return nullptr;
            match = p.get();
        }
    }
    return match;
}

void Transport::read_packet(const Reactor::Completion &c, MonoTime now) {
    if (c.bytes.empty()) return;
    ngtcp2_version_cid header{};
    const int decode_result = ngtcp2_pkt_decode_version_cid(&header, c.bytes.data(), c.bytes.size(), quic_cid_length);
    if (decode_result) {
        if (server_ && decode_result == NGTCP2_ERR_VERSION_NEGOTIATION) version_negotiation(c, header);
        return;
    }
    if (header.version == NGTCP2_PROTO_VER_V2) {
        ngtcp2_pkt_hd initial{};
        if (server_ && ngtcp2_accept(&initial, c.bytes.data(), c.bytes.size()) == 0 &&
            initial.type == NGTCP2_PKT_INITIAL)
            version_negotiation(c, header);
        return;
    }
    auto *p = route(header.dcid, header.dcidlen);
    if (!p && !(c.bytes.front() & 0x80)) {
        p = route_reset(c);
        if (!p) return;
    } else if (!p) {
        if (!server_ || header.version != quic_version || !can_admit()) return;
        ngtcp2_pkt_hd initial{};
        if (ngtcp2_accept(&initial, c.bytes.data(), c.bytes.size()) || initial.type != NGTCP2_PKT_INITIAL) return;
        ngtcp2_cid scid{};
        if (!quic_random_cid(scid)) return;
        std::string error;
        p = admit(*c.path, initial.scid, scid, &initial.dcid, nullptr, error);
        if (!p) return;
        now = monotonic_now();
    }
    if (p->down) {
        if (p->close_size && now >= p->resend_close && c.bytes.size() >= p->close_size &&
            equal_address(c.path->local, p->close_path.local) && equal_address(c.path->remote, p->close_path.remote)) {
            if (auto lease = reactor_.reserve_send(true)) {
                std::memcpy(lease.bytes.data(), p->close_bytes.data(), p->close_size);
                queue_packet(lease, p->close_path, p->close_size);
                p->resend_close = now + ngtcp2_conn_get_pto(p->conn);
            }
        }
        return;
    }
    auto path = *c.path;
    auto native = native_path(path);
    const ngtcp2_pkt_info info{};
    const auto flow = config_.strict_draining ? ngtcp2_conn_get_max_data_left(p->conn) : 0;
    const int rc = ngtcp2_conn_read_pkt(p->conn, &native, &info, c.bytes.data(), c.bytes.size(), now);
    if (!rc) {
        ++p->rx_generation;
        if (config_.strict_draining && ngtcp2_conn_get_max_data_left(p->conn) > flow) p->writable = true;
    } else if (rc != NGTCP2_ERR_DISCARD_PKT && rc != NGTCP2_ERR_CLOSING) fail(*p, now, rc);
}

bool Transport::copy_path(UdpPath &path, const ngtcp2_path &native) noexcept
{
    if (!path.local.assign(native.local.addr, native.local.addrlen) ||
        !path.remote.assign(native.remote.addr, native.remote.addrlen)) return false;
    path.local.interface = static_cast<unsigned>(reinterpret_cast<std::uintptr_t>(native.user_data));
    return true;
}

bool Transport::socket_loss(int rc) noexcept {
    switch (-rc) {
    case EINTR: case EAGAIN: case ENOBUFS: case ENOMEM: case EMSGSIZE: case EIO:
    case EHOSTUNREACH: case ENETUNREACH: case ECONNREFUSED: case EADDRNOTAVAIL:
        return true;
    default: return false;
    }
}

Transport::Transport(Reactor &reactor, bool server, Config config)
    : server_(server), config_(config), reactor_(reactor), tls_(config.alpn), peers_(config.memory) {
    if (!config.active || config.active > association_limit || config.draining > association_limit ||
        (config.strict_draining && !config.draining) ||
        config.peer_bidi > stream_slots || config.peer_uni > stream_slots ||
        config.local_bidi > stream_slots || config.local_uni > stream_slots ||
        config.peer_bidi + config.peer_uni + config.local_bidi + config.local_uni > stream_slots)
        throw std::invalid_argument("QUIC association or stream limits");
    const auto &w = config.receive_windows;
    if (!w.initial_bidi || !w.initial_uni || !w.initial_connection ||
        (w.stream_ceiling && w.stream_ceiling < std::max(w.initial_bidi, w.initial_uni)) ||
        (w.connection_ceiling && w.connection_ceiling < w.initial_connection) ||
        std::max({w.initial_bidi, w.initial_uni, w.initial_connection, w.stream_ceiling, w.connection_ceiling}) >
            NGTCP2_MAX_VARINT)
        throw std::invalid_argument("QUIC receive windows");
    peers_.resize(config.active + config.draining);
}
Transport::~Transport() {
    reactor_.cancel(rx_);
    reactor_.cancel(write_poll_);
    for (const auto token : sends_) reactor_.cancel(token);
    if (fd_ >= 0) ::close(fd_);
}

bool Transport::listen(std::string_view address, std::uint16_t port, const char *cert, const char *key, std::string &error) {
    if (const auto *problem = tls_.listen(cert, key)) { error = problem; return false; }
    const std::string host(address);
    sockaddr_in ipv4{};
    sockaddr_in6 ipv6{};
    if (inet_pton(AF_INET, host.c_str(), &ipv4.sin_addr) == 1) {
        ipv4.sin_family = AF_INET;
        ipv4.sin_port = htons(port);
        local_.assign(reinterpret_cast<sockaddr *>(&ipv4), sizeof(ipv4));
    } else if (inet_pton(AF_INET6, host.c_str(), &ipv6.sin6_addr) == 1) {
        ipv6.sin6_family = AF_INET6;
        ipv6.sin6_port = htons(port);
        local_.assign(reinterpret_cast<sockaddr *>(&ipv6), sizeof(ipv6));
    } else { error = "QUIC bind address must be numeric"; return false; }
    fd_ = bind_udp(local_);
    if (fd_ < 0) { error = std::string("cannot bind QUIC UDP socket: ") + std::strerror(-fd_); return false; }
    return true;
}

bool Transport::connect(const char *host, std::uint16_t port, const char *ca, std::string &error) {
    if (fd_ >= 0 || !can_admit()) { error = "QUIC dial is already active"; return false; }
    if (const auto *problem = tls_.dial(ca)) { error = problem; return false; }
    addrinfo hints{}, *result = nullptr;
    hints.ai_family = std::string_view(host) == "localhost" ? AF_INET : AF_UNSPEC;
    hints.ai_socktype = SOCK_DGRAM;
    hints.ai_protocol = IPPROTO_UDP;
    hints.ai_flags = AI_NUMERICSERV;
    const int resolved = getaddrinfo(host, std::to_string(port).c_str(), &hints, &result);
    if (resolved) { error = gai_strerror(resolved); return false; }
    std::unique_ptr<addrinfo, decltype(&freeaddrinfo)> addresses(result, freeaddrinfo);
    UdpAddress remote;
    for (auto *candidate = result; candidate; candidate = candidate->ai_next) {
        if (!remote.assign(candidate->ai_addr, candidate->ai_addrlen) || !route_to(remote, local_)) continue;
        fd_ = bind_udp(local_);
        if (fd_ >= 0) break;
    }
    if (fd_ < 0) { error = "cannot bind or route QUIC UDP socket"; return false; }
    ngtcp2_cid dcid{}, scid{};
    if (!quic_random_cid(dcid) || !quic_random_cid(scid)) { error = "cannot generate QUIC connection IDs"; return false; }
    return admit({local_, remote}, dcid, scid, nullptr, host, error) != nullptr;
}

void Transport::complete(const Reactor::Completion &c) {
    switch (c.op) {
    case Reactor::Op::receive:
        if (c.token != rx_) return;
        if (!c.more) rx_ = 0;
        if (c.result >= 0) read_packet(c, monotonic_now());
        else if (c.result == -EMSGSIZE) ++rx_drops_;
        else if (c.result == -ENOBUFS || c.result == -ENOMEM) rx_retry_ = monotonic_now() + NGTCP2_MILLISECONDS;
        else if (!socket_loss(c.result)) throw std::runtime_error(std::string("QUIC recvmsg: ") + std::strerror(-c.result));
        break;
    case Reactor::Op::send: {
        auto it = std::find(sends_.begin(), sends_.end(), c.token);
        if (it == sends_.end()) return;
        *it = 0;
        if (c.result == -EAGAIN && !write_poll_) write_poll_ = reactor_.poll(fd_, POLLOUT);
        if (c.result == -EAGAIN || c.result == -ENOBUFS || c.result == -ENOMEM)
            tx_retry_ = monotonic_now() + NGTCP2_MILLISECONDS;
        if (c.result < 0 && !socket_loss(c.result))
            throw std::runtime_error(std::string("QUIC sendmsg: ") + std::strerror(-c.result));
        break;
    }
    case Reactor::Op::poll:
        if (c.token == write_poll_) { write_poll_ = 0; tx_retry_ = 0; }
        else return;
        if (c.result < 0 && c.result != -EINTR)
            throw std::runtime_error(std::string("QUIC UDP readiness: ") + std::strerror(-c.result));
        break;
    default: break;
    }
}

void Transport::pump(MonoTime now) {
    if (!rx_ && now >= rx_retry_) {
        rx_retry_ = 0;
        rx_ = reactor_.receive(fd_, local_, Reactor::receive_limit, receive_packet_capacity);
        if (!rx_) rx_retry_ = now + NGTCP2_MILLISECONDS;
    }
    for (auto &p : peers_) if (p) {
        if (p->down) {
            if (now >= p->retire) p.reset();
            continue;
        }
        if (!apply_receive_credit(*p)) {
            if (!p->protocol_error) p->invalid("cannot extend QUIC receive credit");
            fail(*p, now, NGTCP2_ERR_CALLBACK_FAILURE);
        } else if (ngtcp2_conn_get_expiry(p->conn) <= now) {
            if (const auto rc = ngtcp2_conn_handle_expiry(p->conn, now)) fail(*p, now, rc);
        }
    }
    if (now < tx_retry_) return;
    if (write_poll_) reactor_.cancel(std::exchange(write_poll_, 0));
    tx_retry_ = 0;
    // Visit each peer once per round. A bounded consecutive burst makes
    // compatible UDP segments adjacent without delaying for a full group.
    // ngtcp2's send quantum and pacing update still apply once per pass.
    std::array<std::size_t, 2 * association_limit> written;
    std::fill_n(written.begin(), peers_.size(), 0);
    for (unsigned packets = 0; packets < Reactor::send_limit;) {
        const auto start = peer_cursor_++ % peers_.size();
        bool progress = false;
        for (std::size_t i = 0; i < peers_.size() && packets < Reactor::send_limit; ++i) {
            const auto pos = (start + i) % peers_.size();
            auto &p = peers_[pos];
            if (!p) continue;
            p->scheduler.preview_attempted = false;
            for (unsigned burst = 0; burst < 8 && packets < Reactor::send_limit; ++burst) {
                if (written[pos] && written[pos] + mtu > ngtcp2_conn_get_send_quantum(p->conn)) break;
                const auto bytes = write_packet(*p, now);
                if (!bytes) break;
                written[pos] += bytes;
                ++packets;
                progress = true;
            }
        }
        if (!progress) break;
    }
    for (std::size_t i = 0; i < peers_.size(); ++i)
        if (written[i] && peers_[i] && !peers_[i]->down) ngtcp2_conn_update_pkt_tx_time(peers_[i]->conn, now);
}

std::optional<MonoTime> Transport::expiry() const noexcept {
    MonoTime when = rx_retry_ ? rx_retry_ : never;
    if (tx_retry_) when = std::min(when, tx_retry_);
    for (const auto &p : peers_) if (p) {
        when = std::min(when, p->down ? p->retire : std::max(tx_retry_, ngtcp2_conn_get_expiry(p->conn)));
        if (config_.strict_draining && p->close_pending)
            when = std::min(when, std::max(tx_retry_, monotonic_now()));
    }
    return when == never ? std::nullopt : std::optional{when};
}

void Transport::retire_record(PeerId id, unsigned band, std::int64_t sid, std::size_t payload,
                              std::size_t flow) noexcept {
    auto *connection = peer(id);
    if (!connection || connection->down) return;
    auto &p = *connection;
    p.input[band].remove(payload);
    if (auto *s = p.find(sid)) {
        s->queued_credit -= flow;
        p.credit(*s, flow);
    } else {
        p.pending_credit += flow;
    }
    p.resume[band] = true;
}

unsigned Transport::credit(const Connection &p, Direction direction) const noexcept {
    if (!p.connected || p.down) return 0;
    const bool bidi = direction == Direction::bidi;
    const auto native = bidi ? ngtcp2_conn_get_streams_bidi_left(p.conn) :
                               ngtcp2_conn_get_streams_uni_left(p.conn);
    unsigned room = bidi ? config_.local_bidi : config_.local_uni;
    for (const auto &s : p.streams)
        if (s && s->local && s->bidi() == bidi) --room;
    return static_cast<unsigned>(std::min<std::uint64_t>(native, room));
}

Stream *Transport::open(Connection &p, Direction direction) {
    if (!credit(p, direction)) return nullptr;
    const bool bidi = direction == Direction::bidi;
    std::int64_t sid = -1;
    const auto err = bidi ? ngtcp2_conn_open_bidi_stream(p.conn, &sid, nullptr) :
                            ngtcp2_conn_open_uni_stream(p.conn, &sid, nullptr);
    if (err == NGTCP2_ERR_STREAM_ID_BLOCKED) return nullptr;
    auto *s = err ? nullptr : p.add(sid, true);
    if (!s || ngtcp2_conn_set_stream_user_data(p.conn, sid, s)) {
        down(p, monotonic_now(), "cannot open QUIC stream", 0, config_.protocol_error);
        return nullptr;
    }
    return s;
}

bool Transport::reset_write(Connection &p, Stream &s, std::uint64_t code) {
    if (p.down || s.closed || !s.can_send() || code > NGTCP2_MAX_VARINT) return false;
    if (s.send_aborted) return true;
    if (const auto rc = ngtcp2_conn_shutdown_stream_write(p.conn, 0, s.id, code)) {
        fail(p, monotonic_now(), rc);
        return false;
    }
    s.abort_send(p.output[s.band], p.tx_pending);
    p.mark_send(s);
    p.writable = true;
    return true;
}

bool Transport::stop_read(Connection &p, Stream &s, std::uint64_t code) {
    if (p.down || s.closed || s.fin_delivered || !s.can_receive() || code > NGTCP2_MAX_VARINT) return false;
    if (s.receive_aborted) return true;
    if (const auto rc = ngtcp2_conn_shutdown_stream_read(p.conn, 0, s.id, code)) {
        fail(p, monotonic_now(), rc);
        return false;
    }
    abort_receive(p, s);
    return true;
}

bool Transport::stream_room(const Stream &s, std::size_t size) noexcept {
    return !s.closed && s.can_send() && !s.finishing && !s.send_aborted && size <= stream_limit - s.sending;
}

void Transport::queue(Connection &p, Stream &s, std::pmr::string &&bytes, bool fin, std::optional<Priority> priority) {
    const auto length = bytes.size();
    if (length) {
        if (!s.output) s.output.emplace(&p.owner.memory());
        s.output->push_back({std::pmr::string(std::move(bytes), &p.owner.memory()), s.end + length,
                            priority.value_or(s.band ? Priority::live : Priority::critical)});
        s.end += length;
        s.sending += length;
        s.tx_pending += length;
        p.tx_pending += length;
        p.output[s.band].add(length);
    }
    s.finishing = fin;
    p.mark_send(s);
}

bool Transport::take_writable(PeerId id) noexcept {
    auto *p = peer(id);
    return p && std::exchange(p->writable, false);
}

void Transport::close(PeerId id) {
    if (auto *p = peer(id)) down(*p, monotonic_now(), "application closed QUIC connection", 0, connection_error);
}

void Transport::close(PeerId id, std::uint64_t code) {
    if (auto *p = peer(id)) down(*p, monotonic_now(), "application closed QUIC connection", 0, code);
}
bool Transport::writing() const noexcept {
    return std::ranges::any_of(sends_, [](IoToken token) { return token != 0; });
}
std::uint16_t Transport::port() const noexcept {
    return ntohs(local_.family() == AF_INET ? reinterpret_cast<const sockaddr_in *>(local_.addr())->sin_port :
                                             reinterpret_cast<const sockaddr_in6 *>(local_.addr())->sin6_port);
}
} // namespace harness::quic_transport

namespace harness {
void quic_set_idle_timeout_ms(unsigned ms) noexcept {
    if (ms < 1000) ms = 1000;
    if (ms > 600000) ms = 600000;
    quic_transport::quic_idle_timeout_ns = static_cast<uint64_t>(ms) * NGTCP2_MILLISECONDS;
}
} // namespace harness
