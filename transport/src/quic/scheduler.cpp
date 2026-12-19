#include "quic/transport.hpp"

#include <algorithm>
#include <bit>
#include <cstring>
#include <stdexcept>
#include <utility>
#include <variant>

namespace harness::quic_transport {
namespace {
constexpr std::size_t datagram_frame_overhead = 3, packet_overhead_headroom = 64;

struct CloseFlight {};
struct DatagramFlight {
    Priority priority;
    std::span<const char> bytes;
    bool out_of_turn = false;
};
struct StreamFlight {
    Priority priority;
    Stream *stream;
    bool out_of_turn = false;
};
struct AckFlight {
    Priority priority;
    bool out_of_turn = false;
};
using Flight = std::variant<CloseFlight, DatagramFlight, StreamFlight, AckFlight>;

bool uses_reserved_lease(const Flight &flight) noexcept {
    if (std::holds_alternative<CloseFlight>(flight) || std::holds_alternative<AckFlight>(flight)) return true;
    if (const auto *dg = std::get_if<DatagramFlight>(&flight)) return dg->priority == Priority::critical;
    const auto &st = std::get<StreamFlight>(flight);
    return !st.stream || !st.stream->band;
}

} // namespace

bool Transport::send_credit(Connection &p, const Stream &s) noexcept {
    return s.next_frame == s.frame_count() ||
           (ngtcp2_conn_get_max_data_left(p.conn) > (s.band ? p.bulk_flow_reserve : 0) &&
            ngtcp2_conn_get_max_stream_data_left(p.conn, s.id));
}

Stream *Transport::choose_stream(Connection &p, Priority priority, [[maybe_unused]] std::size_t &probes) noexcept {
    const auto band = unsigned(priority);
    const auto cursor = p.scheduler.send_cursor[band];
    auto mask = std::rotr(p.scheduler.send_ready[band], int(cursor));
    while (mask) {
        const auto pos = (cursor + unsigned(std::countr_zero(mask))) & 63U;
        mask &= mask - 1;
        auto &s = *p.streams[pos];
#ifdef HARNESS_TRANSPORT_METRICS
        ++probes;
#endif
        // A STOP can shut off ngtcp2's write half while credit is zero.
        // Reconsider that writer once per ingress generation.
        if (s.write_blocked_generation == p.rx_generation && s.next_frame != s.frame_count()) continue;
        return &s;
    }
    return nullptr;
}

bool Transport::datagrams(const Connection &p) const noexcept {
    if (!config_.datagrams || !p.connected || p.down) return false;
    const auto *remote = ngtcp2_conn_get_remote_transport_params(p.conn);
    return remote && remote->max_datagram_frame_size >= datagram_capacity + datagram_frame_overhead;
}

std::size_t Transport::write_packet(Connection &p, MonoTime now) {
    auto &sched = p.scheduler;
    bool suppress_datagram = std::exchange(sched.datagram_deferred, false);
    const auto *callbacks = config_.callbacks;

    const auto next_flight = [&](std::size_t &probes) noexcept -> Flight {
        if (p.down) return CloseFlight{};
        const auto stream = [&](Priority which) {
            return sched.send_ready[unsigned(which)] ? choose_stream(p, which, probes) : nullptr;
        };
        const auto peek = [&](Priority which) -> std::span<const char> {
            if (suppress_datagram || !p.datagram_authorized || !(sched.datagram_ready & priority_bit(which))) return {};
            return callbacks->peek_datagram(p, which, now);
        };
        auto priority = Priority::critical;
        for (unsigned i = 0; i < PacketScheduler::weight.size(); ++i) {
            priority = Priority(sched.service_class);
            Stream *s = stream(priority);
            std::span<const char> datagram;
            if (priority == Priority::critical && (!s || sched.probe_turn)) {
                datagram = peek(priority);
            } else if (priority == Priority::rpc && !sched.preview_attempted && p.datagram_authorized &&
                       (sched.datagram_ready & priority_bit(priority)) &&
                       !(sched.datagram_ready & priority_bit(Priority::critical)) &&
                       !suppress_datagram && !stream(Priority::critical)) {
                datagram = peek(priority);
                if (!datagram.empty()) sched.preview_attempted = true;
            }
            if (!datagram.empty()) return DatagramFlight{priority, datagram, false};
            if (s) return StreamFlight{priority, s, false};
            sched.advance_priority();
        }
        return AckFlight{priority, false};
    };

    const auto critical_fallback = [&](std::size_t &probes) noexcept -> Flight {
        Stream *s = sched.send_ready[unsigned(Priority::critical)] ? choose_stream(p, Priority::critical, probes) : nullptr;
        if ((!s || sched.probe_turn) && !suppress_datagram && p.datagram_authorized &&
            (sched.datagram_ready & priority_bit(Priority::critical))) {
            const auto datagram = callbacks->peek_datagram(p, Priority::critical, now);
            if (!datagram.empty()) return DatagramFlight{Priority::critical, datagram, true};
        }
        if (s) return StreamFlight{Priority::critical, s, true};
        return AckFlight{Priority::critical, true};
    };

    while (!p.down || p.close_pending) {
        std::size_t probes = 0;
        Flight flight = next_flight(probes);
        const bool reserved = uses_reserved_lease(flight);
        auto lease = reactor_.reserve_send(reserved);
        if (!lease && !reserved) {
            // Bulk must not spend the reserved lease or its weighted budget here.
            flight = critical_fallback(probes);
            lease = reactor_.reserve_send(true);
        }
#ifdef HARNESS_TRANSPORT_METRICS
        ++metrics_.eligible_probes[std::min(probes, metrics_.eligible_probes.size() - 1)];
#endif
        if (!lease) return 0;

        ngtcp2_path_storage outgoing;
        ngtcp2_path_storage_zero(&outgoing);
        // The UDP reactor carries pktinfo addresses, not IP traffic classes.
        // Omit TX packet info so ngtcp2 does not account for ECN we do not send.
        ngtcp2_ssize size = 0;
        bool parked = false, served = false, retry_loop = false;
        Priority served_priority = Priority::critical;
        bool served_datagram = false, served_out_of_turn = false;

        if (std::holds_alternative<CloseFlight>(flight)) {
            size = ngtcp2_conn_write_connection_close(p.conn, &outgoing.path, nullptr, lease.bytes.data(), mtu,
                                                      &p.close_error, now);
            p.close_pending = false;
        } else if (const auto *dg = std::get_if<DatagramFlight>(&flight)) {
            const auto path_limit = ngtcp2_conn_get_path_max_tx_udp_payload_size(p.conn);
            if (dg->bytes.size() > datagram_capacity || dg->bytes.size() + packet_overhead_headroom > path_limit) {
                callbacks->consume_datagram(p, dg->priority);
                suppress_datagram = true;
                retry_loop = true;
            } else {
                int accepted = 0;
                size = ngtcp2_conn_write_datagram(p.conn, &outgoing.path, nullptr, lease.bytes.data(), mtu,
                    &accepted, NGTCP2_WRITE_DATAGRAM_FLAG_NONE, 0,
                    reinterpret_cast<const std::uint8_t *>(dg->bytes.data()), dg->bytes.size(), now);
                if (size == NGTCP2_ERR_INVALID_STATE || size == NGTCP2_ERR_INVALID_ARGUMENT) {
                    callbacks->consume_datagram(p, dg->priority);
                    suppress_datagram = true;
                    retry_loop = true;
                } else if (accepted) {
                    callbacks->consume_datagram(p, dg->priority);
                    served = true;
                    served_priority = dg->priority;
                    served_datagram = true;
                    served_out_of_turn = dg->out_of_turn;
                } else if (!size) {
                    // Keep the oldest DATAGRAM queued and try the reliable writer instead.
                    suppress_datagram = true;
                    retry_loop = true;
                } else if (size > 0) {
                    sched.datagram_deferred = true;
                }
            }
        } else {
            Stream *s = nullptr;
            Priority priority = Priority::critical;
            bool out_of_turn = false;
            if (const auto *st = std::get_if<StreamFlight>(&flight)) {
                s = st->stream;
                priority = st->priority;
                out_of_turn = st->out_of_turn;
            } else {
                const auto &ack = std::get<AckFlight>(flight);
                priority = ack.priority;
                out_of_turn = ack.out_of_turn;
            }
            std::array<ngtcp2_vec, 16> vec;
            auto n = s ? s->vectors(vec) : 0;
            bool fin = s && s->finishing && s->next_frame + n == s->frame_count();
            if (s && s->band && p.bulk_flow_reserve && n) {
                const auto native = ngtcp2_conn_get_max_data_left(p.conn);
                auto left = native - std::min(native, p.bulk_flow_reserve);
                if (left < mtu) {
                    for (std::size_t i = 0; i < n; ++i) {
                        if (vec[i].len > left) {
                            if (left) vec[i++].len = static_cast<std::size_t>(left);
                            n = i;
                            fin = false;
                            break;
                        }
                        left -= vec[i].len;
                    }
                }
            }
            if (s) {
                sched.send_cursor[unsigned(priority)] = (s->index + 1) & 63U;
                parked = !send_credit(p, *s);
                if (parked) s->write_blocked_generation = p.rx_generation;
#ifdef HARNESS_TRANSPORT_METRICS
                if (parked && s->next_frame != s->frame_count()) {
                    metrics_.connection_blocked += ngtcp2_conn_get_max_data_left(p.conn) <=
                        (s->band ? p.bulk_flow_reserve : 0);
                    metrics_.stream_blocked += !ngtcp2_conn_get_max_stream_data_left(p.conn, s->id);
                }
#endif
            }
            ngtcp2_ssize submitted = -1;
            size = ngtcp2_conn_writev_stream(p.conn, &outgoing.path, nullptr, lease.bytes.data(), mtu, &submitted,
                fin ? NGTCP2_WRITE_STREAM_FLAG_FIN : NGTCP2_WRITE_STREAM_FLAG_NONE, s ? s->id : -1, vec.data(), n, now);
            if (size == NGTCP2_ERR_STREAM_SHUT_WR || size == NGTCP2_ERR_STREAM_NOT_FOUND) {
                s->abort_send(p.output[s->band], p.tx_pending);
                p.mark_send(*s);
                p.writable = true;
                if (const auto *reason = p.on_write_stopped(s->address())) size = p.invalid(reason);
                else retry_loop = true;
            } else if (size == NGTCP2_ERR_STREAM_DATA_BLOCKED) {
                s->write_blocked_generation = p.rx_generation;
                parked = true;
                size = ngtcp2_conn_write_pkt(p.conn, &outgoing.path, nullptr, lease.bytes.data(), mtu, now);
            } else if (size >= 0 && s && submitted >= 0) {
                p.tx_pending -= static_cast<std::size_t>(submitted);
                s->submitted(static_cast<std::size_t>(submitted), fin);
                p.mark_send(*s);
                served = submitted > 0 || (fin && s->fin_sent);
                served_priority = priority;
                served_out_of_turn = out_of_turn;
            }
        }

        if (retry_loop) {
            reactor_.cancel(lease.token);
            continue;
        }
        if (size <= 0) {
            reactor_.cancel(lease.token);
            if (size < 0 && !p.down) {
                fail(p, now, static_cast<int>(size));
                continue;
            }
            if (parked) continue; // Other streams and ACK/recovery are still eligible.
            return 0;
        }
        if (served) sched.on_served(served_priority, served_datagram, served_out_of_turn);
        UdpPath path;
        if (!copy_path(path, outgoing.path)) {
            reactor_.cancel(lease.token);
            throw std::runtime_error("invalid QUIC output path");
        }
        if (p.down) {
            p.close_size = size;
            p.close_path = path;
            std::memcpy(p.close_bytes.data(), lease.bytes.data(), size);
            p.resend_close = now + ngtcp2_conn_get_pto(p.conn);
        }
        queue_packet(lease, path, size);
        return static_cast<std::size_t>(size);
    }
    return 0;
}

} // namespace harness::quic_transport
