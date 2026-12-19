#include "runtime/io_actor_state.hpp"

namespace harness::wire {
using namespace io_actor_detail;

ReplayEscrow *IoActor::State::escrow(AttachmentAddress address) noexcept
{
    for (auto &entry : attachments)
        if (entry.route.slot && entry.local == address) return &entry;
    return nullptr;
}

std::optional<AttachmentAddress> IoActor::State::attachment_scope(const Peer &p, const Job &job) const noexcept
{
    const auto incarnation = job.incarnation();
    if (!incarnation) return {};
    return AttachmentAddress{generation, p.native, incarnation, job.attachment_slot()};
}

ReplayEscrow *IoActor::State::escrow(const HarnessSplitRoute &route, std::optional<AttachmentAddress> scope) noexcept
{
    auto *e = scope ? escrow(*scope) : nullptr;
    return e && (!route.slot || same_route(route, e->route)) ? e : nullptr;
}

void IoActor::State::detach(AttachmentAddress address) noexcept
{
    if (auto *entry = escrow(address)) {
        entry->reset = true;
        callback_on_worker(entry->worker, harness_split_attachment_retire, &entry->route);
        if (WorkerCall::failed()) return;
    }
}

void IoActor::State::closed(AttachmentAddress address) noexcept
{
    if (auto *entry = escrow(address)) {
        callback_on_worker(entry->worker, harness_split_attachment_retire, &entry->route);
        if (WorkerCall::failed()) return;
        callback_on_worker(entry->worker, harness_split_attachment_ack, &entry->route);
        if (WorkerCall::failed()) return;
        *entry = {};
    }
}

bool IoActor::State::durable(std::uint64_t commit_lsn, std::uint64_t flushed) noexcept
{
    if (commit_lsn <= flushed) return true;
    if (!harness_pg_wal_worker_online())
        flush_retry = now + flush_retry_ns;
    return false;
}

bool IoActor::State::replay(std::uint64_t flushed)
{
    bool more = false;
    const auto start = replay_cursor;
    replay_cursor = (start + 1) % HARNESS_SPLIT_ATTACHMENTS;
    for (unsigned w = 0; w < worker_count; ++w) {
        if (!worker_online(w)) continue;
        auto &work = replay_work[w];
        const auto next = on_worker(w, harness_split_replay_work_change);
        if (!work.replay_pending) {
            if (!work.replay_lsn_gated && next == work.replay_seen) continue;
            if (work.replay_lsn_gated && next == work.replay_scanned &&
                !durable(work.replay_lsn_gated, flushed)) continue;
        }
        work.replay_scanned = next;
        work.replay_pending = false;
        work.replay_lsn_gated = 0;
        for (std::size_t i = 0; i < HARNESS_SPLIT_ATTACHMENTS; ++i) {
            auto &e = attachments[w * HARNESS_SPLIT_ATTACHMENTS + (start + i) % HARNESS_SPLIT_ATTACHMENTS];
            if (!e.route.slot || e.reset || e.route.generation != workers[w].generation) continue;
            HarnessSplitRoute slot;
            bool retiring;
            if (!on_worker(w, harness_split_attachment_get, e.route.slot, &slot, &retiring) || !same_route(e.route, slot)) continue;
            if (retiring) {
                e.reset = true;
                io.reset_attachment(e.local);
                more = true;
                continue;
            }
            auto *p = native_peer(e.local.association);
            if (!p) continue;
            const auto authority = current(*p, HARNESS_SPLIT_CLIENT);
            if (authority != BindingStatus::current) {
                work.replay_pending |= authority == BindingStatus::unavailable;
                continue;
            }
            HarnessSplitReplayView view;
            if (on_worker(w, harness_split_replay_peek, &e.route, &view) != HARNESS_SPLIT_OK) continue;
            if (!durable(view.commit_lsn, flushed)) {
                if (!work.replay_lsn_gated || view.commit_lsn < work.replay_lsn_gated)
                    work.replay_lsn_gated = view.commit_lsn;
                continue;
            }
            const bool delivered = e.deliver(io, view, preview_scratch);
            WorkerCall::check();
            // A successful dequeue can uncover another row without a new
            // producer notification. A blocked row waits for transport credit.
            work.replay_pending |= !delivered || view.more;
            if (!delivered) continue;
            on_worker(w, harness_split_replay_consume, &view.route);
            more = true;
        }
        if (!work.replay_pending && !work.replay_lsn_gated) work.replay_seen = next;
    }
    return more;
}

} // namespace harness::wire
