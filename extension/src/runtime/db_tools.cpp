#include "runtime/db_actor_state.hpp"

namespace harness::wire {
extern "C" int harness_tool_stage(HarnessDispatchBatch *batch, HarnessDispatchRecord *record, const HarnessToolGrant *grant)
{
    try {
        // Staging is synchronous on the DB worker and copies into the lane.
        static thread_local relmoor::wire::ToolDispatch message;
        tool_dispatch(message, *grant);
        const auto bytes = message.ByteSizeLong();
        constexpr auto headers = sizeof(Job) + sizeof(HarnessSplitDispatch);
        if (!harness_split_dispatch_stage(batch, headers + bytes, record)) return HARNESS_SPLIT_WAIT;
        return message.SerializeWithCachedSizesToArray(reinterpret_cast<uint8_t *>(record->data + headers)) ==
            reinterpret_cast<uint8_t *>(record->data + record->bytes) ? HARNESS_SPLIT_OK : HARNESS_SPLIT_ERROR;
    } catch (...) {
        return HARNESS_SPLIT_ERROR;
    }
}

extern "C" void harness_tool_stage_headers(const HarnessDispatchRecord *record, const HarnessToolGrant *grant,
                                            const HarnessSplitDispatch *permit)
{
    const auto job = Job::dispatch(tool_address(grant->ref), grant->cancel_requested);
    std::memcpy(record->data, &job, sizeof(job));
    std::memcpy(record->data + sizeof(job), permit, sizeof(*permit));
}

void DbActor::State::publish_grant(Peer &p, Tool &tool, const HarnessToolGrant &g, const HarnessSplitRoute &route,
                   HarnessSplitDispatch &permit, const HarnessDispatchRecord *record)
{
    const auto attempt = tool_address(g.ref);
    int status = HARNESS_SPLIT_GONE;
    if (record) {
        if (permit.operation && authority(p, HARNESS_SPLIT_RUNNER) == BindingStatus::current &&
            harness_split_dispatch_publish(&permit))
            status = harness_split_dispatch_commit(record, &route);
        if (status != HARNESS_SPLIT_OK) harness_split_dispatch_withdraw(&permit);
    } else if (authority(p, HARNESS_SPLIT_RUNNER) == BindingStatus::current) {
        status = send(HARNESS_SPLIT_DISPATCH, route, Job::reconcile(attempt, g.cancel_requested));
    }
    check_ipc(status);
    if (status == HARNESS_SPLIT_OK) {
        tool = {p.route, attempt, permit, !record, g.cancel_requested ? Cancel::sent : Cancel::none};
        if (p.credit > 0) --p.credit;
    } else {
        // A committed fresh offer never gets another dispatch permit.
        // Release this transport credit; subsequent scans reconcile only.
        if (p.credit > 0) { --p.credit; ++p.release_credit; }
        p.retry_tool = now + retry_delay;
    }
}

void DbActor::State::deliver(Peer &p, const HarnessToolCandidate &candidate)
{
    auto *grants = dispatch.grant_buffer();
    const auto &a = p.authority;
    const std::size_t cap = candidate.ref.operation ? 1u :
        std::min<std::size_t>(p.credit, HARNESS_TOOL_OFFER_MAX);
    std::array<Tool *, HARNESS_TOOL_OFFER_MAX> free_slots{};
    const std::size_t slot_count = dispatch.available(free_slots, cap);
    if (!slot_count) return;
    std::array<HarnessSplitDispatch, HARNESS_TOOL_OFFER_MAX> permits{};
    for (std::size_t i = 0; i < slot_count; ++i) {
        const auto route = downlink(p.route);
        permits[i] = {route, 0, 0, route.sequence, static_cast<unsigned>(free_slots[i] - dispatch.slots.data())};
    }
    std::size_t count = 0;
    HarnessDispatchBatch batch{};
    std::array<HarnessDispatchRecord, HARNESS_TOOL_OFFER_MAX> records{};
    const auto result = checked_tool(harness_tool_offer_batch(&a.binding, a.primitives.data(), a.primitive_count,
        &candidate, grants, permits.data(), slot_count, &batch, records.data(), &count));
    p.dispatch_wait = result == HARNESS_TOOL_ABORTED ? 0 : batch.refused;
    if (result == HARNESS_TOOL_PRESSURE) return;
    if (result == HARNESS_TOOL_ABORTED) {
        p.retry_tool = now + retry_delay;
        return;
    }
    p.after_execution = candidate.ref.execution;
    p.after_ordinal = candidate.ordinal;
    if ((result != HARNESS_TOOL_DISPATCH && result != HARNESS_TOOL_RECONCILE) || !count) return;
    for (std::size_t i = 0; i < count; ++i)
        publish_grant(p, *free_slots[i], grants[i], permits[i].route, permits[i], result == HARNESS_TOOL_DISPATCH ? &records[i] : nullptr);
}

int DbActor::State::finish_result(const HarnessFinalResult &result, HarnessSessionOutcome &outcome)
{
    if (!result.has_calls || retry_result) return harness_commit_final(&result, &outcome, nullptr);
    const auto slot = std::ranges::find_if(dispatch.slots, [](const Tool &t) { return !t.route.association; });
    if (slot == dispatch.slots.end()) return harness_commit_final(&result, &outcome, nullptr);

    std::array<Peer *, HARNESS_SPLIT_ASSOCIATIONS> runners;
    std::array<HarnessSplitDispatch, HARNESS_SPLIT_ASSOCIATIONS> permits;
    std::array<HarnessFinalOffer, HARNESS_SPLIT_ASSOCIATIONS> offers;
    HarnessDispatchRecord record{};
    std::size_t count = 0;
    for (std::size_t i = 0; i < peers.size(); ++i) {
        auto &p = peers[(tool_at + i) % peers.size()];
        if (!p.credit || p.release_credit || p.dispatch_wait || p.tool_dirty || p.after_execution || !due(p.retry_tool) ||
            authority(p, HARNESS_SPLIT_RUNNER) != BindingStatus::current) continue;
        const auto route = downlink(p.route);
        runners[count] = &p;
        permits[count] = {route, 0, 0, route.sequence, static_cast<unsigned>(slot - dispatch.slots.begin())};
        const auto &a = p.authority;
        offers[count] = {&a.binding, a.primitives.data(), a.primitive_count,
                         dispatch.grant_buffer(), &permits[count], &record, nullptr, false, false};
        if (count) offers[count - 1].next = &offers[count];
        ++count;
    }
    if (!count) return harness_commit_final(&result, &outcome, nullptr);
    int status = harness_commit_final(&result, &outcome, offers.data());
    if (status == HARNESS_PG_ABORTED && offers[0].attempted)
        return harness_commit_final(&result, &outcome, nullptr);
    if (status == HARNESS_PG_COMMITTED)
        for (std::size_t i = 0; i < count; ++i)
            if (offers[i].issued) {
                publish_grant(*runners[i], *slot, *offers[i].grant, permits[i].route, permits[i], &record);
                break;
            }
    return status;
}

bool DbActor::State::pump_tools()
{
    unsigned used = 0;
    bool more = false;
    for (std::size_t visited = 0; visited < peers.size() && used < pump_turn; ++visited) {
        auto &p = peers[tool_at++ % peers.size()];
        if (authority(p, HARNESS_SPLIT_RUNNER) != BindingStatus::current) continue;
        if (p.release_credit > 0) {
            const int status = send(HARNESS_SPLIT_DISPATCH, downlink(p.route),
                Job::release_credit(p.release_credit), true);
            check_ipc(status);
            if (status != HARNESS_SPLIT_WAIT) p.release_credit = 0;
            continue;
        }
        if (!p.credit || !p.tool_dirty || !due(p.retry_tool)) continue;
        auto free = std::ranges::find_if(dispatch.slots, [](const Tool &t) { return !t.route.association; });
        if (free == dispatch.slots.end() ||
            !harness_split_room(HARNESS_SPLIT_DISPATCH, p.dispatch_wait ? p.dispatch_wait : sizeof(Job), false)) continue;
        p.dispatch_wait = 0;
        if (!p.after_execution) p.scan_tool_change = tool_change;
        std::array<HarnessToolCandidate, batch_limit> candidates;
        std::size_t count;
        const auto &a = p.authority;
        const auto result = checked_tool(harness_tool_candidates(&a.binding, a.primitives.data(), a.primitive_count,
            p.after_execution, p.after_ordinal, candidates.data(), candidates.size(), &count));
        ++used;
        if (result == HARNESS_TOOL_ABORTED) { p.retry_tool = now + retry_delay; due(p.retry_tool); continue; }
        if (result != HARNESS_TOOL_OK) { p.tool_dirty = false; continue; }
        bool tried = false;
        for (std::size_t i = 0; i < count; ++i) {
            const auto &candidate = candidates[i];
            if (candidate.ref.operation) {
                const auto address = tool_address(candidate.ref);
                const auto entries = std::span(p.parked).first(p.park_count);
                const auto parked = std::ranges::find(entries, address, &Parked::attempt);
                if (dispatch.find(address) || (parked != entries.end() &&
                    (!candidate.cancel_requested || parked->cancel_requested))) {
                    p.after_execution = candidate.ref.execution;
                    p.after_ordinal = candidate.ordinal;
                    continue;
                }
            }
            tried = true;
            deliver(p, candidate);
            break;
        }
        if (!tried && count < candidates.size()) {
            p.after_execution = 0;
            p.after_ordinal = 0;
            p.tool_dirty = p.wrap || p.scan_tool_change != tool_change;
            p.wrap = false;
        }
        more |= p.credit > 0 && p.tool_dirty && !p.dispatch_wait && due(p.retry_tool);
    }
    return more || used == pump_turn;
}
} // namespace harness::wire
