#include "runtime/db_delivery.hpp"

#include <algorithm>

namespace harness::wire {

int ReplayAttachment::send_row(std::uint64_t sequence, std::string_view bytes, std::uint64_t credit)
{
    auto destination = route;
    destination.sequence = sequence;
    const HarnessSplitPart part{bytes.data(), bytes.size()};
    const int status = harness_split_replay_send(&destination, &part, 1);
    if (status == HARNESS_SPLIT_ERROR) throw std::runtime_error("Invalid replay lane operation");
    if (status == HARNESS_SPLIT_OK) queued = sequence;
    if (status == HARNESS_SPLIT_WAIT) wait_credit = credit;
    return status;
}

bool ReplayAttachment::retain(std::uint64_t sequence, std::string_view bytes, PgBuddyResource &storage)
{
    if (pending_count == pending.size())
        throw std::runtime_error("RELMOOR replay page exceeds row capacity");
    auto &row = pending[pending_count];
    try {
        row.data.emplace(bytes.begin(), bytes.end(), &storage);
    } catch (const std::bad_alloc &) {
        return false;
    }
    row.sequence = sequence;
    ++pending_count;
    return true;
}

void ReplayAttachment::clear_pending() noexcept
{
    while (pending_at < pending_count)
        pending[pending_at++] = {};
    pending_at = pending_count = 0;
}

bool ReplayAttachment::deliver(const Replay &replay, std::uint64_t sample, std::uint64_t credit,
                               std::span<char> scratch, PgBuddyResource &storage,
                               ReplayMessages &messages)
{
    const auto &view = replay.state;
    latest = view.latest_sequence;
    const HarnessSplitFrontier frontier{sample, view.latest_sequence, view.execution, view.epoch};
    harness_split_frontier_publish(&route, &frontier);
    bool blocked = false;
    for (std::size_t i = 0; i < view.page.count; ++i) {
        messages.begin();
        std::uint64_t seq;
        const auto bytes = messages.use(replay.kind(i), [&](auto &record) {
            replay.record(record, i);
            seq = record.sequence();
            return encode(record, scratch.first(max_body - 1)); // The stream adds an opcode.
        });
        if (!bytes)
            throw std::runtime_error("Invalid contiguous RELMOOR replay row");
        if (blocked) {
            const auto expected = pending_count ? pending[pending_count - 1].sequence + 1 : queued + 1;
            if (seq != expected) throw std::runtime_error("Invalid contiguous RELMOOR replay row");
            if (!retain(seq, *bytes, storage)) break;
            continue;
        }
        if (seq != queued + 1)
            throw std::runtime_error("Invalid contiguous RELMOOR replay row");
        const int status = send_row(seq, *bytes, credit);
        if (status == HARNESS_SPLIT_WAIT) {
            blocked = true;
            // A full pool leaves the unsent suffix in PostgreSQL for the
            // next read from queued, after credit returns.
            if (!retain(seq, *bytes, storage)) break;
            continue;
        }
        if (status != HARNESS_SPLIT_OK) { blocked = true; break; }
    }
    dirty = pending_at < pending_count || queued < view.latest_sequence;
    return dirty && !blocked;
}

bool ReplayAttachment::flush(std::uint64_t credit)
{
    wait_credit.reset();
    bool blocked = false;
    while (pending_at < pending_count) {
        auto &row = pending[pending_at];
        const int status = send_row(row.sequence, {row.data->data(), row.data->size()}, credit);
        if (status != HARNESS_SPLIT_OK) { blocked = true; break; }
        pending[pending_at++] = {};
    }
    if (pending_at == pending_count) pending_at = pending_count = 0;
    dirty = pending_at < pending_count || queued < latest;
    return dirty && !blocked;
}

ToolDispatch::ToolDispatch(PgBumpResource &arena, unsigned limit)
    : slots(std::min<unsigned>(limit, HARNESS_SPLIT_DISPATCHES), &arena),
      grants(arena.buffer<HarnessToolGrant>(HARNESS_TOOL_OFFER_MAX)) {}

HarnessToolGrant *ToolDispatch::grant_buffer()
{
    return grants.data();
}

Tool *ToolDispatch::find(const Attempt &attempt)
{
    const auto t = std::ranges::find(slots, attempt, &Tool::attempt);
    return t == slots.end() || !t->route.association ? nullptr : &*t;
}

void ToolDispatch::retire(Tool &tool)
{
    if (tool.permit.token) harness_split_dispatch_withdraw(&tool.permit);
    tool = {};
}

std::size_t ToolDispatch::available(std::array<Tool *, HARNESS_TOOL_OFFER_MAX> &out, std::size_t limit)
{
    std::size_t n = 0;
    for (auto &t : slots) {
        if (!t.route.association) {
            out[n++] = &t;
            if (n >= limit) break;
        }
    }
    return n;
}

InferenceHandoff::InferenceHandoff(PgBumpResource &arena)
    : begin_input(arena.buffer<char>(input_bytes)),
      begin_metadata(arena.buffer<char>(HARNESS_BEGIN_METADATA_BYTES)) {}

Inference *InferenceHandoff::reserve(HarnessBeginBuffer &buffer)
{
    if (!harness_split_start_room()) return nullptr;
    auto free = std::ranges::find(slots, std::uint64_t{0}, &Inference::execution);
    if (free == slots.end()) return nullptr;
    buffer = {{}, begin_metadata.data(), begin_input.data()};
    return &*free;
}

void InferenceHandoff::publish(Inference &slot, const HarnessBeginIntent &intent, std::uint64_t generation)
{
    const auto size = std::max({std::size_t{intent.model.offset} + intent.model.size,
        std::size_t{intent.instructions.offset} + intent.instructions.size,
        std::size_t{intent.tools.offset} + intent.tools.size});
    const auto job = Job::infer(intent.execution, intent.epoch);
    const HarnessSplitPart parts[] = {header(job), header(intent), {begin_metadata.data(), size},
                                     {begin_input.data(), intent.input_size}};
    HarnessSplitRoute route{};
    route.generation = generation;
    route.sequence = intent.execution;
    if (harness_split_start_send(&route, parts, std::size(parts)) != HARNESS_SPLIT_OK)
        throw std::runtime_error("RELMOOR START intent lost its admitted mailbox");
    slot = {intent.execution, intent.epoch, copy_id(intent.session)};
    published = true;
}

} // namespace harness::wire
