#include "runtime/io_replay.hpp"
#include "runtime/endpoint.hpp"

#include <algorithm>
#include <cstring>
#include <stdexcept>

namespace harness::wire {
namespace {
struct ReplayBody {
    unsigned worker;
    const HarnessSplitReplayView &view;
};

bool write_replay(const void *context, std::span<char> out) noexcept
{
    const auto &[worker, view] = *static_cast<const ReplayBody *>(context);
    for (unsigned i = 0; i < view.blocks; ++i) {
        const auto block = callback_on_worker(worker, harness_split_replay_block, &view.route, i);
        if (!block.data || block.size != std::min<std::size_t>(out.size(), HARNESS_SPLIT_REPLAY_BLOCK)) {
            WorkerCall::fail("Invalid replay record in worker mailbox");
            return false;
        }
        std::memcpy(out.data(), block.data, block.size);
        out = out.subspan(block.size);
    }
    return out.empty();
}

bool claim_preview(void *context) noexcept
{
    const auto &[worker, view] = *static_cast<ReplayBody *>(context);
    return callback_on_worker(worker, harness_split_preview_claim, &view, view.frontier.latest);
}
} // namespace

bool same_route(const HarnessSplitRoute &a, const HarnessSplitRoute &b) noexcept
{
    return a.generation == b.generation && a.association == b.association && a.binding_epoch == b.binding_epoch &&
        a.slot == b.slot && a.slot_generation == b.slot_generation &&
        std::memcmp(a.attachment, b.attachment, sizeof(a.attachment)) == 0;
}

bool ReplayEscrow::deliver(Io &io, const HarnessSplitReplayView &view, std::span<char> preview_scratch)
{
    const auto limit = view.frontier.version ? preview_scratch.size() : max_body - 1;
    if (!view.size || view.size > limit || !valid_id(view.route.sequence) ||
        view.blocks != (view.size + HARNESS_SPLIT_REPLAY_BLOCK - 1) / HARNESS_SPLIT_REPLAY_BLOCK)
        throw std::runtime_error("Invalid replay record in worker mailbox");

    ReplayBody body{worker, view};
    // The SHM head stays borrowed through enqueue. On backpressure the
    // stream takes no bytes and the next turn can reuse the same head.
    if (view.frontier.version) {
        std::span<const char> fields;
        if (view.blocks == 1) {
            const auto part = on_worker(worker, harness_split_replay_block, &view.route, 0u);
            if (!part.data || part.size != view.size) throw std::runtime_error("Invalid preview block in worker mailbox");
            fields = {static_cast<const char *>(part.data), part.size};
        } else {
            const auto out = preview_scratch.first(view.size);
            if (!write_replay(&body, out)) return true;
            fields = out;
        }
        io.preview(local, view.frontier.execution, view.frontier.epoch, fields,
                   view.frontier.latest, claim_preview, &body);
        return true;
    }
    return io.durable(local, view.route.sequence, view.size, write_replay, &body);
}
} // namespace harness::wire
