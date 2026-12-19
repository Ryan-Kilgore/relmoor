#pragma once

#include "pg/memory/arena.hpp"
#include "pg/memory/protobuf.hpp"
#include "runtime/db.hpp"
#include "runtime/link.hpp"
#include "time.hpp"

namespace harness::wire {

using ReplayMessages = PgProtoScratch<relmoor::wire::DurableEvent, HARNESS_EVENT_TOOL_OBSERVATION + 1>;

struct ReplayAttachment {
    HarnessSplitRoute route{};
    Id session{};
    unsigned local_slot = 0;
    std::uint64_t incarnation = 0, queued = 0, latest = 0;
    bool dirty = true, ending = false;
    std::optional<std::uint64_t> wait_credit{};
    MonoTime retry_at = 0;
    // A blocked page owns these bytes until credit returns or the slot retires.
    struct Row {
        std::optional<std::pmr::vector<char>> data;
        std::uint64_t sequence = 0;
    };
    std::array<Row, HARNESS_REPLAY_ROWS> pending{};
    std::size_t pending_at = 0, pending_count = 0;

    void clear_pending() noexcept;
    bool deliver(const Replay &, std::uint64_t frontier_sample, std::uint64_t credit,
                 std::span<char> scratch, PgBuddyResource &, ReplayMessages &);
    bool flush(std::uint64_t credit);
    int send_row(std::uint64_t sequence, std::string_view bytes, std::uint64_t credit);
    bool retain(std::uint64_t sequence, std::string_view bytes, PgBuddyResource &);
};

struct ReplayDelivery {
    std::array<ReplayAttachment, HARNESS_SPLIT_ATTACHMENTS> slots{};
    std::size_t cursor = 0;

    ReplayAttachment &next() noexcept { return slots[cursor++ % slots.size()]; }
};

enum class Cancel { none, pending, sent };
struct Tool {
    HarnessSplitRoute route{};
    Attempt attempt{};
    HarnessSplitDispatch permit{};
    bool reconciled = false;
    Cancel cancel = Cancel::none;
};

struct ToolDispatch {
    ToolDispatch(PgBumpResource &, unsigned limit);
    Tool *find(const Attempt &);
    static void retire(Tool &);
    std::size_t available(std::array<Tool *, HARNESS_TOOL_OFFER_MAX> &, std::size_t limit);
    HarnessToolGrant *grant_buffer();

    std::pmr::vector<Tool> slots;

private:
    const std::span<HarnessToolGrant> grants;
};

struct Inference {
    std::uint64_t execution = 0;
    std::uint32_t epoch = 0;
    Id session{};
    bool cancel = false;
};

struct InferenceHandoff {
    static constexpr std::size_t input_bytes = HARNESS_CONTEXT_BYTES + HARNESS_MEMORY_BYTES;
    explicit InferenceHandoff(PgBumpResource &);
    Inference *reserve(HarnessBeginBuffer &);
    void publish(Inference &, const HarnessBeginIntent &, std::uint64_t generation);

    std::array<Inference, 8> slots{};
    bool published = false;

private:
    const std::span<char> begin_input, begin_metadata;
};
} // namespace harness::wire
