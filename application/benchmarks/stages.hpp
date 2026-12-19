#pragma once

#include <cstdint>

namespace harness::fixture_stage {
enum Kind : std::uint32_t {
    provider_parse = 1, delta_transaction, replay_admission, quic_enqueue,
    tool_admission, tool_chunk, tool_settlement, tool_receipt,
    tool_received_receipt, tool_received_chunk, tool_received_completion, tool_commit
};

// Fixed little-endian Linux benchmark file ABI (fixture_provider_stage_trace.py).
// key identifies an epoch for provider/transaction rows, and a durable sequence
// for replay/QUIC rows. tag is a transfer serial, attempted bytes, or peer ID.
// Tool marks carry the operation ID (zero for admission) and use key=1
// except for chunks, whose key is their sequence number.
struct Sample {
    std::uint64_t start_ns, end_ns, execution, key, offset, bytes, tag;
    std::int32_t status, detail;
    std::uint32_t pid, kind;
};

[[gnu::visibility("hidden")]] std::uint64_t now() noexcept; // Zero when capture is disabled.
[[gnu::visibility("hidden")]] void record(Kind kind, const Sample &sample) noexcept;

} // namespace harness::fixture_stage
