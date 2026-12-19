#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <string_view>

namespace relmoor {
enum class StreamKind : std::uint8_t { control = 0, session = 1, tool = 2, rpc = 4 };
enum class ToolMode : std::uint8_t { dispatch = 0, reconcile = 1 };
using Id = std::array<std::uint8_t, 16>;
using Digest = std::array<std::uint8_t, 32>;
using Signature = std::array<std::uint8_t, 64>;

struct Attempt {
    Id session{};
    std::uint64_t execution = 0, operation = 0, attempt = 0, generation = 0;
    Id nonce{};
    bool operator==(const Attempt &) const = default;
};
struct Preface {
    StreamKind kind = StreamKind::control;
    ToolMode mode = ToolMode::dispatch;
    Attempt attempt{};
};
struct PreviewView {
    std::uint64_t execution_id;
    std::uint32_t epoch;
    std::uint64_t sequence, as_of;
    bool gap;
    std::string_view text, call_id, action;
};
struct Primitive { std::string_view action; std::uint32_t version; };
inline constexpr std::size_t max_chunk = 131'072, max_action = 64;
} // namespace relmoor
