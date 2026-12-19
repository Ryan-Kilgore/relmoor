#pragma once

#include <algorithm>
#include <cstddef>

namespace relmoor::detail {
// Body lengths include the one-byte opcode and exclude the BE32 frame prefix.
constexpr std::size_t typed_runner_size(std::size_t child) noexcept {
    return 1 + child;
}

constexpr std::size_t runner_chunk_limit(std::size_t chunk, std::size_t frame) noexcept {
    constexpr std::size_t header = 1 + 4 + 1;
    return frame > header ? std::min(chunk, frame - header) : 0;
}
} // namespace relmoor::detail
