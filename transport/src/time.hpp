#pragma once

#include <cstdint>

namespace harness {
using MonoTime = std::uint64_t; // CLOCK_MONOTONIC nanoseconds.
MonoTime monotonic_now() noexcept;
} // namespace harness
