#pragma once

#include "relmoor/types.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <memory_resource>
#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace harness::wire {
inline constexpr std::string_view alpn = "harness";
inline constexpr std::size_t max_body = 1'048'576, max_frame = max_body + 4;
inline constexpr std::size_t max_display = max_body - 1024, max_preview = 4096, max_hello = 8192;
using relmoor::max_chunk, relmoor::max_action;
inline constexpr std::size_t max_primitives = 64;
inline constexpr std::uint64_t signed_max = 0x7fff'ffff'ffff'ffffULL;
using relmoor::StreamKind, relmoor::ToolMode, relmoor::Attempt, relmoor::Preface;
using relmoor::Id, relmoor::Signature, relmoor::Digest, relmoor::Primitive;
enum class Code : std::uint64_t {
    no_error = 0, protocol_error = 1, auth_failed = 2, superseded = 3,
    stream_detached = 0x10, stream_aborted = 0x11, stream_invalid_frame = 0x12,
};
enum class Parse { incomplete, blocked, complete, invalid };
inline constexpr std::size_t max_preface = 66;

bool valid_id(std::uint64_t) noexcept;
Parse read_preface(std::span<const char>, Preface &, std::size_t &used, bool fin = false) noexcept;
std::size_t write_preface(const Preface &, std::span<char, max_preface>) noexcept;
std::size_t write_length(std::size_t, std::span<char, 4>) noexcept;
Parse read_length(std::span<const char>, std::size_t &value, std::size_t &used, bool fin = false) noexcept;

struct ReadRecord {
    Parse result;
    std::size_t admitted = 0; // Nonzero charges these bytes and one descriptor exactly once.
};

// One partially assembled record. The adapter owns the byte/slot budget.
// On blocked, only prefix bytes can have been consumed; no body was buffered.
// A contiguous body is borrowed, otherwise fragments assemble into one buffer.
// Before disposing of the input span, consume view() synchronously and
// discard(), or take() an owned record to transfer the charge to the queue.
class Decoder {
public:
    explicit Decoder(std::pmr::memory_resource &memory = *std::pmr::new_delete_resource()) noexcept : body_(&memory) {}
    ReadRecord read(std::span<const char> &, std::size_t byte_room, bool slot_room,
                    std::size_t max = max_body);
    bool at_boundary() const noexcept { return !prefix_size_; }
    bool complete() const noexcept { return admitted_ && filled_ == expected_; }
    std::string_view view() const noexcept; // Precondition: complete().
    std::pmr::string take(); // Precondition: complete().
    std::size_t discard() noexcept;

private:
    void clear() noexcept;
    std::array<char, 4> prefix_{};
    unsigned prefix_size_ = 0;
    std::size_t expected_ = 0, filled_ = 0;
    bool admitted_ = false;
    std::string_view borrowed_;
    std::pmr::string body_;
};

} // namespace harness::wire
