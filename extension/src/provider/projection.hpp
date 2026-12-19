#pragma once

#include "util/json.hpp"
#include "provider/provider.hpp"

#include <array>
#include <limits>
#include <vector>

namespace harness {
namespace [[gnu::visibility("hidden")]] projection {
using Json = json::Value;
inline constexpr unsigned version = 1;
inline constexpr std::size_t max_context_result = 262144;
inline constexpr std::size_t max_chunk_bytes = 16384;
inline constexpr unsigned max_tool_chunks = 2048;
inline constexpr std::size_t max_identity_bytes = 128;
inline constexpr std::size_t max_completion_detail = 4096;
inline constexpr std::uint64_t max_database_id = std::numeric_limits<std::int64_t>::max();
inline constexpr std::array outcomes = {"", "succeeded", "failed", "declined", "canceled", "timed_out", "ambiguous"};

bool valid_text(std::string_view text, std::size_t max_size, bool allow_empty = false);
bool valid_session(std::string_view id);
bool valid_id(std::uint64_t id);
bool valid_model(std::string_view model);
inline constexpr std::size_t max_output = 8 * 1024 * 1024;
inline constexpr std::size_t max_arguments = 262144;
inline constexpr std::size_t max_calls = 16;
// response is already strictly parsed; arguments uses a separate arena so
// validation never invalidates the outer response or its decoded strings.
Provider::Result project_result(json::Pool &arguments, Json response, std::pmr::memory_resource &);
// Rebuild structured calls after a split mailbox transfer without copying the
// argument bytes into that mailbox a second time.
bool extract_v2_calls(json::Pool &output, json::Pool &arguments, std::string_view canonical,
                      std::pmr::vector<Provider::Call> &calls);
} // namespace projection
} // namespace harness
