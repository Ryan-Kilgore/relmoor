#pragma once
#include <cstdint>
#include <memory_resource>
#include <optional>
#include <string>
#include <string_view>
namespace harness::json { class Pool; }
namespace harness::provider_internal {
std::uint64_t unix_time();
bool alnum(char c);
bool opaque(std::string_view, std::size_t limit);
bool displayable(std::string_view, std::size_t limit);
bool equal_secret(std::string_view, std::string_view);
// The returned identity borrows the JSON pool until its next read.
struct Identity { std::string_view subject, email; };
std::optional<Identity> verify_identity(json::Pool &, std::string_view token, std::string_view key_document,
                                        std::string_view client, std::string_view nonce, std::pmr::memory_resource &);
}
