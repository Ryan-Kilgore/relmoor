#pragma once
#include <array>
#include <cstddef>
#include <cstdint>
#include <string_view>

// Printable, high-entropy bytes are stable across the provider and runner.
// They avoid JSON escaping while preventing repeated-byte TOAST compression.
inline const std::array<char, 8 * 16 * 1024> &bench_tool_payload()
{
    static const auto bytes = [] {
        std::array<char, 8 * 16 * 1024> result{};
        constexpr std::string_view alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
        std::uint64_t random = 0x9e3779b97f4a7c15ULL;
        for (auto &byte : result) {
            random ^= random << 13;
            random ^= random >> 7;
            random ^= random << 17;
            byte = alphabet[random & 63];
        }
        return result;
    }();
    return bytes;
}
