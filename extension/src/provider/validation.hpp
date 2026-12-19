#pragma once

#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <string_view>
#include <system_error>

namespace harness::provider_validation {
inline bool not_before(std::string_view raw, std::uint64_t now) {
    if (raw.empty()) return true;
    std::uint64_t value = 0;
    const auto [end, error] = std::from_chars(raw.data(), raw.data() + raw.size(), value);
    return error == std::errc{} && end == raw.data() + raw.size() && (value <= now || value - now <= 5);
}
inline std::size_t delta_cut(std::string_view text) {
    if (text.empty() || (static_cast<unsigned char>(text.front()) & 0xc0) == 0x80) return 0;
    auto n = std::min<std::size_t>(text.size(), 16 * 1024);
    while (n > 0 && n != text.size() && (static_cast<unsigned char>(text[n]) & 0xc0) == 0x80) --n;
    return n;
}
}
