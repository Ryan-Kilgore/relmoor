#pragma once

#include <cstdint>
#include <string_view>

namespace harness::wire::detail {
inline unsigned octet(char c) noexcept { return static_cast<unsigned char>(c); }

inline std::uint64_t read_be(const char *p, unsigned width) noexcept
{
    std::uint64_t result = 0;
    for (unsigned i = 0; i < width; ++i) result = result * 256 + octet(p[i]);
    return result;
}

inline void write_be(char *p, unsigned width, std::uint64_t value) noexcept
{
    auto *bytes = reinterpret_cast<unsigned char *>(p);
    while (width) {
        bytes[--width] = static_cast<unsigned char>(value);
        value >>= 8;
    }
}

inline bool valid_utf8(std::string_view text, bool allow_nul = true) noexcept
{
    while (!text.empty()) {
        const auto lead = octet(text.front());
        text.remove_prefix(1);
        if (lead < 0x80) {
            if (!lead && !allow_nul) return false;
            continue;
        }
        if (lead < 0xc2 || lead > 0xf4) return false;
        const unsigned tail = lead < 0xe0 ? 1 : lead < 0xf0 ? 2 : 3;
        if (text.size() < tail) return false;
        const auto next = octet(text.front());
        if ((lead == 0xe0 && next < 0xa0) || (lead == 0xed && next > 0x9f) ||
            (lead == 0xf0 && next < 0x90) || (lead == 0xf4 && next > 0x8f)) return false;
        for (unsigned i = 0; i < tail; ++i)
            if ((octet(text[i]) & 0xc0) != 0x80) return false;
        text.remove_prefix(tail);
    }
    return true;
}
} // namespace harness::wire::detail
