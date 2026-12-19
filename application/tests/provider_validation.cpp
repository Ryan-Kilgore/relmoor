#include "provider/validation.hpp"
#include <stdexcept>
#include <limits>
#include <string>
#include <string_view>

void check_provider_validation() {
    const auto check = [](bool valid) {
        if (!valid) throw std::runtime_error("provider validation regression");
    };
    using harness::provider_validation::not_before;
    using harness::provider_validation::delta_cut;
    check(not_before({}, 100));
    check(not_before("0", 100));
    check(not_before("105", 100));
    check(!not_before("106", 100));
    check(not_before("18446744073709551615", std::numeric_limits<std::uint64_t>::max() - 5));
    check(!not_before("18446744073709551615", std::numeric_limits<std::uint64_t>::max() - 6));
    for (auto invalid : {"null", "true", "false", "[]", "{}", "\"\"", "\"0\"", "-1", "+1",
                         "1.0", "1e2", " 1", "1 ", "1x", "18446744073709551616"})
        check(!not_before(invalid, 100));
    std::string text(16383, 'a');
    text += "\xe2\x82\xac";
    text += 'b';
    check(delta_cut(text) == 16383);
    check(delta_cut(std::string_view(text).substr(16383)) == 4);
    check(delta_cut(std::string_view(text).substr(16384)) == 0);
    check(delta_cut({}) == 0);
    check(delta_cut(std::string(16384, 'a')) == 16384);
    for (const std::string_view codepoint : {"\xc2\xa2", "\xe2\x82\xac", "\xf0\x9f\x98\x80"}) {
        for (std::size_t prefix = 16381; prefix <= 16384; ++prefix) {
            std::string value(prefix, 'a');
            value += codepoint;
            value += 'z';
            const auto cut = delta_cut(value);
            check(cut == (prefix < 16384 && prefix + codepoint.size() > 16384 ? prefix : 16384));
            check(cut > 0 && cut <= 16384);
            check(delta_cut(std::string_view(value).substr(cut)) == value.size() - cut);
        }
    }
    check(delta_cut(std::string(16385, '\x80')) == 0);
}
