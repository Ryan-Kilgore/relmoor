#include "util/json.hpp"

#include <cstdio>
#include <limits>
#include <string>
#include <string_view>

namespace j = harness::json;
using namespace std::string_view_literals;

int main()
{
    unsigned failures = 0;
    auto check = [&](bool ok, const char *message) {
        if (!ok) {
            std::fprintf(stderr, "JSON boundary: %s\n", message);
            ++failures;
        }
    };
    const char raw[] = {'"','o','k','"'};
    j::Pool pool;
    constexpr std::size_t limit = 4096;
    check(j::string(pool.read({raw, sizeof(raw)}, sizeof(raw))) == "ok", "read unpadded view");
    check(!pool.read({raw, sizeof(raw)}, sizeof(raw) - 1), "byte limit");
    constexpr std::string_view fixture =
        R"( {"type":"known","optional":null,"continu\u0061tion": [ {"n":18446744073709551615,"x":9007199254740993,"opaque":"a\"\/b[}]"} ],"extra":{"extensions":[false,0,""]}} )";
    constexpr std::string_view continuation =
        R"([ {"n":18446744073709551615,"x":9007199254740993,"opaque":"a\"\/b[}]"} ])";
    const auto projected = pool.read(fixture, limit);
    check(j::text(projected, "type") == "known" && j::member(projected, "optional").is_null() &&
        j::member_source(fixture, projected, {"continuation"}) == continuation &&
        j::member_source(fixture, projected, {"extra", "extensions"}) == R"([false,0,""])",
        "typed selection preserves explicit null, decoded keys and exact continuation bytes");
    const j::Array decoded{j::member(projected, "continuation")};
    check(decoded.size() == 1, "array shape");
    for (const auto entry : decoded) {
        check(j::integer<std::uint64_t>(entry, "n") == std::numeric_limits<std::uint64_t>::max() &&
            j::integer<std::uint64_t>(entry, "x") == 9007199254740993ULL, "exact uint64 values");
        check(j::text(entry, "opaque") == "a\"/b[}]", "escape decode");
    }
    const auto rejects = [&](std::string_view input) { return !pool.read(input, limit); };
    check(rejects(R"({"type":"known"}x)"), "trailing data");
    check(rejects(R"({"type":"known","unknown":{"a":[1,]}})"), "malformed skipped subtree");
    check(rejects(R"({"type":"known","unknown":"\uD800"})"), "unpaired high surrogate");
    check(rejects(R"({"type":"known","optional":"\uDFFF"})"), "unpaired low surrogate");
    check(j::text(pool.read(R"({"type":"\uD83D\uDE00"})", limit), "type") == "\xf0\x9f\x98\x80", "valid surrogate pair");
    check(rejects("{\"type\":\"known\",\"unknown\":\"\xc0\xaf\"}"), "invalid skipped UTF-8");
    check(rejects("{\"a\":0}\0extra"sv), "literal NUL");
    check(rejects(R"({"unknown":"\u0000"})"), "decoded NUL in skipped value");
    check(rejects(R"({"\u0000":true})"), "decoded NUL in key");
    check(rejects(R"({"type":"known","unknown":{"a":1,"\u0061":2}})"), "decoded duplicate key in skipped object");
    check(rejects(R"({"0":0,"1":0,"2":0,"3":0,"4":0,"5":0,"6":0,"7":0,"8":0,"\u0038":1})"), "large object duplicate key");
    check(j::text(pool.read(R"({"a":"ok","A":"other"})", limit), "a") == "ok", "distinct case-sensitive keys");
    const auto nested = [](unsigned n) { return std::string(n, '[') + "0" + std::string(n, ']'); };
    check(pool.read(nested(32), limit).is_array() && rejects(nested(33)), "exact maximum depth");
    const auto shapes = pool.read(R"({"f":false,"z":0,"n":null})", limit);
    check(j::boolean(shapes, "f") == false && j::integer<unsigned>(shapes, "z") == 0 &&
        j::member(shapes, "n").is_null() && !j::member(shapes, "absent"), "false, zero, null and absent are distinct");

    const auto literal = [&](std::string_view n) { return j::integer<std::uint64_t>(pool.read(n, limit)); };
    const auto exact = [&](std::string_view n) {
        return j::integer<std::uint64_t>(pool.read(n, limit), j::IntegerForm::exact_decimal);
    };
    check(!literal("1.0") && exact("1.0") == 1, "literal versus exact decimal policy");
    check(exact("184467440737095516150e-1") == UINT64_MAX &&
        exact("18446744073709551615.00") == UINT64_MAX && !exact("18446744073709551616.0"), "decimal uint64 boundary");
    check(exact("1.2300e+4") == 12300 && exact("0.0001e4") == 1 &&
        exact("-0e99999999999999999999") == 0, "exact exponent and negative zero");
    check(!exact("4294967295.000000000000000001") && !exact("1e1000000") && !exact("1e-1000000"),
        "never round fractions or overflow exponents");
    check(j::number(pool.read("1e1000000", limit)) == "1e1000000", "preserve raw out-of-range JSON number for SQL");
    check(!literal("-1") && j::integer<int>(pool.read("-1", limit)) == -1 &&
        j::integer<std::int64_t>(pool.read("-9223372036854775808", limit)) == INT64_MIN, "signed parsing and limits");

    std::string output;
    j::Writer writer(output, limit);
    writer.object();
    writer.array("items");
    writer.text({}, "a\tb\n\"\\\x01");
    writer.raw({}, continuation);
    writer.end();
    writer.integer("number", UINT64_MAX);
    writer.end();
    const auto roundtrip = pool.read(output, limit);
    check(writer.finish() && j::integer<std::uint64_t>(roundtrip, "number") == UINT64_MAX &&
        j::member_source(output, roundtrip, {"items"}) == std::string("[\"a\\tb\\n\\\"\\\\\\u0001\",") + std::string(continuation) + "]",
        "bounded writer escapes text, keeps exact integers and splices raw bytes");
    j::Writer too_small(output, 4);
    too_small.text({}, "123");
    check(!too_small.finish() && output.size() <= 4, "writer cap");
    if (!failures) std::puts("PASS: bounded yyjson, exact numeric shapes, strict skipped data, opaque continuation");
    return failures != 0;
}
