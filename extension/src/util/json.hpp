#pragma once

#include <yyjson.h>

#include <array>
#include <charconv>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <memory>
#include <memory_resource>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

namespace harness::json {
inline constexpr unsigned max_depth = 32;

struct Raw { std::string str; };

struct Value {
    const yyjson_val *node = nullptr;
    explicit operator bool() const { return node != nullptr; }
    bool is_null() const { return yyjson_is_null(node); }
    bool is_object() const { return yyjson_is_obj(node); }
    bool is_array() const { return yyjson_is_arr(node); }
};

inline Value member(Value value, std::string_view key)
{
    return {yyjson_obj_getn(value.node, key.data(), key.size())};
}

inline std::optional<std::string_view> string(Value value)
{
    if (const auto *data = yyjson_get_str(value.node)) return std::string_view(data, yyjson_get_len(value.node));
    return {};
}

inline std::string_view text(Value value, std::string_view key)
{
    return string(member(value, key)).value_or(std::string_view{});
}

inline std::optional<bool> boolean(Value value)
{
    if (yyjson_is_bool(value.node)) return yyjson_get_bool(value.node);
    return {};
}

inline std::optional<bool> boolean(Value value, std::string_view key)
{
    return boolean(member(value, key));
}

inline std::string_view number(Value value)
{
    if (const auto *raw = yyjson_get_raw(value.node)) return {raw, yyjson_get_len(value.node)};
    return {};
}

enum class IntegerForm { literal, exact_decimal };
namespace detail {
std::optional<std::uint64_t> magnitude(std::string_view digits, IntegerForm form);
}

template <std::integral T>
    requires (!std::same_as<T, bool>)
std::optional<T> integer(Value value, IntegerForm form = IntegerForm::literal)
{
    auto raw = number(value);
    const bool negative = raw.starts_with('-');
    if (negative) raw.remove_prefix(1);
    const auto magnitude = detail::magnitude(raw, form);
    if (!magnitude) return {};
    if (negative) {
        if constexpr (std::signed_integral<T>) {
            constexpr auto min_magnitude = static_cast<std::uint64_t>(std::numeric_limits<T>::max()) + 1;
            if (*magnitude == min_magnitude) return std::numeric_limits<T>::min();
            if (*magnitude < min_magnitude) return -static_cast<T>(*magnitude);
            return {};
        } else if (*magnitude != 0) {
            return {};
        }
    }
    if (!std::in_range<T>(*magnitude)) return {};
    return static_cast<T>(*magnitude);
}

template <std::integral T>
    requires (!std::same_as<T, bool>)
std::optional<T> integer(Value value, std::string_view key, IntegerForm form = IntegerForm::literal)
{
    return integer<T>(member(value, key), form);
}

struct Array {
    struct Iterator {
        yyjson_arr_iter cursor;
        Value item;
        Value operator*() const { return item; }
        bool operator!=(const Iterator &other) const { return item.node != other.item.node; }
        void operator++() { item = {yyjson_arr_iter_next(&cursor)}; }
    };
    Value value;
    Iterator begin() const
    {
        Iterator cursor{yyjson_arr_iter_with(value.node), {}};
        ++cursor;
        return cursor;
    }
    Iterator end() const { return {}; }
    std::size_t size() const { return yyjson_arr_size(value.node); }
};

// One reusable, caller-owned parse arena. Values and decoded strings expire on
// the next read (including a failed read). No allocator fallback inside yyjson.
class Pool {
public:
    explicit Pool(std::pmr::memory_resource &memory = *std::pmr::new_delete_resource()) noexcept : memory_(memory) {}
    ~Pool();
    Pool(const Pool &) = delete;
    Pool &operator=(const Pool &) = delete;

    Value read(std::string_view source, std::size_t limit);

private:
    bool validate(Value value, unsigned parent_depth);
    std::pmr::memory_resource &memory_;
    std::byte *arena_ = nullptr;
    const yyjson_val **keys_ = nullptr;
    std::size_t arena_capacity_ = 0, key_capacity_ = 0;
};

bool valid_utf8(std::string_view text);

// Recover an exact value slice, including internal whitespace and escape
// spellings. Source must be the original, already validated bytes of object.
std::string_view member_source(std::string_view source, Value object, std::initializer_list<std::string_view> path);

// A bounded sink for fixed-shape requests. Raw fields are reserved for
// fragments already validated by the reader or produced by PostgreSQL.
template<class String>
class BasicWriter {
public:
    BasicWriter(String &output, std::size_t limit) : output_(output), limit_(limit) { output_.clear(); }
    void object(std::string_view key = {}) { begin(key, '{'); }
    void array(std::string_view key) { begin(key, '['); }
    void end();
    void parsed_text(std::string_view key, Value value);
    void text(std::string_view key, std::string_view value);
    void boolean(std::string_view key, bool value) { raw(key, value ? "true" : "false"); }
    void raw(std::string_view key, std::string_view value);
    template <std::integral T>
        requires (!std::same_as<T, bool>)
    void integer(std::string_view key, T value)
    {
        char buf[std::numeric_limits<T>::digits10 + 3];
        const auto [end, error] = std::to_chars(buf, buf + sizeof(buf), value);
        if (error == std::errc{}) raw(key, {buf, static_cast<std::size_t>(end - buf)});
        else ok_ = false;
    }
    bool finish() const { return ok_ && depth_ == 0 && !output_.empty(); }

private:
    void append(std::string_view bytes);
    void quote(std::string_view value, bool parsed = false);
    void prefix(std::string_view key);
    void begin(std::string_view key, char ch);
    struct Frame { char open; bool first; };
    String &output_;
    std::size_t limit_;
    std::array<Frame, max_depth> stack_;
    unsigned depth_ = 0;
    bool ok_ = true;
};
using Writer = BasicWriter<std::string>;
} // namespace harness::json
