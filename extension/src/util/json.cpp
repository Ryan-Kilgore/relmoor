#include "util/json.hpp"

#include <algorithm>

namespace harness::json {
namespace {
bool has_nul(const yyjson_val *value)
{
    const auto text = string({value});
    return text && text->find('\0') != text->npos;
}

bool digit(char ch) { return ch >= '0' && ch <= '9'; }
bool whitespace(char ch) { return ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n'; }

void skip_space(std::string_view &source)
{
    while (!source.empty() && whitespace(source.front())) source.remove_prefix(1);
}

// Only used on source already checked by yyjson. This locates lexical spans;
// it does not decode keys or impose a second JSON grammar.
std::size_t value_length(std::string_view source)
{
    if (source.empty()) return 0;
    if (source.front() != '{' && source.front() != '[' && source.front() != '"') {
        const auto end = source.find_first_of(",]} \t\r\n");
        return end == source.npos ? source.size() : end;
    }
    unsigned depth = 0;
    bool quoted = false;
    for (std::size_t i = 0; i < source.size(); ++i) {
        const char ch = source[i];
        if (quoted) {
            if (ch == '\\') ++i;
            else if (ch == '"') {
                quoted = false;
                if (!depth) return i + 1;
            }
        } else if (ch == '"') quoted = true;
        else if (ch == '{' || ch == '[') ++depth;
        else if ((ch == '}' || ch == ']') && --depth == 0) return i + 1;
    }
    return 0;
}

std::string_view member_tail(std::string_view source, Value &object, std::string_view key)
{
    skip_space(source);
    if (!object.is_object() || !source.starts_with('{')) return {};
    source.remove_prefix(1);
    auto iter = yyjson_obj_iter_with(object.node);
    while (auto *member_key = yyjson_obj_iter_next(&iter)) {
        skip_space(source);
        const auto key_size = value_length(source);
        if (!key_size) return {};
        source.remove_prefix(key_size);
        skip_space(source);
        if (!source.starts_with(':')) return {};
        source.remove_prefix(1);
        skip_space(source);
        if (string({member_key}) == key) {
            object = {yyjson_obj_iter_get_val(member_key)};
            return source;
        }
        const auto size = value_length(source);
        if (!size) return {};
        source.remove_prefix(size);
        skip_space(source);
        if (!source.starts_with(',')) return {};
        source.remove_prefix(1);
    }
    return {};
}
} // namespace

Pool::~Pool()
{
    if (arena_) memory_.deallocate(arena_, arena_capacity_);
    if (keys_) std::pmr::polymorphic_allocator<const yyjson_val *>(&memory_).deallocate(keys_, key_capacity_);
}

Value Pool::read(std::string_view source, std::size_t limit)
{
    if (source.empty() || source.size() > limit || source.find('\0') != source.npos) return {};
    constexpr auto flags = YYJSON_READ_NUMBER_AS_RAW;
    const auto needed = yyjson_read_max_memory_usage(source.size(), flags);
    if (!needed) return {};
    if (needed > arena_capacity_) {
        const auto ceiling = yyjson_read_max_memory_usage(limit, flags);
        const auto grown = arena_capacity_ <= ceiling / 2 ? arena_capacity_ * 2 : ceiling;
        const auto capacity = std::max(needed, grown);
        auto *storage = static_cast<std::byte *>(memory_.allocate(capacity));
        if (arena_) memory_.deallocate(arena_, arena_capacity_);
        arena_ = storage;
        arena_capacity_ = capacity;
    }
    yyjson_alc allocator;
    if (!yyjson_alc_pool_init(&allocator, arena_, arena_capacity_)) return {};
    const auto *doc = yyjson_read_opts(const_cast<char *>(source.data()), source.size(), flags, &allocator, nullptr);
    // The document has no resources outside the arena. Reinitializing the
    // arena releases all parser storage at once; only the root is lent out.
    const Value root{yyjson_doc_get_root(doc)};
    return root && validate(root, 0) ? root : Value{};
}

bool Pool::validate(Value value, unsigned parent_depth)
{
    if (!value.is_array() && !value.is_object()) return !has_nul(value.node);
    if (parent_depth == max_depth) return false;
    if (value.is_array()) {
        for (const auto child : Array{value})
            if (!validate(child, parent_depth + 1)) return false;
        return true;
    }

    // Most projected objects are small. Bound the stack footprint; sort the
    // decoded keys of larger objects in reusable scratch to avoid quadratic
    // lookups or collision-sensitive hashing on provider-controlled input.
    std::array<const yyjson_val *, 8> local;
    const auto count = yyjson_obj_size(value.node);
    auto *keys = local.data();
    if (count > local.size()) {
        if (count > key_capacity_) {
            // Geometric growth also bounds cumulative scratch in a bump context.
            const auto capacity = std::max(count, key_capacity_ * 2);
            std::pmr::polymorphic_allocator<const yyjson_val *> allocator(&memory_);
            auto *storage = allocator.allocate(capacity);
            if (keys_) allocator.deallocate(keys_, key_capacity_);
            keys_ = storage;
            key_capacity_ = capacity;
        }
        keys = keys_;
    }
    auto iter = yyjson_obj_iter_with(value.node);
    for (std::size_t i = 0; i < count; ++i) {
        keys[i] = yyjson_obj_iter_next(&iter);
        if (has_nul(keys[i])) return false;
    }
    const auto key_text = [](const yyjson_val *key) { return *string({key}); };
    if (count > 1) {
        std::sort(keys, keys + count, [&](const auto *lhs, const auto *rhs) { return key_text(lhs) < key_text(rhs); });
        for (std::size_t i = 1; i < count; ++i)
            if (key_text(keys[i - 1]) == key_text(keys[i])) return false;
    }
    iter = yyjson_obj_iter_with(value.node);
    while (auto *key = yyjson_obj_iter_next(&iter))
        if (!validate({yyjson_obj_iter_get_val(key)}, parent_depth + 1)) return false;
    return true;
}

bool valid_utf8(std::string_view text)
{
    for (std::size_t i = 0; i < text.size();) {
        const auto lead = static_cast<unsigned char>(text[i++]);
        if (lead == 0) return false;
        if (lead < 0x80) continue;
        if (lead < 0xc2 || lead > 0xf4) return false;
        const unsigned tail = lead < 0xe0 ? 1 : lead < 0xf0 ? 2 : 3;
        if (tail > text.size() - i) return false;
        const auto first = static_cast<unsigned char>(text[i]);
        if ((lead == 0xe0 && first < 0xa0) || (lead == 0xed && first > 0x9f) ||
            (lead == 0xf0 && first < 0x90) || (lead == 0xf4 && first > 0x8f)) return false;
        for (unsigned n = 0; n < tail; ++n)
            if ((static_cast<unsigned char>(text[i++]) & 0xc0) != 0x80) return false;
    }
    return true;
}

std::string_view member_source(std::string_view source, Value object, std::initializer_list<std::string_view> path)
{
    if (path.size() == 0) return {};
    for (const auto key : path) {
        source = member_tail(source, object, key);
        if (source.empty()) return {};
    }
    return source.substr(0, value_length(source));
}

std::optional<std::uint64_t> detail::magnitude(std::string_view digits, IntegerForm form)
{
    if (digits.empty()) return {};
    std::uint64_t result = 0;
    if (form == IntegerForm::literal || digits.find_first_of(".eE") == digits.npos) {
        const auto [end, error] = std::from_chars(digits.data(), digits.data() + digits.size(), result);
        if (error != std::errc{} || end != digits.data() + digits.size()) return {};
        return result;
    }

    // Input has already passed JSON number syntax validation. Treat the
    // coefficient as digits plus a decimal scale; do not round through double.
    const auto exponent_at = digits.find_first_of("eE");
    const auto coefficient = digits.substr(0, exponent_at);
    const auto dot = coefficient.find('.');
    const auto fraction = dot == digits.npos ? 0 : coefficient.size() - dot - 1;
    const auto first = coefficient.find_first_of("123456789");
    if (first == digits.npos) return 0;
    const auto last = coefficient.find_last_of("123456789");
    const auto trailing = coefficient.size() - last - 1 - (dot != digits.npos && last < dot);
    const auto significant = last - first + 1 - (first < dot && dot < last);

    std::int64_t exponent = 0;
    if (exponent_at != digits.npos) {
        auto tail = digits.substr(exponent_at + 1);
        const bool negative = tail.starts_with('-');
        if (negative || tail.starts_with('+')) tail.remove_prefix(1);
        const auto bound = static_cast<std::int64_t>(coefficient.size()) + 20;
        for (char ch : tail) {
            exponent = exponent * 10 + (ch - '0');
            if (exponent > bound) return {};
        }
        if (negative) exponent = -exponent;
    }
    const auto zeros = exponent + static_cast<std::int64_t>(trailing) - static_cast<std::int64_t>(fraction);
    if (zeros < 0 || zeros > 20 || significant + static_cast<std::size_t>(zeros) > 20) return {};
    const auto append_digit = [&](unsigned ch) {
        if (result > (UINT64_MAX - ch) / 10) return false;
        result = result * 10 + ch;
        return true;
    };
    for (const char ch : coefficient.substr(first, last - first + 1))
        if (digit(ch) && !append_digit(ch - '0')) return {};
    for (std::int64_t i = 0; i < zeros; ++i)
        if (!append_digit(0)) return {};
    return result;
}

template<class String>
void BasicWriter<String>::append(std::string_view bytes)
{
    if (!ok_) return;
    if (bytes.size() > limit_ - output_.size()) ok_ = false;
    else output_.append(bytes);
}

template<class String>
void BasicWriter<String>::quote(std::string_view value, bool parsed)
{
    if (!ok_ || (parsed ? value.contains('\0') : !valid_utf8(value))) { ok_ = false; return; }
    append("\"");
    constexpr std::string_view hex = "0123456789abcdef";
    std::size_t start = 0;
    for (std::size_t i = 0; i < value.size() && ok_; ++i) {
        const auto ch = static_cast<unsigned char>(value[i]);
        if (ch >= 0x20 && ch != '"' && ch != '\\') continue;
        append(value.substr(start, i - start));
        switch (ch) {
        case '"': append("\\\""); break;
        case '\\': append("\\\\"); break;
        case '\b': append("\\b"); break;
        case '\f': append("\\f"); break;
        case '\n': append("\\n"); break;
        case '\r': append("\\r"); break;
        case '\t': append("\\t"); break;
        default: {
            const char escape[] = {'\\', 'u', '0', '0', hex[ch >> 4], hex[ch & 15]};
            append({escape, sizeof(escape)});
        }
        }
        start = i + 1;
    }
    append(value.substr(start));
    append("\"");
}

template<class String>
void BasicWriter<String>::prefix(std::string_view key)
{
    if (!depth_) {
        if (!key.empty() || !output_.empty()) ok_ = false;
        return;
    }
    auto &frame = stack_[depth_ - 1];
    if (!frame.first) append(",");
    frame.first = false;
    if (frame.open == '{') {
        quote(key);
        append(":");
    } else if (!key.empty()) ok_ = false;
}

template<class String>
void BasicWriter<String>::begin(std::string_view key, char ch)
{
    if (depth_ == max_depth) { ok_ = false; return; }
    prefix(key);
    append({&ch, 1});
    stack_[depth_++] = {ch, true};
}

template<class String>
void BasicWriter<String>::end()
{
    if (!depth_) { ok_ = false; return; }
    append(stack_[--depth_].open == '{' ? "}" : "]");
}

template<class String>
void BasicWriter<String>::text(std::string_view key, std::string_view value)
{
    prefix(key);
    quote(value);
}

template<class String>
void BasicWriter<String>::parsed_text(std::string_view key, Value value)
{
    const auto text = string(value);
    if (!text) { ok_ = false; return; }
    prefix(key);
    quote(*text, true);
}

template<class String>
void BasicWriter<String>::raw(std::string_view key, std::string_view value)
{
    if (value.empty()) { ok_ = false; return; }
    prefix(key);
    append(value);
}
template class BasicWriter<std::string>;
template class BasicWriter<std::pmr::string>;
} // namespace harness::json
