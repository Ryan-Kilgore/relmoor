#include "provider/projection.hpp"
#include "wire/preface.hpp"


#include <algorithm>
#include <utility>

namespace harness::projection {
constexpr std::string_view tool_namespace = "workspace";

bool valid_text(std::string_view text, std::size_t max_size, bool allow_empty)
{
    return (allow_empty || !text.empty()) && text.size() <= max_size && json::valid_utf8(text);
}

bool valid_session(std::string_view id)
{
    if (id.size() != 36)
        return false;
    for (std::size_t i = 0; i < id.size(); ++i) {
        const char c = id[i];
        if (i == 8 || i == 13 || i == 18 || i == 23) {
            if (c != '-')
                return false;
        } else if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) {
            return false;
        }
    }
    return true;
}

bool valid_id(std::uint64_t id)
{
    return id > 0 && id <= max_database_id;
}

bool valid_model(std::string_view model)
{
    return !model.empty() && model.size() <= 128 && std::all_of(model.begin(), model.end(), [](char ch) {
        return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9')
            || ch == '-' || ch == '_' || ch == '.' || ch == ':' || ch == '/';
    });
}


namespace {
// Compact the already-validated tree directly into the bounded result. Raw
// numeric lexemes avoid floating-point rounding; decoded strings are escaped
// again by Writer, including the original argument object's exact octets.
void write_value(json::BasicWriter<std::pmr::string> &out, std::string_view key, Json value)
{
    if (value.is_array()) {
        out.array(key);
        for (const auto item : json::Array{value}) write_value(out, {}, item);
        out.end();
    } else if (value.is_object()) {
        out.object(key);
        auto iter = yyjson_obj_iter_with(value.node);
        while (auto *field = yyjson_obj_iter_next(&iter))
            write_value(out, *json::string({field}), {yyjson_obj_iter_get_val(field)});
        out.end();
    } else if (yyjson_is_str(value.node)) out.parsed_text(key, value);
    else if (const auto flag = json::boolean(value)) out.boolean(key, *flag);
    else if (value.is_null()) out.raw(key, "null");
    else out.raw(key, json::number(value));
}

bool provider_count(Json usage, std::string_view key, std::uint64_t &out)
{
    const auto field = json::member(usage, key);
    if (!field || field.is_null()) return true;
    const auto n = json::integer<std::int64_t>(field);
    if (!n || *n < 0) return false;
    out = static_cast<std::uint64_t>(*n);
    return true;
}

bool append_call(json::Pool &arguments, Json item, std::pmr::vector<Provider::Call> &calls)
{
    const auto action = json::text(item, "name");
    const auto id = json::text(item, "call_id");
    const auto space = json::member(item, "namespace");
    if (action.empty() || action.size() > wire::max_action ||
        !std::ranges::all_of(action, [](unsigned char ch) { return ch >= '!' && ch <= '~'; }) ||
        (id.empty() || id.size() > max_identity_bytes || id.contains('\0')) || (space && !space.is_null() && json::string(space) != tool_namespace) ||
        calls.size() == max_calls || std::ranges::any_of(calls, [&](const auto &call) { return call.id == id; }))
        return false;
    const auto exact = json::string(json::member(item, "arguments"));
    if (!exact || !arguments.read(*exact, max_arguments).is_object()) return false;
    auto *memory = calls.get_allocator().resource();
    calls.push_back({std::pmr::string(id, memory), std::pmr::string(action, memory), std::pmr::string(*exact, memory)});
    return true;
}
} // namespace

Provider::Result project_result(json::Pool &arguments_pool, Json response, std::pmr::memory_resource &memory)
{
    const auto error = [&memory](const char *detail) {
        Provider::Result rejected(memory);
        rejected.error = {relmoor::wire::Failure::PROVIDER, detail};
        return rejected;
    };
    const auto malformed = [&] {
        return error("Provider returned malformed output items or tool arguments.");
    };
    const auto status = json::member(response, "status");
    const auto output = json::member(response, "output");
    if ((status && json::string(status) != "completed") || !output.is_array())
        return error("Provider did not return completed response items.");

    Provider::Result result(memory);
    for (const auto item : json::Array{output}) {
        const auto type = json::text(item, "type");
        if (type == "function_call") {
            if (!append_call(arguments_pool, item, result.calls)) return malformed();
        } else if (type == "message") {
            const auto parts = json::member(item, "content");
            if (!parts.is_array()) return malformed();
            for (const auto part : json::Array{parts}) {
                const auto kind = json::text(part, "type");
                if (kind.empty() || kind.size() > 128) return malformed();
                if (kind != "output_text" && kind != "refusal") continue;
                const auto text = json::string(json::member(part, kind == "output_text" ? "text" : "refusal"));
                if (!text) return malformed();
                if (text->size() > wire::max_display - result.display_text.size())
                    return error("Provider result exceeds the decoded assistant display limit.");
                result.display_text.append(*text);
            }
        } else if (type != "reasoning") {
            return error("Provider returned an unsupported output item.");
        }
    }
    if (result.calls.empty() && result.display_text.empty())
        return error("Provider completed without a final assistant message or tool call.");

    const auto usage = json::member(response, "usage");
    const auto input_details = json::member(usage, "input_tokens_details");
    const auto output_details = json::member(usage, "output_tokens_details");
    std::uint64_t input = 0, generated = 0, cached = 0, reasoning = 0;
    if ((usage && !usage.is_null() && !usage.is_object()) ||
        (input_details && !input_details.is_null() && !input_details.is_object()) ||
        (output_details && !output_details.is_null() && !output_details.is_object()) ||
        !provider_count(usage, "input_tokens", input) || !provider_count(usage, "output_tokens", generated) ||
        !provider_count(input_details, "cached_tokens", cached) ||
        !provider_count(output_details, "reasoning_tokens", reasoning))
        return error("Provider returned invalid usage counters.");
    result.usage = {input, generated, cached, reasoning};

    result.output.reserve(std::min(max_output, result.display_text.size() + result.calls.size() * 128 + 128));
    json::BasicWriter writer(result.output, max_output);
    write_value(writer, {}, output);
    if (!writer.finish()) return error("Provider result exceeds the canonical output limit.");
    return result;
}

bool extract_v2_calls(json::Pool &output, json::Pool &arguments, std::string_view canonical,
                      std::pmr::vector<Provider::Call> &calls)
{
    calls.clear();
    const auto items = output.read(canonical, max_output);
    if (!items.is_array()) return false;
    for (const auto item : json::Array{items}) {
        const auto kind = json::text(item, "type");
        if (kind == "function_call" && append_call(arguments, item, calls)) continue;
        if (kind != "message" && kind != "reasoning") {
            calls.clear();
            return false;
        }
    }
    return true;
}

} // namespace harness::projection
