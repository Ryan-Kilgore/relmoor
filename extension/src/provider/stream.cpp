#include "provider/stream.hpp"
#include "provider/projection.hpp"
#include "wire/preface.hpp"
#include <algorithm>
#include <utility>
namespace harness::provider_internal {
std::string_view provider_error_code(json::Value value) {
    if (const auto code = json::string(value)) return *code;
    return json::text(value, "code");
}
Provider::Error failure(relmoor::wire::Failure::Kind kind, const char *detail, unsigned retry) {
    return {kind, detail, retry};
}

Provider::Error api_failure(long status, std::string_view code, unsigned retry) {
    using F = relmoor::wire::Failure;
    // Never echo a provider response, request ID or endpoint into a reply.
    switch (status) {
    case 401: return failure(F::UNAUTHENTICATED, "The provider rejected the credential.");
    case 402: return failure(F::BUDGET_EXCEEDED, "The provider denied the request for budget or payment.");
    case 429: return failure(F::RATE_LIMIT, "The provider rate limited the request.", retry);
    case 403: return failure(F::FORBIDDEN, "The provider denied authorization.");
    case 502:
    case 503:
    case 504: return failure(F::UNAVAILABLE, "The provider is temporarily unavailable.", retry);
    default: break;
    }
    if (code == "invalid_grant" || code == "invalid_api_key" || code == "subscription_sharing_invalid_user")
        return failure(F::UNAUTHENTICATED, "The provider rejected the credential.");
    if (code == "insufficient_quota")
        return failure(F::BUDGET_EXCEEDED, "The provider denied the request for budget or payment.");
    if (code == "rate_limit_exceeded" || code == "subscription_sharing_usage_limit_exceeded")
        return failure(F::RATE_LIMIT, "The provider rate limited the request.", retry);
    return failure(F::PROVIDER, "The provider rejected the request.");
}

Provider::Result compact_response(json::Pool &pool, json::Pool &arguments,
                                       std::string_view body, unsigned retry, std::pmr::memory_resource &memory) {
    const auto response = pool.read(body, http_limit);
    const auto error = json::member(response, "error");
    if (response.is_object() && (!error || error.is_null()))
        return projection::project_result(arguments, response, memory);
    Provider::Result result(memory);
    result.error = response.is_object()
        ? api_failure(0, provider_error_code(error), retry)
        : failure(relmoor::wire::Failure::PROVIDER, "Provider returned malformed response JSON.");
    return result;
}

void Sse::malformed(const char *reason) {
    terminal.emplace(memory).error = failure(relmoor::wire::Failure::PROVIDER, reason);
    preview.reset();
}

void Sse::queue_preview(std::string_view delta, const FunctionItem *function) {
    if (delta.empty()) return;
    // One bounded candidate per transfer between reactor turns. Leave room
    // for the call identity, framing and the worker's attachment metadata.
    constexpr auto limit = wire::max_preview - 512;
    if (preview && ((!function && !preview->id.empty()) ||
                    (function && preview->id != function->call_id))) return;
    if (!preview) {
        auto &made = preview.emplace(memory);
        if (function) {
            made.id = function->call_id;
            made.action = function->action;
        }
    }
    auto n = std::min(delta.size(), limit - preview->bytes.size());
    while (n && n != delta.size() && (static_cast<unsigned char>(delta[n]) & 0xc0) == 0x80) --n;
    preview->bytes.append(delta.substr(0, n));
}

void Sse::dispatch_event(json::Value event, std::string_view type, unsigned retry) {
    if (terminal) return; // The first completion is the only result.
    if (type == "response.output_text.delta" || type == "response.refusal.delta") {
        if (const auto delta = json::string(json::member(event, "delta"))) queue_preview(*delta);
        else malformed("Provider returned a malformed display delta.");
    } else if (type == "response.output_item.added") {
        const auto item = json::member(event, "item");
        const auto item_id = json::text(item, "id");
        const auto call_id = json::text(item, "call_id");
        const auto action = json::text(item, "name");
        if (json::text(item, "type") == "function_call" && functions.size() < projection::max_calls &&
            projection::valid_text(item_id, projection::max_identity_bytes) &&
            projection::valid_text(call_id, projection::max_identity_bytes) &&
            projection::valid_text(action, wire::max_action) &&
            std::ranges::none_of(functions, [&](const auto &f) { return f.item_id == item_id; }))
            functions.push_back({std::pmr::string(item_id, &memory), std::pmr::string(call_id, &memory), std::pmr::string(action, &memory)});
    } else if (type == "response.function_call_arguments.delta") {
        const auto delta = json::string(json::member(event, "delta"));
        if (!delta) {
            malformed("Provider returned a malformed function delta.");
            return;
        }
        const auto id = json::text(event, "item_id");
        const auto item = std::ranges::find_if(functions, [&](const auto &fn) { return fn.item_id == id; });
        if (item != functions.end()) queue_preview(*delta, &*item);
    } else if (type == "response.completed") {
        terminal.emplace(projection::project_result(arguments, json::member(event, "response"), memory));
        if (terminal->error.kind != relmoor::wire::Failure::KIND_UNSPECIFIED) preview.reset();
    } else if (type == "response.failed" || type == "error" || type == "response.incomplete") {
        auto code = provider_error_code(json::member(json::member(event, "response"), "error"));
        if (code.empty()) code = provider_error_code(json::member(event, "error"));
        if (code.empty()) code = json::text(event, "code");
        terminal.emplace(memory).error = type == "response.incomplete"
            ? failure(relmoor::wire::Failure::PROVIDER, "The provider returned an incomplete response.")
            : api_failure(0, code, retry);
        preview.reset();
    }
}

void Sse::dispatch(json::Pool &pool, unsigned retry) {
    if (frame.empty()) return;
    const auto data = std::string_view(frame).substr(frame_offset, frame.size() - frame_offset - 1);
    if (data == "[DONE]") return;
    const auto event = pool.read(data, event_limit);
    if (!event.is_object()) {
        malformed("Provider returned a malformed streaming event.");
        return;
    }
    const auto declared = json::text(event, "type");
    const auto type = declared.empty() ? std::string_view(event_type) : declared;
    dispatch_event(event, type, retry);
}

void Sse::end_line(json::Pool &pool, unsigned retry) {
        if (line.empty()) {
            dispatch(pool, retry);
            frame.clear();
            frame_offset = 0;
            event_type.clear();
            return;
        }
        if (line.front() != ':') {
            const std::string_view value = line;
            const auto colon = value.find(':');
            const auto key = value.substr(0, colon);
            auto part = colon == value.npos ? std::string_view{} : value.substr(colon + 1);
            if (part.starts_with(' ')) part.remove_prefix(1);
            if (key == "data") {
                const auto limit = event_limit + 1;
                if (frame.size() - frame_offset + part.size() + 1 > limit)
                    malformed("Provider exceeded the streaming event size limit.");
                else if (frame.empty() && !part.empty()) {
                    // A typical completion occupies one large data line.
                    // Take its buffer instead of copying the payload again.
                    frame_offset = static_cast<std::size_t>(part.data() - line.data());
                    frame.swap(line);
                    frame.push_back('\n');
                }
                else {
                    frame.append(part);
                    frame.push_back('\n');
                }
            } else if (key == "event") event_type = part.size() <= 128 ? part : std::string_view{};
        }
        line.clear();
    }

void Sse::consume(json::Pool &pool, std::string_view data, unsigned retry) {
        bytes += data.size();
        if (bytes > http_limit) {
            malformed("Provider exceeded the streaming HTTP body limit.");
            return;
        }
        // v2 still validates framing (and the byte caps) after a success,
        // until end of the HTTP body. It does not adopt a second result.
        while (!data.empty() &&
               (!terminal || terminal->error.kind == relmoor::wire::Failure::KIND_UNSPECIFIED)) {
            if (skip_lf && data.starts_with('\n')) data.remove_prefix(1);
            skip_lf = false;
            if (data.empty()) break;
            const auto separator = std::find_if(data.begin(), data.end(), [](char ch) {
                return ch == '\r' || ch == '\n';
            });
            const std::string_view part(data.begin(), separator);
            // v2 counts the event's data payload, excluding the SSE syntax.
            if (line.size() + part.size() > event_limit + 6) {
                malformed("Provider exceeded the streaming line size limit.");
                return;
            }
            line.append(part);
            if (separator == data.end()) return;
            skip_lf = *separator == '\r';
            data.remove_prefix(part.size() + 1);
            end_line(pool, retry);
        }
    }

} // namespace harness::provider_internal
