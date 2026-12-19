#pragma once
#include "provider/provider.hpp"
#include "util/json.hpp"
#include <optional>
#include <string>
#include <string_view>
#include <vector>
namespace harness::provider_internal {
inline constexpr std::size_t event_limit = 8 * 1024 * 1024;
inline constexpr std::size_t http_limit = 16 * 1024 * 1024;
Provider::Error failure(relmoor::wire::Failure::Kind kind, const char *detail, unsigned retry = 0);
Provider::Error api_failure(long status, std::string_view code, unsigned retry);
Provider::Result compact_response(json::Pool &, json::Pool &arguments,
                                       std::string_view body, unsigned retry, std::pmr::memory_resource &);
std::string_view provider_error_code(json::Value);
struct Sse {
    explicit Sse(json::Pool &arguments, std::pmr::memory_resource &memory = *std::pmr::new_delete_resource())
        : line(&memory), frame(&memory), event_type(&memory), functions(&memory), arguments(arguments), memory(memory) {}
    struct Delta {
        explicit Delta(std::pmr::memory_resource &memory) : id(&memory), action(&memory), bytes(&memory) {}
        std::pmr::string id, action, bytes;
    };
    struct FunctionItem { std::pmr::string item_id, call_id, action; };
    std::size_t bytes = 0;
    std::size_t frame_offset = 0;
    bool skip_lf = false;
    std::pmr::string line, frame, event_type;
    std::optional<Provider::Result> terminal;
    std::optional<Delta> preview;
    std::pmr::vector<FunctionItem> functions;
    json::Pool &arguments;
    std::pmr::memory_resource &memory;
    bool has_delta() const { return preview.has_value(); }
    void malformed(const char *reason);
    void dispatch_event(json::Value, std::string_view type, unsigned retry);
    void queue_preview(std::string_view delta, const FunctionItem *function = nullptr);
    void dispatch(json::Pool &, unsigned retry);
    void end_line(json::Pool &, unsigned retry);
    void consume(json::Pool &, std::string_view data, unsigned retry);
};
}
