#pragma once

#include "util/json.hpp"

namespace harness {
struct ResponsesView {
    std::string_view model;
    std::string_view input;
    std::optional<std::string_view> tools;
    std::string_view instructions;
};

struct ResponsesRequest {
    std::string model;
    json::Raw input;
    std::optional<json::Raw> tools;
    std::string instructions;

    ResponsesView view() const
    {
        return {model, input.str, tools ? std::optional<std::string_view>{tools->str} : std::nullopt, instructions};
    }
};
} // namespace harness
