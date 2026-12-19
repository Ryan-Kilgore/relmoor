#pragma once

#include "pg/memory/protobuf.hpp"
#include "wire/lanes.hpp"

#include <optional>

namespace harness::wire {

class ControlIngress {
    using Request = relmoor::wire::ControlRequest;
    using Messages = PgProtoScratch<Request, Request::kServerStatus + 1, 64 * 1024>;
public:
    explicit ControlIngress(PgBumpResource &owner) : owner_(owner) {}

    Request *parse(std::string_view body)
    {
        const auto typed = read_typed(body);
        if (!typed || typed->opcode > Request::kServerStatus) return nullptr;
        // Each opcode keeps its selected child warm. An ingress slot is
        // reused only after its last consumer releases the previous message.
        if (!messages_) messages_.emplace(owner_, "harness protobuf command children");
        messages_->begin();
        return messages_->use(typed->opcode, [&](Request &request) -> Request * {
            return parse_request(request, *typed) ? &request : nullptr;
        });
    }

private:
    PgBumpResource &owner_;
    std::optional<Messages> messages_;
};

class RunnerIngress {
    using Completion = relmoor::wire::ToolCompletion;
public:
    explicit RunnerIngress(PgBumpResource &owner) : completion_(owner, "harness protobuf runner settlement") {}

    const Completion *parse(std::string_view child)
    {
        completion_.begin();
        return completion_.use(0, [&](Completion &message) -> const Completion * {
            return parse_child(message, child) ? &message : nullptr;
        });
    }

private:
    PgProtoScratch<Completion> completion_;
};

} // namespace harness::wire
