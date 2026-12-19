#pragma once

#include "wire/auth.hpp"
#include "pg/session.h"
#include "pg/tool.h"

namespace harness::json { class Pool; }
namespace harness::wire {

std::optional<Id> parse_id(std::string_view, bool zero_allowed = false) noexcept;
Id copy_id(const std::uint8_t (&)[16]) noexcept;
std::optional<Digest> semantic_digest(const relmoor::wire::ControlRequest &, std::span<char>);

// Backing strings for borrowed C SPI inputs live through the call.
bool session_command(const relmoor::wire::ControlRequest &, HarnessSessionCommand &, std::pmr::string &labels, std::span<char> scratch);
struct SessionCommandReply {
    enum class Error : std::uint8_t { none, invalid, interrupted, lost_attachment, retired_attachment };
    Id request{}, attachment{};
    HarnessSessionCommandKind command{};
    HarnessSessionReply row{};
    Error error = Error::none;

    bool has_session() const noexcept
    {
        return error == Error::none && row.outcome == HARNESS_SESSION_OK &&
            (command == HARNESS_SESSION_OPEN || command == HARNESS_SESSION_ATTACH);
    }
};
struct CursorAckReply {
    Id request;
    relmoor::wire::Failure::Kind failure;
};
struct ToolReply {
    Id request{};
    HarnessToolResult result{};
    Attempt attempt{};
};

class CommandReplyMessages {
public:
    relmoor::wire::ControlReply &make(const SessionCommandReply &);
    relmoor::wire::ControlReply &make(const CursorAckReply &);
    relmoor::wire::ControlReply &make(const ToolReply &);

private:
    relmoor::wire::ControlReply session_, admitted_, acknowledged_, failed_, settled_;
    relmoor::wire::ControlReply &fail(const Id &, relmoor::wire::Failure::Kind, std::string_view,
                                           const HarnessSessionReply *expired = nullptr);
    relmoor::wire::ControlReply &acknowledge(const Id &);
};
relmoor::wire::ControlReply failure(const Id &request, relmoor::wire::Failure::Kind, std::string_view detail);

bool session_filter(const relmoor::wire::ListSessions &, HarnessSessionFilter &, std::pmr::string &labels);
bool session_filter(const relmoor::wire::WatchSessions &, HarnessSessionFilter &, std::pmr::string &labels);
std::string page_token(const Id &);
std::optional<relmoor::wire::SessionSummary> session_summary(const HarnessSessionSummary &, std::span<const char>, json::Pool &);
bool session_event(relmoor::wire::DurableEvent &, const HarnessEventRow &, std::span<const char>);

Attempt tool_address(const HarnessToolRef &) noexcept;
HarnessToolRef tool_address(const Attempt &) noexcept;
relmoor::wire::AttemptRef tool_ref(const HarnessToolRef &);
void tool_dispatch(relmoor::wire::ToolDispatch &, const HarnessToolGrant &);
std::optional<HarnessToolCompletion> tool_completion(const relmoor::wire::ToolCompletion &) noexcept;
} // namespace harness::wire
