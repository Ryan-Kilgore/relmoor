// These calls exercise return paths with no committed mark. The signed-tool
// workload independently checks eligible outcomes against the real ledger.
#include "pg/pg.h"
#include "pg/session.h"
#include "pg/tool.h"
#include "stages.hpp"

#include <cstdlib>
#include <initializer_list>

namespace {
unsigned commands, ingests, marks;
int session_status;
HarnessToolResult ingest_status;
}

namespace harness::fixture_stage {
std::uint64_t now() noexcept { return 1; }
void record(Kind, const Sample &) noexcept { ++marks; }
}

extern "C" {
decltype(harness_session_command) __wrap_harness_session_command;
decltype(harness_tool_ingest) __wrap_harness_tool_ingest;

int __real_harness_session_command(const HarnessBinding *, const HarnessSessionCommand *,
                                   HarnessSessionReply *, HarnessBeginBuffer *)
{
    ++commands;
    return session_status;
}

HarnessToolResult __real_harness_tool_ingest(const HarnessBinding *, const HarnessToolRef *, bool,
        const HarnessToolChunk *, size_t, const HarnessToolCompletion *, HarnessBeginBuffer *)
{
    ++ingests;
    return ingest_status;
}
}

int main()
{
    session_status = HARNESS_PG_ABORTED;
    if (__wrap_harness_session_command(nullptr, nullptr, nullptr, nullptr) != session_status) return 1;
    HarnessSessionCommand prompt{};
    prompt.kind = HARNESS_SESSION_PROMPT;
    HarnessSessionReply replay{};
    replay.outcome = HARNESS_SESSION_OK;
    replay.replayed = true;
    session_status = HARNESS_PG_COMMITTED;
    if (__wrap_harness_session_command(nullptr, &prompt, &replay, nullptr) != session_status) return 1;

    HarnessToolCompletion completion{};
    for (auto status : {HARNESS_TOOL_INVALID, HARNESS_TOOL_ABORTED, HARNESS_TOOL_SETTLED_REPLAY}) {
        ingest_status = status;
        if (__wrap_harness_tool_ingest(nullptr, nullptr, false, nullptr, 0, &completion, nullptr) != status) return 1;
    }
    return commands == 2 && ingests == 3 && marks == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
