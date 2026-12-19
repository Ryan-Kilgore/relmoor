#include "pg/pg.h"
#include "pg/session.h"
#include "pg/tool.h"
#include "stages.hpp"

using namespace harness::fixture_stage;

extern "C" {
decltype(harness_session_command) __real_harness_session_command;
decltype(harness_tool_ingest) __real_harness_tool_ingest;

#ifdef RELMOOR_BENCH_STAGE_PROFILE
// Each leased PostgreSQL worker executes one ingest at a time. Its PG_TRY
// boundary handles an aborted transaction before returning to this wrapper.
static const HarnessToolRef *ingesting;
void __real_CommitTransactionCommand();
void __wrap_CommitTransactionCommand()
{
    const auto start = ingesting ? now() : 0;
    __real_CommitTransactionCommand();
    if (start) record(tool_commit, {start, now(), ingesting->execution, 1, 0, 0, ingesting->operation});
}
#endif

int __wrap_harness_session_command(const HarnessBinding *binding, const HarnessSessionCommand *command,
                                   HarnessSessionReply *reply, HarnessBeginBuffer *begin)
{
    const auto start = command && command->kind == HARNESS_SESSION_PROMPT ? now() : 0;
    const int status = __real_harness_session_command(binding, command, reply, begin);
    if (start && status == HARNESS_PG_COMMITTED && reply->outcome == HARNESS_SESSION_OK && !reply->replayed)
        record(tool_admission, {start, now(), reply->execution, 1});
    return status;
}

HarnessToolResult __wrap_harness_tool_ingest(const HarnessBinding *binding, const HarnessToolRef *ref, bool receipt,
        const HarnessToolChunk *chunks, size_t count, const HarnessToolCompletion *completion, HarnessBeginBuffer *begin)
{
    const auto start = receipt || count || completion ? now() : 0;
#ifdef RELMOOR_BENCH_STAGE_PROFILE
    ingesting = start ? ref : nullptr;
#endif
    const auto status = __real_harness_tool_ingest(binding, ref, receipt, chunks, count, completion, begin);
#ifdef RELMOOR_BENCH_STAGE_PROFILE
    ingesting = nullptr;
#endif
    if (start && (status == HARNESS_TOOL_OK || status == HARNESS_TOOL_SETTLED || status == HARNESS_TOOL_AMBIGUOUS)) {
        const auto end = now();
        if (receipt) record(tool_receipt, {start, end, ref->execution, 1, 0, 0, ref->operation});
        for (size_t i = 0; i < count; ++i)
            record(tool_chunk, {start, end, ref->execution, chunks[i].sequence, 0, chunks[i].size, ref->operation});
        if (completion && status == HARNESS_TOOL_SETTLED)
            record(tool_settlement, {start, end, ref->execution, 1, 0, 0, ref->operation});
    }
    return status;
}
}
