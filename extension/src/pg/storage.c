#include "postgres.h"
#include "fmgr.h"
#include "access/detoast.h"
#include "pg/session.h"
#include "pg/tool.h"
#include "varatt.h"

/* Size checks use the TOAST header, not the large value. These predicates
 * preserve the NULL-passes or IS TRUE semantics of the former SQL checks. */
static bool
bytes_between(FunctionCallInfo fcinfo, int column, size_t lo, size_t hi)
{
    if (PG_ARGISNULL(column))
        return false;
    const size_t size = toast_raw_datum_size(PG_GETARG_DATUM(column)) - VARHDRSZ;
    return size >= lo && size <= hi;
}

static bool
integer_between(FunctionCallInfo fcinfo, int column, int32 lo, int32 hi)
{
    return !PG_ARGISNULL(column) && PG_GETARG_INT32(column) >= lo && PG_GETARG_INT32(column) <= hi;
}

static bool
bigint_between(FunctionCallInfo fcinfo, int column, int64 lo, int64 hi)
{
    return !PG_ARGISNULL(column) && PG_GETARG_INT64(column) >= lo && PG_GETARG_INT64(column) <= hi;
}

static bool
text_is(const text *value, const char *expected, size_t size)
{
    return VARSIZE_ANY_EXHDR(value) == size && memcmp(VARDATA_ANY(value), expected, size) == 0;
}

#define KIND(s) text_is(kind, s, sizeof(s) - 1)

PG_FUNCTION_INFO_V1(harness_app_event_shape);
Datum
harness_app_event_shape(PG_FUNCTION_ARGS)
{
    enum {
        KIND_ARG, BODY, STAMP, INLINE_DISPLAY, EVENT_TEXT, PHASE, EPOCH, OPERATION,
        ATTEMPT, GENERATION, CHUNK, CHANNEL, ACTION, VERSION, OUTCOME, EXIT_CODE,
        SIGNAL, TRUNCATED, DISPLAY_START, DISPLAY_COUNT, DISPLAY_BYTES
    };
    if (PG_ARGISNULL(KIND_ARG))
        PG_RETURN_BOOL(false);
    const text *kind = PG_GETARG_TEXT_PP(KIND_ARG);
    const bool inline_display = !PG_ARGISNULL(INLINE_DISPLAY);
    const bool display_ref = !PG_ARGISNULL(DISPLAY_START) || !PG_ARGISNULL(DISPLAY_COUNT) || !PG_ARGISNULL(DISPLAY_BYTES);

    if (PG_ARGISNULL(STAMP))
    {
        if (PG_ARGISNULL(BODY))
            PG_RETURN_BOOL(false);
        for (int i = INLINE_DISPLAY; i <= DISPLAY_BYTES; ++i)
            if (!PG_ARGISNULL(i))
                PG_RETURN_BOOL(false);
        PG_RETURN_BOOL(KIND("user") || KIND("model") || KIND("status") || KIND("tool") ||
                       KIND("chunk") || KIND("completion") || KIND("usage"));
    }
    if (!PG_ARGISNULL(BODY))
        PG_RETURN_BOOL(false);
    if (KIND("assistant_message"))
    {
        if (!integer_between(fcinfo, EPOCH, 1, 24) || inline_display == display_ref)
            PG_RETURN_BOOL(false);
        if (inline_display)
            PG_RETURN_BOOL(bytes_between(fcinfo, INLINE_DISPLAY, 1, HARNESS_DISPLAY_BYTES));
        PG_RETURN_BOOL(integer_between(fcinfo, DISPLAY_BYTES, 1, HARNESS_DISPLAY_BYTES) &&
                       integer_between(fcinfo, DISPLAY_START, 1, PG_INT32_MAX) &&
                       integer_between(fcinfo, DISPLAY_COUNT, 1, PG_INT32_MAX - PG_GETARG_INT32(DISPLAY_START) + 1));
    }
    if (inline_display || display_ref)
        PG_RETURN_BOOL(false);
    if (KIND("user"))
        PG_RETURN_BOOL(bytes_between(fcinfo, EVENT_TEXT, 1, HARNESS_PROMPT_BYTES));
    if (KIND("status"))
        PG_RETURN_BOOL(integer_between(fcinfo, PHASE, 1, 10) && bytes_between(fcinfo, EVENT_TEXT, 0, 4096));
    if (KIND("usage"))
        PG_RETURN_BOOL(integer_between(fcinfo, EPOCH, 1, 24));
    if (!bigint_between(fcinfo, OPERATION, 1, PG_INT64_MAX))
        PG_RETURN_BOOL(false);
    if (KIND("tool_output"))
        PG_RETURN_BOOL(integer_between(fcinfo, CHUNK, 1, PG_INT32_MAX) && integer_between(fcinfo, CHANNEL, 1, 2));
    if (KIND("tool_offered"))
        PG_RETURN_BOOL(bigint_between(fcinfo, ATTEMPT, 1, PG_INT64_MAX) &&
                       bigint_between(fcinfo, GENERATION, 1, PG_INT64_MAX) &&
                       bytes_between(fcinfo, EVENT_TEXT, 0, 4096) && bytes_between(fcinfo, ACTION, 1, 64) &&
                       bigint_between(fcinfo, VERSION, 1, PG_UINT32_MAX));
    if (KIND("tool_observation"))
        PG_RETURN_BOOL(integer_between(fcinfo, OUTCOME, 1, 6) && !PG_ARGISNULL(TRUNCATED) &&
                       integer_between(fcinfo, CHUNK, 0, PG_INT32_MAX) && bytes_between(fcinfo, EVENT_TEXT, 0, 4096) &&
                       (PG_ARGISNULL(SIGNAL) || bigint_between(fcinfo, SIGNAL, 0, PG_UINT32_MAX)));
    PG_RETURN_BOOL(false);
}

#undef KIND

PG_FUNCTION_INFO_V1(harness_app_tool_shape);
Datum
harness_app_tool_shape(PG_FUNCTION_ARGS)
{
    enum {
        ORDINAL, CAPABILITY, LAST_CHUNK, OUTPUT_BYTES, ARGUMENTS_JSON, ARGUMENTS_HASH, SNAPSHOT_HASH,
        OPERATION, ATTEMPT, GENERATION, NONCE, OFFERED, RECEIVED, COMPLETION, JOINED, LEGACY
    };
    const bool operation = !PG_ARGISNULL(OPERATION);
    const bool offered = !PG_ARGISNULL(OFFERED) && PG_GETARG_BOOL(OFFERED);
    const bool received = !PG_ARGISNULL(RECEIVED) && PG_GETARG_BOOL(RECEIVED);
    const bool completion = !PG_ARGISNULL(COMPLETION);
    const bool joined = !PG_ARGISNULL(JOINED);
    const bool legacy = !PG_ARGISNULL(LEGACY) && PG_GETARG_BOOL(LEGACY);
    const int32 capability = PG_ARGISNULL(CAPABILITY) ? 0 : PG_GETARG_INT32(CAPABILITY);

    PG_RETURN_BOOL(integer_between(fcinfo, ORDINAL, 1, HARNESS_TOOL_OFFER_MAX) &&
                   (capability == 1 || capability == 2 || capability == 4 || capability == 8 || capability == 16) &&
                   integer_between(fcinfo, LAST_CHUNK, 0, HARNESS_TOOL_CHUNK_LIMIT) &&
                   integer_between(fcinfo, OUTPUT_BYTES, 0, HARNESS_TOOL_OUTPUT_MAX) &&
                   (PG_ARGISNULL(ARGUMENTS_JSON) == PG_ARGISNULL(ARGUMENTS_HASH)) &&
                   (PG_ARGISNULL(ARGUMENTS_JSON) ||
                    (bytes_between(fcinfo, ARGUMENTS_JSON, 1, HARNESS_TOOL_ARGUMENTS_MAX) &&
                     bytes_between(fcinfo, ARGUMENTS_HASH, HARNESS_SESSION_HASH_BYTES, HARNESS_SESSION_HASH_BYTES))) &&
                   (PG_ARGISNULL(SNAPSHOT_HASH) ||
                    bytes_between(fcinfo, SNAPSHOT_HASH, HARNESS_SESSION_HASH_BYTES, HARNESS_SESSION_HASH_BYTES)) &&
                   operation == !PG_ARGISNULL(ATTEMPT) && operation == !PG_ARGISNULL(GENERATION) &&
                   (operation ? bytes_between(fcinfo, NONCE, 16, 16) : PG_ARGISNULL(NONCE)) &&
                   (!offered || operation) && (!received || offered) && (!completion || received) &&
                   completion == (joined || legacy) && !(joined && legacy));
}
