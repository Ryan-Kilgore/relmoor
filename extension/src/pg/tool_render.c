#include "postgres.h"

#include "catalog/pg_type_d.h"
#include "executor/spi.h"
#include "mb/pg_wchar.h"
#include "port/simd.h"
#include "utils/builtins.h"
#include "utils/fmgrprotos.h"
#include "utils/json.h"
#include "utils/jsonb.h"
#include "utils/numeric.h"
#include "utils/memutils.h"

#include "pg/statement.h"
#include "pg/tool.h"
#include "pg/tool_render.h"

RETAINED_STATEMENT(context_chunks, CURSOR_OPT_GENERIC_PLAN,
    "SELECT sequence,channel,data FROM harness.app_tool_chunk WHERE operation=$1 ORDER BY sequence", INT8OID);

struct Render {
    StringInfo text;
    size_t bytes;
    char *fixed;
    size_t capacity;
};

static void
emit(struct Render *out, const char *bytes, size_t size)
{
    if (out->text && size)
        appendBinaryStringInfo(out->text, bytes, size);
    if (out->fixed)
    {
        if (size > out->capacity - out->bytes)
            elog(ERROR, "rendered tool context exceeds bounded accounting");
        memcpy(out->fixed + out->bytes, bytes, size);
    }
    out->bytes += size;
}

static void
outer_payload(struct Render *out, const char *data, size_t size)
{
    size_t start = 0;
    for (size_t i = 0; i < size; ++i)
    {
        if (data[i] != '"' && data[i] != '\\')
            continue;
        emit(out, data + start, i - start);
        emit(out, "\\", 1);
        start = i;
    }
    emit(out, data + start, size - start);
}

static void
channel_payload(struct Render *out, const unsigned char *data, size_t size, bool binary)
{
    const char *chars = (const char *) data;
    size_t start = 0;
    size_t i = 0;
    while (i < size)
    {
        /* Channels often contain long unescaped spans. Use PostgreSQL's
         * portable byte vectors and leave all escape handling to the tail. */
        if (size - i >= sizeof(Vector8))
        {
            Vector8 block;
            vector8_load(&block, data + i);
            if (!vector8_has_le(block, 31) && !vector8_has(block, '"') &&
                !vector8_has(block, '\\') && (!binary || !vector8_is_highbit_set(block)))
            {
                i += sizeof(block);
                continue;
            }
        }
        unsigned char c = data[i++];
        if (c >= 32 && c != '"' && c != '\\' && (!binary || c < 128))
            continue;
        emit(out, chars + start, i - 1 - start);
        start = i;
        if (binary && (c == 0 || c >= 128))
        {
            const char escaped[] = {'\\','\\','\\','\\','0' + (c >> 6),'0' + ((c >> 3) & 7),'0' + (c & 7)};
            emit(out, escaped, sizeof(escaped));
        }
        else if (c == '\\')
            emit(out, "\\\\\\\\\\\\\\\\", binary ? 8 : 4);
        else if (c == '"')
            emit(out, "\\\\\\\"", 4);
        else
        {
            char escaped[] = {'\\','\\','u','0','0',"0123456789abcdef"[c >> 4],"0123456789abcdef"[c & 15]};
            const char *short_escape = NULL;
            switch (c)
            {
                case '\b': short_escape = "\\\\b"; break;
                case '\f': short_escape = "\\\\f"; break;
                case '\n': short_escape = "\\\\n"; break;
                case '\r': short_escape = "\\\\r"; break;
                case '\t': short_escape = "\\\\t"; break;
            }
            if (short_escape)
                emit(out, short_escape, 3);
            else
                emit(out, escaped, sizeof(escaped));
        }
    }
    emit(out, chars + start, size - start);
}

/* Match _app_observation_text on server encodings that require conversion.
 * Keep the ordinary UTF-8 path out of a PostgreSQL exception handler. */
static const char *
convert_channel(const char *data, int size)
{
    const char *volatile converted = NULL;
    MemoryContext caller = CurrentMemoryContext;
    PG_TRY();
    {
        converted = pg_any_to_server(data, size, PG_UTF8);
    }
    PG_CATCH();
    {
        if (geterrcode() != ERRCODE_CHARACTER_NOT_IN_REPERTOIRE &&
            geterrcode() != ERRCODE_UNTRANSLATABLE_CHARACTER)
            PG_RE_THROW();
        MemoryContextSwitchTo(caller);
        FlushErrorState();
    }
    PG_END_TRY();
    return (const char *) converted;
}

static void
init_varlena_buffer(StringInfo buffer)
{
    initStringInfo(buffer);
    char header[VARHDRSZ] = {0};
    appendBinaryStringInfo(buffer, header, sizeof(header));
}

static struct varlena *
finish_varlena_buffer(StringInfo buffer)
{
    struct varlena *result = (struct varlena *) buffer->data;
    SET_VARSIZE(result, buffer->len);
    return result;
}

static void
render_channel(struct Render *out, Datum bytes)
{
    if (!bytes)
    {
        emit(out, "null", 4);
        return;
    }
    bytea *value = DatumGetByteaPP(bytes);
    int size = VARSIZE_ANY_EXHDR(value);
    const char *data = VARDATA_ANY(value);
    const char *converted = GetDatabaseEncoding() == PG_UTF8 ?
        (pg_verify_mbstr(PG_UTF8, data, size, true) ? data : NULL) : convert_channel(data, size);
    emit(out, "\\\"", 2);
    channel_payload(out, (const unsigned char *) (converted ? converted : data),
                    converted && converted != data ? strlen(converted) : size, converted == NULL);
    emit(out, "\\\"", 2);
    if (converted && converted != data)
        pfree((void *) converted);
    if ((Pointer) value != DatumGetPointer(bytes))
        pfree(value);
}

static bool
valid_span_channel(const struct HarnessRenderSpan *spans, size_t count, unsigned channel)
{
    unsigned char tail[4];
    size_t held = 0, expected = 0;
    for (size_t i = 0; i < count; ++i)
    {
        if (spans[i].channel != channel)
            continue;
        const unsigned char *data = spans[i].data;
        size_t size = spans[i].size;
        if (held)
        {
            size_t take = Min(size, expected - held);
            memcpy(tail + held, data, take);
            held += take;
            if (held != expected)
                continue;
            if (!pg_verify_mbstr(PG_UTF8, (const char *) tail, held, true))
                return false;
            held = 0;
            data += take;
            size -= take;
        }
        if (!size)
            continue;
        size_t boundary = size - 1;
        while (boundary && size - boundary < sizeof(tail) && (data[boundary] & 0xc0) == 0x80)
            --boundary;
        expected = pg_utf_mblen(data + boundary);
        if (expected > size - boundary && expected <= sizeof(tail))
        {
            held = size - boundary;
            memcpy(tail, data + boundary, held);
            size = boundary;
        }
        if (!pg_verify_mbstr(PG_UTF8, (const char *) data, size, true))
            return false;
    }
    return held == 0;
}

static void
render_span_channel(struct Render *out, const struct HarnessRenderSpan *spans, size_t count, unsigned channel)
{
    bool binary = !valid_span_channel(spans, count, channel);
    emit(out, "\\\"", 2);
    for (size_t i = 0; i < count; ++i)
        if (spans[i].channel == channel)
            channel_payload(out, spans[i].data, spans[i].size, binary);
    emit(out, "\\\"", 2);
}

/* Canonical v2 completion fields in PostgreSQL JSONB key order. */
static bool
render_v2_fields(struct Render *out, Jsonb *completion, int outcome, const char *const *outcomes,
                 const struct HarnessRenderSpan *spans, size_t count)
{
    static const char *const keys[] = {"detail", "signal", "outcome", "exit_code", "truncated", "final_sequence"};
    JsonbValue values[lengthof(keys)];
    if (!JB_ROOT_IS_OBJECT(completion) || JB_ROOT_COUNT(completion) != lengthof(keys))
        return false;
    for (size_t i = 0; i < lengthof(keys); ++i)
    {
        if (!getKeyJsonValueFromContainer(&completion->root, keys[i], strlen(keys[i]), &values[i]))
            return false;
    }
    if (values[0].type != jbvString ||
        (values[1].type != jbvNumeric && values[1].type != jbvNull) ||
        (values[3].type != jbvNumeric && values[3].type != jbvNull) ||
        values[4].type != jbvBool || values[5].type != jbvNumeric)
        return false;

    StringInfoData detail;
    initStringInfo(&detail);
    escape_json_with_len(&detail, values[0].val.string.val, values[0].val.string.len);
    for (size_t i = 0; i < lengthof(keys); ++i)
    {
        if (i)
            emit(out, ", ", 2);
        if (i == 2)
        {
            static const char stderr_key[] = "\\\"stderr\\\": ";
            static const char stdout_key[] = ", \\\"stdout\\\": ";
            emit(out, stderr_key, sizeof(stderr_key) - 1);
            render_span_channel(out, spans, count, 2);
            emit(out, stdout_key, sizeof(stdout_key) - 1);
            render_span_channel(out, spans, count, 1);
            emit(out, ", ", 2);
        }
        emit(out, "\\\"", 2);
        emit(out, keys[i], strlen(keys[i]));
        emit(out, "\\\": ", 4);
        if (i == 0)
            outer_payload(out, detail.data, detail.len);
        else if (i == 2 && outcome > 0)
        {
            emit(out, "\\\"", 2);
            emit(out, outcomes[outcome - 1], strlen(outcomes[outcome - 1]));
            emit(out, "\\\"", 2);
        }
        else if (i == 2 || values[i].type == jbvNull)
            emit(out, "null", 4);
        else if (values[i].type == jbvBool)
            emit(out, values[i].val.boolean ? "true" : "false", values[i].val.boolean ? 4 : 5);
        else
        {
            char *number = DatumGetCString(DirectFunctionCall1(numeric_out, NumericGetDatum(values[i].val.numeric)));
            emit(out, number, strlen(number));
            pfree(number);
        }
    }
    pfree(detail.data);
    return true;
}

static size_t
render_tool(struct Render out, Datum call, Datum completion, const Datum channels[2],
            const struct HarnessRenderSpan *spans, size_t span_count)
{
    static const char *const outcomes[] = {"succeeded", "failed", "declined", "canceled", "timed_out"};
    Jsonb *disposition = DatumGetJsonbP(completion);
    JsonbValue *outcome = getKeyJsonValueFromContainer(&disposition->root, "outcome", 7, NULL);
    int number = 0;
    if (outcome && outcome->type != jbvNull)
    {
        if (outcome->type != jbvNumeric && outcome->type != jbvString)
            elog(ERROR, "invalid tool completion outcome");
        const char *value = outcome->type == jbvString ?
            pnstrdup(outcome->val.string.val, outcome->val.string.len) :
            DatumGetCString(DirectFunctionCall1(numeric_out, NumericGetDatum(outcome->val.numeric)));
        number = pg_strtoint32(value);
    }
    StringInfoData small;
    static const char prefix[] = "{\"type\": \"function_call_output\", \"output\": \"{";
    static const char suffix[] = "}\", \"call_id\": ";

    const bool valid_outcome = number > 0 && (size_t) number <= lengthof(outcomes);
    initStringInfo(&small);
    emit(&out, prefix, sizeof(prefix) - 1);
    if (spans && render_v2_fields(&out, disposition,
                                 valid_outcome ? number : 0,
                                 outcomes, spans, span_count))
        goto call_id;
    Datum values[] = {CStringGetTextDatum("outcome"), 0, CStringGetTextDatum("stdout"), 0,
                      CStringGetTextDatum("stderr"), 0};
    bool nulls[] = {false, true, false, true, false, true};
    Oid types[] = {TEXTOID, TEXTOID, TEXTOID, TEXTOID, TEXTOID, TEXTOID};
    if (valid_outcome)
    {
        values[1] = CStringGetTextDatum(outcomes[number - 1]);
        nulls[1] = false;
    }
    Datum replacements = jsonb_build_object_worker(lengthof(values), values, nulls, types, false, false);
    Jsonb *body = DatumGetJsonbP(DirectFunctionCall2(jsonb_concat, completion, replacements));
    JsonbIterator *it = JsonbIteratorInit(&body->root);
    JsonbValue key, value;
    JsonbIteratorToken token;
    if (JsonbIteratorNext(&it, &value, true) != WJB_BEGIN_OBJECT)
        elog(ERROR, "unexpected tool completion shape");
    bool first = true;
    while ((token = JsonbIteratorNext(&it, &key, true)) == WJB_KEY)
    {
        if (!first)
            emit(&out, ", ", 2);
        first = false;
        resetStringInfo(&small);
        escape_json_with_len(&small, key.val.string.val, key.val.string.len);
        outer_payload(&out, small.data, small.len);
        emit(&out, ": ", 2);
        if (JsonbIteratorNext(&it, &value, true) != WJB_VALUE)
            elog(ERROR, "unexpected tool completion value");
        if (key.val.string.len == 6 && memcmp(key.val.string.val, "stdout", 6) == 0)
        {
            if (spans)
                render_span_channel(&out, spans, span_count, 1);
            else
                render_channel(&out, channels[0]);
        }
        else if (key.val.string.len == 6 && memcmp(key.val.string.val, "stderr", 6) == 0)
        {
            if (spans)
                render_span_channel(&out, spans, span_count, 2);
            else
                render_channel(&out, channels[1]);
        }
        else
        {
            resetStringInfo(&small);
            Jsonb *item = JsonbValueToJsonb(&value);
            JsonbToCString(&small, &item->root, 0);
            outer_payload(&out, small.data, small.len);
            pfree(item);
        }
    }
    if (token != WJB_END_OBJECT || JsonbIteratorNext(&it, &value, true) != WJB_DONE)
        elog(ERROR, "unexpected end of tool completion");
call_id:
    emit(&out, suffix, sizeof(suffix) - 1);
    resetStringInfo(&small);
    escape_json_text(&small, DatumGetTextPP(call));
    emit(&out, small.data, small.len);
    emit(&out, "}", 1);
    pfree(small.data);
    return out.bytes;
}

size_t
harness_tool_render(StringInfo dest, Datum call, Datum completion, const Datum channels[2])
{
    return render_tool((struct Render) {.text = dest}, call, completion, channels, NULL, 0);
}

size_t
harness_tool_render_spans(StringInfo dest, Datum call, Datum completion,
                          const struct HarnessRenderSpan *spans, size_t count)
{
    return render_tool((struct Render) {.text = dest}, call, completion, NULL, spans, count);
}

static size_t
read_spans(Datum operation, struct HarnessRenderSpan **spans, bool read_only)
{
    size_t total = 0;
    if (statement_execute(&context_chunks, &operation, NULL, read_only, HARNESS_TOOL_CHUNK_LIMIT + 1) != SPI_OK_SELECT ||
        SPI_processed > HARNESS_TOOL_CHUNK_LIMIT)
        elog(ERROR, "unexpected tool context chunk result");

    *spans = palloc_array(struct HarnessRenderSpan, Max(SPI_processed, 1));
    for (uint64 i = 0; i < SPI_processed; ++i)
    {
        bool isnull;
        HeapTuple row = SPI_tuptable->vals[i];
        TupleDesc desc = SPI_tuptable->tupdesc;
        Datum seq = SPI_getbinval(row, desc, 1, &isnull);
        if (isnull || DatumGetInt32(seq) != (int32) (i + 1))
            elog(ERROR, "noncontiguous tool context chunks");
        Datum channel = SPI_getbinval(row, desc, 2, &isnull);
        if (isnull || DatumGetInt32(channel) < 1 || DatumGetInt32(channel) > 2)
            elog(ERROR, "invalid tool context channel");
        Datum data = SPI_getbinval(row, desc, 3, &isnull);
        if (isnull)
            elog(ERROR, "missing tool context chunk");
        bytea *piece = DatumGetByteaPP(data);
        size_t size = VARSIZE_ANY_EXHDR(piece);
        if (!size || size > HARNESS_TOOL_OUTPUT_MAX - total)
            elog(ERROR, "invalid tool context chunk size");
        (*spans)[i] = (struct HarnessRenderSpan) {
            (const unsigned char *) VARDATA_ANY(piece), size, DatumGetInt32(channel)
        };
        total += size;
    }
    return total;
}

size_t
harness_tool_context_into(Datum operation, Datum call, Datum completion, char *out, size_t capacity)
{
    MemoryContext parent = CurrentMemoryContext;
    MemoryContext memory = AllocSetContextCreate(parent, "RELMOOR tool rendering", ALLOCSET_DEFAULT_SIZES);
    struct HarnessRenderSpan *spans;
    MemoryContextSwitchTo(memory);
    /* The worker has obtained the settled tool row in a fresh command
     * snapshot. The transaction's initial snapshot may predate its chunks. */
    read_spans(operation, &spans, false);
    SPITupleTable *chunks = SPI_tuptable;
    size_t size = render_tool((struct Render) {.fixed = out, .capacity = capacity},
                              call, completion, NULL, spans, SPI_processed);
    SPI_freetuptable(chunks);
    MemoryContextSwitchTo(parent);
    MemoryContextDelete(memory);
    return size;
}

PG_FUNCTION_INFO_V1(harness_app_v2_tool_context);
Datum
harness_app_v2_tool_context(PG_FUNCTION_ARGS)
{
    struct HarnessRenderSpan *spans;
    StringInfoData rendered;
    MemoryContext caller = CurrentMemoryContext;
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "cannot read tool context chunks");
    size_t total = read_spans(PG_GETARG_DATUM(0), &spans, true);
    MemoryContext spi = MemoryContextSwitchTo(caller);
    init_varlena_buffer(&rendered);
    enlargeStringInfo(&rendered, total + 256);
    MemoryContextSwitchTo(spi);
    render_tool((struct Render) {.text = &rendered}, PG_GETARG_DATUM(1), PG_GETARG_DATUM(2), NULL, spans, SPI_processed);
    text *result = finish_varlena_buffer(&rendered);
    SPI_finish();
    PG_RETURN_TEXT_P(result);
}
