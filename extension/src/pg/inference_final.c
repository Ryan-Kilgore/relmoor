#include "pg/session_internal.h"
#include "pg/statement.h"
#include "pg/tool_internal.h"

RETAINED_STATEMENT(cap_plan, CURSOR_OPT_GENERIC_PLAN,
    "WITH reused AS MATERIALIZED (SELECT EXISTS (SELECT FROM harness.app_tool "
    "WHERE (execution,call_id)=($1,$2)) AS found) "
    "SELECT reused.found, CASE WHEN NOT reused.found THEN (SELECT p.primitive_id FROM harness.app_primitive p "
    "WHERE p.primitive_id=(SELECT pin.primitive_id FROM harness.app_definition_tool pin "
    "WHERE (pin.revision,pin.action)=((SELECT revision FROM harness.run WHERE id=$1),$4)) "
    "AND ((SELECT capabilities FROM harness.app_session WHERE id=$3) & p.capability)<>0 "
    "AND p.routing_class='external_runner') END FROM reused",
    INT8OID, TEXTOID, UUIDOID, TEXTOID);


/* Keep the archive fence and lock order of the original SQL entry point.
 * After a stale result there is no parsing, frontier invalidation or write. */
static Datum
lock_final(Datum execution, Datum epoch)
{
    static SPIPlanPtr archive_lock, execution_lock, inference_lock;
    Oid types[] = {INT8OID, INT4OID};
    Datum args[] = {execution, epoch};
    Datum session;

    session_select_plan(&archive_lock, "SELECT pg_catalog.pg_advisory_xact_lock_shared(4859972357858807::bigint)",
        0, NULL, NULL, NULL, false, 1, 1);
    session_select_plan(&execution_lock, "SELECT session FROM harness.app_execution "
        "WHERE id=$1 AND v2 AND epoch=$2 AND state='inferring' FOR NO KEY UPDATE",
        lengthof(types), types, args, NULL, false, 1, 1);
    if (!SPI_processed)
        return 0;
    session = session_required(session_row(0), 1);
    session_select_plan(&inference_lock, "SELECT 1 FROM harness.app_inference "
        "WHERE (execution,epoch)=($1,$2) AND state='started' FOR NO KEY UPDATE",
        lengthof(types), types, args, NULL, false, 1, 1);
    if (!SPI_processed)
        return 0;
    set_config_option("synchronous_commit", "on", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_LOCAL, true, 0, false);
    session_invalidate(DatumGetUUIDP(session)->data);
    return session;
}

struct FinalInput {
    Datum execution, epoch, output, display, kind, model, usage[5];
    const char *display_data;
    size_t display_size;
    bool valid, terminal, terminal_null;
};

enum { FINAL_CALL_LIMIT = 16 };
struct FinalCalls {
    Datum ids[FINAL_CALL_LIMIT], primitives[FINAL_CALL_LIMIT], raw[FINAL_CALL_LIMIT],
        parsed[FINAL_CALL_LIMIT], hashes[FINAL_CALL_LIMIT];
    int count;
};

static const char invalid_final[] =
    "Provider result exceeds the display, canonical output or metadata limit, or contains invalid text.";
static const char invalid_array[] = "Provider result is not a valid canonical output array.";
static const char invalid_call[] = "Provider returned an invalid or repeated tool call.";

/* One copy from the mailbox (or decoded JSONB argument) into the typed datum.
 * The extra byte is for jsonb_in, not part of the stored text/bytea. */
static text *
terminated_text(const char *bytes, size_t size)
{
    text *t = palloc(VARHDRSZ + size + 1);

    SET_VARSIZE(t, VARHDRSZ + size);
    memcpy(VARDATA(t), bytes, size);
    VARDATA(t)[size] = '\0';
    return t;
}

static Datum
parse_jsonb(const char *bytes)
{
    ErrorSaveContext error = {.type = T_ErrorSaveContext};
    LOCAL_FCINFO(fcinfo, 1);
    Datum parsed;

    InitFunctionCallInfoData(*fcinfo, NULL, 1, InvalidOid, (Node *) &error, NULL);
    fcinfo->args[0] = (NullableDatum) {CStringGetDatum(bytes), false};
    parsed = jsonb_in(fcinfo);
    return error.error_occurred ? (Datum) 0 : parsed;
}

static JsonbValue *
final_field(JsonbValue *object, const char *key, int size, JsonbValue *field)
{
    if (object->type != jbvBinary || !JsonContainerIsObject(object->val.binary.data))
        return NULL;
    return getKeyJsonValueFromContainer(object->val.binary.data, key, size, field);
}

static bool
json_string_is(const JsonbValue *field, const char *bytes, int size)
{
    return field && field->type == jbvString && field->val.string.len == size &&
        memcmp(field->val.string.val, bytes, (size_t) size) == 0;
}

/* Compare the decoded message parts without building a second large datum.
 * The replay query reads the same string fields in provider/context order. */
static bool
matches_context_display(Jsonb *batch, const char *display, size_t size)
{
    JsonbIterator *items = JsonbIteratorInit(&batch->root);
    JsonbValue item;
    JsonbIteratorToken item_token;
    size_t used = 0;

    while ((item_token = JsonbIteratorNext(&items, &item, true)) != WJB_DONE)
    {
        JsonbValue type, content, part;
        JsonbValue *parts;
        JsonbIteratorToken part_token;

        if (item_token != WJB_ELEM || !json_string_is(final_field(&item, "type", 4, &type), "message", 7))
            continue;
        parts = final_field(&item, "content", 7, &content);
        if (!parts || parts->type != jbvBinary || !JsonContainerIsArray(parts->val.binary.data))
            continue;
        JsonbIterator *iterator = JsonbIteratorInit(parts->val.binary.data);
        while ((part_token = JsonbIteratorNext(&iterator, &part, true)) != WJB_DONE)
        {
            JsonbValue kind, value;
            JsonbValue *field;

            if (part_token != WJB_ELEM)
                continue;
            field = final_field(&part, "type", 4, &kind);
            if (json_string_is(field, "output_text", 11))
                field = final_field(&part, "text", 4, &value);
            else if (json_string_is(field, "refusal", 7))
                field = final_field(&part, "refusal", 7, &value);
            else
                continue;
            if (!field || field->type != jbvString)
                return false;
            const size_t length = field->val.string.len;
            if (length > size - used || (length && memcmp(display + used, field->val.string.val, length) != 0))
                return false;
            used += length;
        }
    }
    return used == size;
}

static const char *
prepare_calls(const struct FinalInput *f, Datum session, Jsonb *batch, struct FinalCalls *calls)
{
    static SPIPlanPtr arguments_plan;
    JsonbIterator *it = JsonbIteratorInit(&batch->root);
    JsonbValue item;
    JsonbIteratorToken token;

    while ((token = JsonbIteratorNext(&it, &item, true)) != WJB_DONE)
    {
        JsonbValue type_field, id_field, name_field, namespace_field, args_field;
        JsonbValue *id, *name, *ns, *raw;
        const char *object;
        text *raw_text;
        Datum parsed, primitive;
        bool unpinned;
        Datum lookup[4], invocation;
        int index = calls->count;
        unsigned digest_size;
        bytea *digest;
        char *encoded;

        if (token != WJB_ELEM ||
            !json_string_is(final_field(&item, "type", 4, &type_field), "function_call", 13))
            continue;
        if (f->terminal || f->terminal_null || index == FINAL_CALL_LIMIT)
            return invalid_call;
        id = final_field(&item, "call_id", 7, &id_field);
        name = final_field(&item, "name", 4, &name_field);
        ns = final_field(&item, "namespace", 9, &namespace_field);
        raw = final_field(&item, "arguments", 9, &args_field);
        if (!id || id->type != jbvString || id->val.string.len < 1 || id->val.string.len > 128 ||
            !name || name->type != jbvString || (ns && ns->type != jbvNull && !json_string_is(ns, "workspace", 9)) ||
            !raw || raw->type != jbvString || raw->val.string.len < 1 ||
            raw->val.string.len > HARNESS_EVENT_ARGUMENT_BYTES)
            return invalid_call;
        raw_text = terminated_text(raw->val.string.val, (size_t) raw->val.string.len);
        object = VARDATA(raw_text) + strspn(VARDATA(raw_text), " \t\r\n");
        if (*object != '{' || !json_validate(raw_text, true, false))
            return invalid_call;
        for (int i = 0; i < index; ++i)
        {
            const text *previous = (const text *) DatumGetPointer(calls->ids[i]);

            if (VARSIZE_ANY_EXHDR(previous) == (size_t) id->val.string.len &&
                memcmp(VARDATA(previous), id->val.string.val, (size_t) id->val.string.len) == 0)
                return invalid_call;
        }

        invocation = PointerGetDatum(cstring_to_text_with_len(id->val.string.val, id->val.string.len));
        lookup[0] = f->execution;
        lookup[1] = invocation;
        lookup[2] = session;
        lookup[3] = PointerGetDatum(cstring_to_text_with_len(name->val.string.val, name->val.string.len));
        if (statement_execute(&cap_plan, lookup, NULL, false, 1) != SPI_OK_SELECT ||
            !SPI_tuptable || SPI_tuptable->tupdesc->natts != 2)
            session_bad_row("unexpected SPI result shape");
        if (session_flag(session_row(0), 1))
            return invalid_call;
        primitive = session_get(session_row(0), 2, &unpinned);
        if (unpinned)
            return "Provider requested a tool outside the pinned session capabilities.";
        calls->primitives[index] = Int64GetDatum(DatumGetInt64(primitive));
        SPI_freetuptable(SPI_tuptable);

        parsed = parse_jsonb(VARDATA(raw_text));
        if (!parsed)
            return "Provider returned tool arguments outside the supported JSON range.";
        session_select_plan(&arguments_plan, "SELECT harness._app_valid_arguments(p,$2) "
            "FROM harness.app_primitive p WHERE p.primitive_id=$1", 2, (Oid[]) {INT8OID, JSONBOID},
            (Datum[]) {calls->primitives[index], parsed}, NULL, false, 1, 1);
        if (!session_flag(session_row(0), 1))
            return "Provider returned invalid arguments for a pinned workspace tool.";
        SPI_freetuptable(SPI_tuptable);

        /* The old SQL boundary stored convert_to(raw,'UTF8'). In a UTF-8
         * database the decoded text itself is already that exact bytea. */
        encoded = pg_server_to_any(VARDATA(raw_text), raw->val.string.len, PG_UTF8);
        if (encoded != VARDATA(raw_text))
        {
            pfree(raw_text);
            raw_text = cstring_to_text(encoded);
            pfree(encoded);
        }
        digest = palloc(VARHDRSZ + HARNESS_SESSION_HASH_BYTES);
        SET_VARSIZE(digest, VARHDRSZ + HARNESS_SESSION_HASH_BYTES);
        if (EVP_Digest(VARDATA(raw_text), VARSIZE_ANY_EXHDR(raw_text), (unsigned char *) VARDATA(digest),
                &digest_size, EVP_sha256(), NULL) != 1 || digest_size != HARNESS_SESSION_HASH_BYTES)
            elog(ERROR, "RELMOOR could not hash provider arguments");
        calls->ids[index] = invocation;
        calls->raw[index] = PointerGetDatum(raw_text);
        calls->parsed[index] = parsed;
        calls->hashes[index] = PointerGetDatum(digest);
        ++calls->count;
    }
    if (!f->terminal && !f->terminal_null && !calls->count)
        return "Provider tool result did not contain a tool call.";
    return NULL;
}

static enum HarnessSessionOutcome
store_final(const struct FinalInput *f, Datum session, const char *canonical, struct HarnessFinalOffer *offer)
{
    static SPIPlanPtr final_plan;
    const char *failure = invalid_final;
    struct FinalCalls calls = {.count = 0};
    Datum batch = 0;
    bool display_ref = false;
    Oid types[] = {INT8OID, INT4OID, UUIDOID, INT4OID, TEXTOID, TEXTOID, TEXTOID,
        INT8OID, INT8OID, INT8OID, INT8OID, INT8OID, BOOLOID, JSONBOID, TEXTARRAYOID,
        INT8ARRAYOID, BYTEAARRAYOID, JSONBARRAYOID, BYTEAARRAYOID, TEXTOID};
    Datum args[lengthof(types)] = {f->execution, f->epoch, session};
    char nulls[lengthof(types)];

    if (f->valid)
    {
        batch = parse_jsonb(canonical ? canonical : TextDatumGetCString(f->output));
        Jsonb *json = batch ? DatumGetJsonbP(batch) : NULL;

        failure = json && JB_ROOT_IS_ARRAY(json) && !JB_ROOT_IS_SCALAR(json) ?
            prepare_calls(f, session, json, &calls) : invalid_array;
        if (!failure && f->display_size)
        {
            display_ref = matches_context_display(json, f->display_data, f->display_size);
            if (!display_ref && canonical)
                failure = invalid_final;
        }
    }
    memset(nulls, ' ', sizeof(nulls));
    if (failure)
    {
        memset(nulls + 3, 'n', 16);
        args[19] = CStringGetTextDatum(failure);
    }
    else
    {
        args[3] = Int32GetDatum(display_ref ? (int32) f->display_size : 0);
        if (!display_ref && f->display_size)
            args[4] = f->display;
        else
            nulls[4] = 'n';
        args[5] = f->kind;
        args[6] = f->model;
        memcpy(args + 7, f->usage, sizeof(f->usage));
        args[12] = BoolGetDatum(f->terminal);
        if (f->terminal_null)
            nulls[12] = 'n';
        args[13] = batch;
        nulls[19] = 'n';
        if (calls.count)
        {
            args[14] = PointerGetDatum(construct_array(calls.ids, calls.count, TEXTOID, -1, false, TYPALIGN_INT));
            args[15] = PointerGetDatum(construct_array_builtin(calls.primitives, calls.count, INT8OID));
            args[16] = PointerGetDatum(construct_array(calls.raw, calls.count, BYTEAOID, -1, false, TYPALIGN_INT));
            args[17] = PointerGetDatum(construct_array(calls.parsed, calls.count, JSONBOID, -1, false, TYPALIGN_INT));
            args[18] = PointerGetDatum(construct_array(calls.hashes, calls.count, BYTEAOID, -1, false, TYPALIGN_INT));
        }
        else
            memset(nulls + 14, 'n', 5);
    }
    session_select_plan(&final_plan, "SELECT harness._app_v2_publish_final("
        "$1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13,$14,$15,$16,$17,$18,$19,$20)",
        lengthof(types), types, args, nulls, false, 1, 1);
    enum HarnessSessionOutcome outcome = session_get_outcome(session_row(0));
    if (offer && outcome == HARNESS_SESSION_OK && !failure && calls.count == 1) {
        struct HarnessToolCandidate candidate = {.epoch = DatumGetInt32(f->epoch), .ordinal = 1};
        memcpy(candidate.ref.session, DatumGetUUIDP(session)->data, sizeof(candidate.ref.session));
        candidate.ref.execution = DatumGetInt64(f->execution);
        /* A contended workspace or recipient must not stall finalization. The
         * caller retries the exact final alone on an optional offer lock timeout. */
        set_config_option("lock_timeout", "1ms", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_LOCAL, true, 0, false);
        offer->attempted = true;
        for (struct HarnessFinalOffer *o = offer; o; o = o->next) {
            struct HarnessDispatchBatch batch = {0};
            struct Work work = {.binding = o->binding, .primitives = o->primitives,
                .primitive_count = o->primitive_count, .candidate = &candidate, .capacity = 1,
                .grant = o->grant, .batch = &batch, .permit = o->permit, .records = o->record};
            enum HarnessToolResult result = execute_offer_batch(&work);
            if (result == HARNESS_TOOL_DISPATCH) {
                o->issued = true;
                break;
            }
            if (result == HARNESS_TOOL_PRESSURE || result == HARNESS_TOOL_BLOCKED)
                break;
        }
    }
    return outcome;
}

/* Compatibility entry for the existing privileged SQL fixture. The worker
 * does not invoke this nested SPI wrapper. */
PG_FUNCTION_INFO_V1(harness_app_v2_store_final);
Datum
harness_app_v2_store_final(PG_FUNCTION_ARGS)
{
    struct FinalInput f = {0};
    Datum session;
    enum HarnessSessionOutcome outcome = HARNESS_SESSION_STALE;

    if (PG_ARGISNULL(0) || PG_ARGISNULL(1))
        PG_RETURN_INT32(outcome);
    f.execution = PG_GETARG_DATUM(0);
    f.epoch = PG_GETARG_DATUM(1);
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "RELMOOR final fixture could not connect SPI");
    session = lock_final(f.execution, f.epoch);
    if (session)
    {
        bool present = true;

        for (int i = 2; i <= 10; ++i)
            present &= !PG_ARGISNULL(i);
        if (present)
        {
            const size_t output_size = toast_raw_datum_size(PG_GETARG_DATUM(2)) - VARHDRSZ;
            const size_t display_size = toast_raw_datum_size(PG_GETARG_DATUM(3)) - VARHDRSZ;
            const size_t kind_size = toast_raw_datum_size(PG_GETARG_DATUM(4)) - VARHDRSZ;
            const size_t model_size = toast_raw_datum_size(PG_GETARG_DATUM(5)) - VARHDRSZ;

            f.output = PG_GETARG_DATUM(2);
            f.display = PG_GETARG_DATUM(3);
            f.display_size = display_size;
            f.kind = PG_GETARG_DATUM(4);
            f.model = PG_GETARG_DATUM(5);
            f.valid = output_size >= 2 && output_size <= HARNESS_OUTPUT_BYTES &&
                display_size <= HARNESS_DISPLAY_BYTES && model_size >= 1 && model_size <= HARNESS_MODEL_BYTES;
            if (f.valid && display_size)
                f.display_data = VARDATA_ANY(PG_GETARG_TEXT_PP(3));
            if (kind_size == 11 || kind_size == 17)
            {
                text *kind = PG_GETARG_TEXT_PP(4);

                f.valid &= memcmp(VARDATA_ANY(kind), kind_size == 11 ? "oauth_codex" : "openai_compatible", kind_size) == 0;
            }
            else
                f.valid = false;
            for (size_t i = 0; i < lengthof(f.usage); ++i)
            {
                f.usage[i] = PG_GETARG_DATUM(6 + i);
                f.valid &= DatumGetInt64(f.usage[i]) >= 0;
            }
        }
        f.terminal_null = PG_ARGISNULL(11);
        f.terminal = !f.terminal_null && PG_GETARG_BOOL(11);
        outcome = store_final(&f, session, NULL, NULL);
    }
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "RELMOOR final fixture could not finish SPI");
    PG_RETURN_INT32(outcome);
}

struct FinalScratch {
    const struct HarnessFinalResult *result;
    struct HarnessFinalOffer *offer;
    enum HarnessSessionOutcome outcome;
};

static void
final_tx(void *opaque)
{
    struct FinalScratch *s = opaque;
    const struct HarnessFinalResult *f = s->result;
    struct FinalInput input = {.execution = Int64GetDatum((int64) f->execution),
        .epoch = Int32GetDatum((int32) f->epoch), .terminal = !f->has_calls};
    Datum session = lock_final(input.execution, input.epoch);
    const char *canonical = NULL;

    if (!session)
    {
        s->outcome = HARNESS_SESSION_STALE;
        return;
    }
    input.valid = f->output_json.size >= 2 && session_valid_text(f->output_json, HARNESS_OUTPUT_BYTES) &&
        session_valid_text(f->display, HARNESS_DISPLAY_BYTES) && f->model.size != 0 &&
        session_valid_text(f->model, HARNESS_MODEL_BYTES) && f->usage.input_tokens <= PG_INT64_MAX &&
        f->usage.output_tokens <= PG_INT64_MAX && f->usage.cached_input_tokens <= PG_INT64_MAX &&
        f->usage.reasoning_tokens <= PG_INT64_MAX && f->usage.duration_ms <= PG_INT64_MAX;
    if (input.valid)
    {
        text *output = terminated_text(f->output_json.data, f->output_json.size);

        canonical = VARDATA(output);
        input.display_data = f->display.data;
        input.display_size = f->display.size;
        input.kind = CStringGetTextDatum(f->openai_compatible ? "openai_compatible" : "oauth_codex");
        input.model = session_text_arg(f->model);
        input.usage[0] = Int64GetDatum((int64) f->usage.input_tokens);
        input.usage[1] = Int64GetDatum((int64) f->usage.output_tokens);
        input.usage[2] = Int64GetDatum((int64) f->usage.cached_input_tokens);
        input.usage[3] = Int64GetDatum((int64) f->usage.reasoning_tokens);
        input.usage[4] = Int64GetDatum((int64) f->usage.duration_ms);
    }
    s->outcome = store_final(&input, session, canonical, s->offer);
}

int
harness_commit_final(const struct HarnessFinalResult *f, enum HarnessSessionOutcome *outcome, struct HarnessFinalOffer *offer)
{
    struct FinalScratch scratch = {.result = f, .offer = offer};
    int status;

    if (!outcome)
        return HARNESS_PG_ABORTED;
    if (!f || !session_valid_epoch(f->execution, f->epoch))
    {
        *outcome = HARNESS_SESSION_STALE;
        return HARNESS_PG_COMMITTED;
    }
    status = session_tx(final_tx, &scratch);
    if (status == HARNESS_PG_COMMITTED)
        *outcome = scratch.outcome;
    else if (offer) {
        for (struct HarnessFinalOffer *o = offer; o; o = o->next) {
            if (o->permit->operation)
                harness_split_dispatch_withdraw(o->permit);
            o->issued = false;
        }
    }
    return status;
}
