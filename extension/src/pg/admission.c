#include "pg/session_internal.h"
#include "pg/statement.h"

RETAINED_STATEMENT(ack_read_plan, CURSOR_OPT_GENERIC_PLAN,
    "SELECT v.legacy, coalesce(v.legacy_ack, (SELECT acknowledged FROM harness.app_session WHERE id=$1)), "
    "(SELECT latest FROM harness.app_session WHERE id=$1) FROM harness.app_v2_session v "
    "WHERE (v.session,v.owner,v.workspace)=($1,$2,$3)",
    UUIDOID, UUIDOID, UUIDOID);


static SPIPlanPtr command_plan;

struct PromptCommand {
    Datum owner, workspace, request, digest, session, prompt, labels;
    Datum credential, binding_credential, trace; /* Nullable, pass-by-reference. */
};

struct PromptResult {
    enum HarnessSessionOutcome outcome;
    Datum session, model;
    int64 execution;
    bool replayed;
};

static Datum
optional_value(struct Row r, int i)
{
    bool is_null;
    Datum value = session_get(r, i, &is_null);

    return is_null ? (Datum) 0 : value;
}

static void
prompt_write(SPIPlanPtr *plan, const char *sql, int n, Oid *types, Datum *args,
             const char *nulls, int status, uint64 rows)
{
    session_prepare(plan, sql, n, types);
    if (SPI_execute_plan(*plan, args, nulls, false, 0) != status || SPI_processed != rows)
        session_bad_row("unexpected Prompt write result");
}

static void
prompt_events(Datum session, Datum execution, Datum prompt)
{
    static SPIPlanPtr sequence_plan, events_plan;
    Oid session_type = UUIDOID;
    Datum latest;
    /* The session row is already locked. Reserve a contiguous pair, and let
     * the existing summary trigger process user then accepted in that order. */
    session_prepare(&sequence_plan, "UPDATE harness.app_session SET latest=latest + 2 WHERE id=$1 RETURNING latest", 1, &session_type);
    if (SPI_execute_plan(sequence_plan, &session, NULL, false, 0) != SPI_OK_UPDATE_RETURNING ||
        SPI_processed != 1 || !SPI_tuptable || SPI_tuptable->tupdesc->natts != 1)
        session_bad_row("could not allocate Prompt event sequences");
    latest = session_required(session_row(0), 1);
    prompt_write(&events_plan, "INSERT INTO harness.app_event(session,sequence,execution,kind,created_at,event_text,phase)"
        " VALUES ($1,$3 - 1,$2,'user',pg_catalog.clock_timestamp(),$4,NULL),"
        " ($1,$3,$2,'status',pg_catalog.clock_timestamp(),'',1)",
        4, (Oid[]) {UUIDOID, INT8OID, INT8OID, TEXTOID}, (Datum[]) {session, execution, latest, prompt},
        NULL, SPI_OK_INSERT, 2);
}

static void
prompt_publish(const struct PromptCommand *p, struct PromptResult *r, Datum credential, Datum trace,
               Datum item, int32 bytes, Datum labels, bool labels_changed, bool defer_events)
{
    static SPIPlanPtr admit_plan, execution_plan, item_plan, label_update_plan, receipt_plan;
    Datum execution;

    session_invalidate(DatumGetUUIDP(p->session)->data);

    /* Keep the canonical managed kernel admission and its history actor. The
     * private C transition switches to the cached controller principal and
     * restores it even on ERROR. Only this small substrate input uses JSON. */
    session_select_plan(&admit_plan,
        "SELECT (harness._app_transition('admit', pg_catalog.jsonb_build_object('name', 'harness.application',"
        " 'budget', 0, 'input', pg_catalog.jsonb_build_object('session', $1, 'model', $2, 'request', $3)))->>'run')::bigint",
        3, (Oid[]) {UUIDOID, TEXTOID, UUIDOID}, (Datum[]) {p->session, r->model, p->request}, NULL, false, 1, 1);
    execution = session_required(session_row(0), 1);
    r->execution = DatumGetInt64(execution);
    if (r->execution <= 0)
        session_bad_row("invalid admitted run ID");

    prompt_write(&execution_plan,
        "INSERT INTO harness.app_execution(id,session,prompt_request,prompt,item_count,context_bytes,v2,credential_id,trace_id,v2_owner,v2_workspace)"
        " VALUES ($1,$2,$3::text,$4,1,2 + $5,true,$6,$7,$8,$9)",
        9, (Oid[]) {INT8OID, UUIDOID, UUIDOID, TEXTOID, INT4OID, UUIDOID, UUIDOID, UUIDOID, UUIDOID},
        (Datum[]) {execution, p->session, p->request, p->prompt, Int32GetDatum(bytes), credential, trace, p->owner, p->workspace},
        trace ? NULL : "      n  ", SPI_OK_INSERT, 1);
    prompt_write(&item_plan, "INSERT INTO harness.app_context_item(execution,ordinal,epoch,source,item,byte_len)"
        " VALUES ($1,1,0,'prompt',$2,$3)", 3, (Oid[]) {INT8OID, JSONBOID, INT4OID},
        (Datum[]) {execution, item, Int32GetDatum(bytes)}, NULL, SPI_OK_INSERT, 1);
    if (labels_changed)
        prompt_write(&label_update_plan, "UPDATE harness.app_v2_session SET labels=$2 WHERE session=$1",
            2, (Oid[]) {UUIDOID, JSONBOID}, (Datum[]) {p->session, labels}, NULL, SPI_OK_UPDATE, 1);

    if (!defer_events)
        prompt_events(p->session, execution, p->prompt);
    prompt_write(&receipt_plan, "INSERT INTO harness.app_v2_request(owner,workspace,request_id,kind,semantic_sha256,session,execution)"
        " VALUES ($1,$2,$3,3,$4,$5,$6)", 6, (Oid[]) {UUIDOID, UUIDOID, UUIDOID, BYTEAOID, UUIDOID, INT8OID},
        (Datum[]) {p->owner, p->workspace, p->request, p->digest, p->session, execution}, NULL, SPI_OK_INSERT, 1);
    /* Keep SQL callers and the combined worker synchronous. Native split
     * admission can use a WAL fence even when begin cannot be fused. */
    if (!harness_pg_group_commit_enabled())
        ForceSyncCommit();
}

/* The wire path has already locked the live binding. The private SQL fixture
 * path supplies trusted scope coordinates in its caller's transaction. */
static struct PromptResult
prompt_admit(const struct PromptCommand *p, bool defer_events)
{
    static SPIPlanPtr key_plan, hot_receipt_plan, cold_receipt_plan, parse_labels_plan, scope_plan, session_lock_plan,
        active_plan, merge_plan, pinned_credential_plan, default_credential_plan, context_item_plan;
    struct PromptResult r = {.outcome = HARNESS_SESSION_INVALID};
    Oid session_type = UUIDOID;
    Datum labels = 0, credential, trace, item;
    struct Row result;
    bool labels_changed = false;
    size_t prompt_size;
    int32 bytes;

    if (!p->request || session_empty_id(DatumGetUUIDP(p->request)->data) || !p->digest ||
        toast_raw_datum_size(p->digest) != VARHDRSZ + HARNESS_SESSION_HASH_BYTES)
        return r;

    set_config_option("synchronous_commit", "on", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_LOCAL, true, 0, false);
    if (p->owner && p->workspace)
    {
        Oid types[] = {UUIDOID, UUIDOID, UUIDOID, BYTEAOID};
        Datum args[] = {p->owner, p->workspace, p->request, p->digest};

        /* Exactly the two-int key used by Open and Interrupt. Probe under a
         * fresh command snapshot after waiting for a competing transaction. */
        session_select_plan(&key_plan, "SELECT pg_catalog.pg_advisory_xact_lock("
            " pg_catalog.hashtext($1::text || $2::text), pg_catalog.hashtext($3::text))",
            3, types, args, NULL, false, 1, 1);
        session_select_plan(&hot_receipt_plan, "SELECT kind = 3 AND semantic_sha256=$4, session, execution"
            " FROM harness.app_v2_request WHERE (owner,workspace,request_id)=($1,$2,$3)",
            lengthof(types), types, args, NULL, false, 1, 3);
        if (!SPI_processed)
            session_select_plan(&cold_receipt_plan, "SELECT kind = 3 AND semantic_sha256=$4, session, execution"
                " FROM harness.app_v2_archived_request WHERE (owner,workspace,request_id)=($1,$2,$3)",
                lengthof(types), types, args, NULL, false, 1, 3);
        if (SPI_processed)
        {
            result = session_row(0);
            if (!session_flag(result, 1))
                r.outcome = HARNESS_SESSION_CONFLICT;
            else
            {
                r.session = session_required(result, 2);
                r.execution = DatumGetInt64(session_required(result, 3));
                if (r.execution <= 0)
                    session_bad_row("invalid Prompt receipt execution");
                r.outcome = HARNESS_SESSION_OK;
                r.replayed = true;
            }
            return r;
        }
    }

    if (p->labels)
    {
        session_select_plan(&parse_labels_plan, "SELECT harness._app_v2_parse_labels($1)",
            1, (Oid[]) {TEXTOID}, (Datum[]) {p->labels}, NULL, true, 1, 1);
        labels = optional_value(session_row(0), 1);
        if (!labels)
            return r;
    }
    if (!p->session || !p->owner || !p->workspace)
    {
        r.outcome = HARNESS_SESSION_FORBIDDEN;
        return r;
    }
    session_select_plan(&scope_plan, "SELECT credential_id, trace_id FROM harness.app_v2_session"
        " WHERE (session,owner,workspace)=($1,$2,$3) AND NOT legacy",
        3, (Oid[]) {UUIDOID, UUIDOID, UUIDOID}, (Datum[]) {p->session, p->owner, p->workspace}, NULL, false, 1, 2);
    if (!SPI_processed)
    {
        r.outcome = HARNESS_SESSION_FORBIDDEN;
        return r;
    }
    r.session = p->session;
    if (!p->prompt)
        return r;
    prompt_size = toast_raw_datum_size(p->prompt);
    if (prompt_size <= VARHDRSZ || prompt_size > VARHDRSZ + HARNESS_PROMPT_BYTES)
        return r;
    result = session_row(0);
    credential = p->credential ? p->credential : optional_value(result, 1);
    if (!credential)
        credential = p->binding_credential;
    trace = p->trace ? p->trace : optional_value(result, 2);

    Datum session = p->session;
    session_select_plan(&session_lock_plan, "SELECT model FROM harness.app_session WHERE id=$1 FOR NO KEY UPDATE",
        1, &session_type, &session, NULL, false, 1, 1);
    r.model = session_required(session_row(0), 1);
    /* Only probe the active index after acquiring the session lock and never
     * lock an existing execution here: publishers lock execution first. */
    session_select_plan(&active_plan, "SELECT 1 FROM harness.app_execution"
        " WHERE session=$1 AND state NOT IN ('completed','failed','canceled')",
        1, &session_type, &session, NULL, false, 1, 1);
    if (SPI_processed)
    {
        r.outcome = HARNESS_SESSION_CONFLICT;
        return r;
    }
    if (labels)
    {
        session_select_plan(&merge_plan, "WITH candidate AS MATERIALIZED (SELECT labels AS prior_labels, labels || $2 AS merged"
            " FROM harness.app_v2_session WHERE session=$1)"
            " SELECT merged, harness._app_v2_valid_labels(merged), prior_labels <> merged FROM candidate",
            2, (Oid[]) {UUIDOID, JSONBOID}, (Datum[]) {session, labels}, NULL, false, 1, 3);
        result = session_row(0);
        if (!session_flag(result, 2))
            return r;
        labels = session_required(result, 1);
        labels_changed = session_flag(result, 3);
    }

    if (credential)
        session_select_plan(&pinned_credential_plan, "SELECT credential_id FROM harness.app_v2_credential"
            " WHERE (owner,credential_id)=($1,$2) FOR SHARE",
            2, (Oid[]) {UUIDOID, UUIDOID}, (Datum[]) {p->owner, credential}, NULL, false, 1, 1);
    else
        session_select_plan(&default_credential_plan, "SELECT credential_id FROM harness.app_v2_credential"
            " WHERE owner=$1 AND is_default FOR SHARE",
            1, (Oid[]) {UUIDOID}, (Datum[]) {p->owner}, NULL, false, 1, 1);
    if (!SPI_processed)
    {
        r.outcome = HARNESS_SESSION_UNAUTHENTICATED;
        return r;
    }
    credential = session_required(session_row(0), 1);

    /* Measure PostgreSQL's canonical JSON bytes, not the source prompt or
     * JSONB's binary size. In particular a control byte can escape to six. */
    session_select_plan(&context_item_plan, "WITH item AS MATERIALIZED (SELECT pg_catalog.jsonb_build_object("
        " 'type','message','role','user','content',pg_catalog.jsonb_build_array(pg_catalog.jsonb_build_object("
        " 'type','input_text','text',$1))) AS body) SELECT body, pg_catalog.octet_length(body::text) FROM item",
        1, (Oid[]) {TEXTOID}, (Datum[]) {p->prompt}, NULL, true, 1, 2);
    result = session_row(0);
    item = session_required(result, 1);
    bytes = DatumGetInt32(session_required(result, 2));
    if (bytes <= 0 || bytes > HARNESS_CONTEXT_BYTES - 2)
        return r;
    prompt_publish(p, &r, credential, trace, item, bytes, labels, labels_changed, defer_events);
    r.outcome = HARNESS_SESSION_OK;
    return r;
}

PG_FUNCTION_INFO_V1(harness_app_v2_prompt);
Datum
harness_app_v2_prompt(PG_FUNCTION_ARGS)
{
#define PROMPT_ARG(i) (PG_ARGISNULL(i) ? (Datum) 0 : PG_GETARG_DATUM(i))
    const struct PromptCommand p = {
        .owner = PROMPT_ARG(0), .workspace = PROMPT_ARG(1), .request = PROMPT_ARG(2), .digest = PROMPT_ARG(3),
        .session = PROMPT_ARG(4), .prompt = PROMPT_ARG(5), .labels = PROMPT_ARG(6), .credential = PROMPT_ARG(7),
        .binding_credential = PROMPT_ARG(8), .trace = PROMPT_ARG(9)
    };
#undef PROMPT_ARG
    MemoryContext caller = CurrentMemoryContext;
    TupleDesc desc;
    HeapTuple tuple;
    struct PromptResult r;
    Datum values[13] = {0};
    bool nulls[13];

    if (get_call_result_type(fcinfo, NULL, &desc) != TYPEFUNC_COMPOSITE || desc->natts != lengthof(values))
        session_bad_row("unexpected SQL Prompt result type");
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "RELMOOR Prompt could not connect SPI");
    r = prompt_admit(&p, false);
    memset(nulls, true, sizeof(nulls));
    values[0] = Int32GetDatum(r.outcome);    nulls[0] = false;
    values[1] = r.session;                  nulls[1] = !r.session;
    values[2] = Int64GetDatum(r.execution); nulls[2] = !r.execution;
    values[6] = BoolGetDatum(r.replayed);   nulls[6] = !r.replayed;
    values[7] = BoolGetDatum(true);         nulls[7] = r.outcome != HARNESS_SESSION_OK || r.replayed;
    values[10] = r.model;                   nulls[10] = !r.model;
    MemoryContextSwitchTo(caller);
    tuple = heap_form_tuple(desc, values, nulls);
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "RELMOOR Prompt could not finish SPI");
    PG_RETURN_DATUM(HeapTupleGetDatum(tuple));
}

struct CommandScratch {
    const struct HarnessBinding *binding;
    const struct HarnessSessionCommand *command;
    struct HarnessSessionReply reply;
    struct HarnessBeginBuffer *begin;
};

static void
command_tx(void *opaque)
{
    struct CommandScratch *s = opaque;
    const struct HarnessBinding *b = s->binding;
    const struct HarnessSessionCommand *c = s->command;
    struct HarnessSessionReply *r = &s->reply;
    struct Row result;
    struct Value model;
    size_t used = 0;

    if (!session_binding_lock(b, false))
    {
        r->outcome = HARNESS_SESSION_FORBIDDEN;
        return;
    }
    if (c->kind == HARNESS_SESSION_PROMPT)
    {
        struct { int32 header; char data[sizeof(c->semantic_sha256)]; } digest;
        struct PromptResult admitted;

        SET_VARSIZE(&digest, sizeof(digest));
        memcpy(digest.data, c->semantic_sha256, sizeof(digest.data));
        const struct PromptCommand p = {
            .owner = session_make_uuid_datum(b->owner), .workspace = session_make_uuid_datum(b->workspace),
            .request = session_make_uuid_datum(c->request_id), .digest = PointerGetDatum(&digest), .session = session_make_uuid_datum(c->session),
            .prompt = c->prompt.size ? session_text_arg(c->prompt) : 0, .labels = c->labels_json.size ? session_text_arg(c->labels_json) : 0,
            .credential = session_empty_id(c->credential_id) ? 0 : session_make_uuid_datum(c->credential_id),
            .binding_credential = session_empty_id(b->credential_id) ? 0 : session_make_uuid_datum(b->credential_id),
            .trace = c->has_trace_id ? session_make_uuid_datum(c->trace_id) : 0
        };
        admitted = prompt_admit(&p, true);
        r->outcome = admitted.outcome;
        if (admitted.outcome != HARNESS_SESSION_OK)
            return;
        memcpy(r->session, DatumGetUUIDP(admitted.session)->data, sizeof(r->session));
        memcpy(r->workspace, b->workspace, sizeof(r->workspace));
        r->execution = (uint64_t) admitted.execution;
        r->replayed = admitted.replayed;
        r->event_appended = !admitted.replayed;
        if (admitted.model)
        {
            model = (struct Value) {admitted.model, toast_raw_datum_size(admitted.model) - VARHDRSZ};
            if (model.length > HARNESS_MODEL_BYTES)
                session_bad_row("text or bytes exceed the row limit");
            session_copy_value(model, r->model, &used);
            r->model[used] = '\0';
        }
        if (!admitted.replayed && !session_try_begin_prompt(r->execution, s->begin, p.prompt))
            prompt_events(p.session, Int64GetDatum(admitted.execution), p.prompt);
        return;
    }
    if (c->kind == HARNESS_SESSION_ATTACH)
        result = session_position(b, c->session, c->after_sequence);
    else
    {
        Oid types[] = {INT4OID, UUIDOID, UUIDOID, UUIDOID, BYTEAOID, UUIDOID, INT8OID, TEXTOID,
            TEXTOID, TEXTOID, UUIDOID, UUIDOID, UUIDOID};
        char nulls[lengthof(types)];
        Datum args[lengthof(types)];
        struct { int32 header; char data[sizeof(c->semantic_sha256)]; } digest;

        memset(nulls, ' ', sizeof(nulls));
        SET_VARSIZE(&digest, sizeof(digest));
        memcpy(digest.data, c->semantic_sha256, sizeof(digest.data));
        args[0] = Int32GetDatum(c->kind);
        args[1] = session_make_uuid_datum(b->owner);
        args[2] = session_make_uuid_datum(b->workspace);
        args[3] = session_make_uuid_datum(c->request_id);
        args[4] = PointerGetDatum(&digest);
        args[5] = session_opt_uuid(c->session, &nulls[5]);
        args[6] = Int64GetDatum((int64) c->execution);
        args[7] = session_opt_text(c->model, &nulls[7]);
        args[8] = session_opt_text(c->prompt, &nulls[8]);
        args[9] = session_opt_text(c->labels_json, &nulls[9]);
        args[10] = session_opt_uuid(c->credential_id, &nulls[10]);
        args[11] = session_opt_uuid(b->credential_id, &nulls[11]);
        args[12] = c->has_trace_id ? session_make_uuid_datum(c->trace_id) : 0;
        if (!c->has_trace_id)
            nulls[12] = 'n';
        session_select_plan(&command_plan,
            "SELECT * FROM harness._app_v2_session_command($1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13)",
            lengthof(types), types, args, nulls, false, 1, 13);
        result = session_row(0);
    }
    r->outcome = session_get_outcome(result);
    if (r->outcome != HARNESS_SESSION_OK && r->outcome != HARNESS_SESSION_CURSOR_EXPIRED)
        return;
    if (!session_read_uuid_column(result, 2, r->session))
        session_bad_row("command did not return a session");
    (void) session_read_uuid_column(result, 13, r->parent_session);
    memcpy(r->workspace, b->workspace, sizeof(r->workspace));
    r->execution = session_u64(result, 3);
    r->latest_sequence = session_u64(result, 4);
    r->min_retained_sequence = session_u64(result, 5);
    r->archived = session_flag(result, 6);
    r->replayed = session_flag(result, 7);
    r->event_appended = session_flag(result, 8);
    r->cancel_provider = session_flag(result, 9);
    r->cancel_runner = session_flag(result, 10);
    r->after_sequence = c->kind == HARNESS_SESSION_ATTACH ? c->after_sequence : 0;
    model = session_bounded_column(result, 11, HARNESS_MODEL_BYTES);
    session_copy_value(model, r->model, &used);
    r->model[used] = '\0';
}

int
harness_session_command(const struct HarnessBinding *b, const struct HarnessSessionCommand *c,
                        struct HarnessSessionReply *reply, struct HarnessBeginBuffer *begin)
{
    struct CommandScratch scratch = {.binding = b, .command = c, .begin = begin};
    int status;
    if (begin)
        begin->intent = (struct HarnessBeginIntent) {0};

    if (!reply)
        return HARNESS_PG_ABORTED;
    if (!b || !c || c->kind < HARNESS_SESSION_OPEN || c->kind > HARNESS_SESSION_INTERRUPT ||
        (c->kind != HARNESS_SESSION_ATTACH && session_empty_id(c->request_id)) ||
        (c->kind != HARNESS_SESSION_OPEN && session_empty_id(c->session)) ||
        (c->kind == HARNESS_SESSION_INTERRUPT && c->execution == 0) ||
        c->execution > PG_INT64_MAX || c->after_sequence > PG_INT64_MAX ||
        !session_valid_text(c->model, HARNESS_MODEL_BYTES) || !session_valid_text(c->prompt, HARNESS_PROMPT_BYTES) ||
        !session_valid_text(c->labels_json, HARNESS_LABEL_JSON_BYTES))
    {
        *reply = (struct HarnessSessionReply) {.outcome = HARNESS_SESSION_INVALID};
        return HARNESS_PG_COMMITTED;
    }
    status = session_tx(command_tx, &scratch);
    if (status == HARNESS_PG_COMMITTED)
        *reply = scratch.reply;
    else if (begin)
        begin->intent = (struct HarnessBeginIntent) {0};
    return status;
}

struct AckScratch {
    const struct HarnessBinding *binding;
    const uint8_t *session;
    uint64_t sequence, sent;
    enum HarnessSessionOutcome outcome;
};

static void
ack_tx(void *opaque)
{
    static SPIPlanPtr ack_update_plan, ack_legacy_plan;
    struct AckScratch *s = opaque;
    const struct HarnessBinding *b = s->binding;
    Datum read_args[] = {session_make_uuid_datum(s->session), session_make_uuid_datum(b->owner), session_make_uuid_datum(b->workspace)};
    Oid upd_types[] = {UUIDOID, INT8OID};
    Datum upd_args[] = {read_args[0], Int64GetDatum((int64) s->sequence)};
    struct Row r;
    bool legacy_mode;
    uint64_t old_cursor, hi;

    if (!session_binding_lock(b, false))
    {
        s->outcome = HARNESS_SESSION_FORBIDDEN;
        return;
    }
    if (statement_execute(&ack_read_plan, read_args, NULL, false, 1) != SPI_OK_SELECT ||
            !SPI_tuptable || SPI_tuptable->tupdesc->natts != 3)
            session_bad_row("unexpected SPI result shape");
    if (!SPI_processed)
    {
        s->outcome = HARNESS_SESSION_FORBIDDEN;
        return;
    }
    r = session_row(0);
    legacy_mode = session_flag(r, 1);
    old_cursor = session_u64(r, 2);
    hi = session_u64(r, 3);
    if (s->sequence > hi)
    {
        s->outcome = HARNESS_SESSION_INVALID;
        return;
    }
    if (s->sequence <= old_cursor)
    {
        s->outcome = HARNESS_SESSION_OK;
        return;
    }
    set_config_option("synchronous_commit", harness_pg_group_commit_enabled() ? "off" : "on",
                      PGC_USERSET, PGC_S_SESSION, GUC_ACTION_LOCAL, true, 0, false);
    if (legacy_mode)
    {
        session_prepare(&ack_legacy_plan, "UPDATE harness.app_v2_session SET legacy_ack = $2 WHERE session = $1 AND legacy_ack < $2",
            lengthof(upd_types), upd_types);
        if (SPI_execute_plan(ack_legacy_plan, upd_args, NULL, false, 0) != SPI_OK_UPDATE)
            session_bad_row("unexpected legacy ack update");
    }
    else
    {
        session_prepare(&ack_update_plan, "UPDATE harness.app_session SET acknowledged = $2 WHERE id = $1 AND acknowledged < $2",
            lengthof(upd_types), upd_types);
        if (SPI_execute_plan(ack_update_plan, upd_args, NULL, false, 0) != SPI_OK_UPDATE)
            session_bad_row("unexpected session ack update");
    }
    s->outcome = HARNESS_SESSION_OK;
}

int
harness_session_ack(const struct HarnessBinding *b, const uint8_t session[16], uint64_t sequence,
                    uint64_t sent, enum HarnessSessionOutcome *outcome)
{
    struct AckScratch scratch = {b, session, sequence, sent, HARNESS_SESSION_OK};
    int status;

    if (!outcome)
        return HARNESS_PG_ABORTED;
    if (!b || session_empty_id(session) || sequence > sent || sent > PG_INT64_MAX)
    {
        *outcome = HARNESS_SESSION_INVALID;
        return HARNESS_PG_COMMITTED;
    }
    status = session_tx(ack_tx, &scratch);
    if (status == HARNESS_PG_COMMITTED)
        *outcome = scratch.outcome;
    return status;
}
