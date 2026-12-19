#include "pg/tool_internal.h"
#include "pg/session_internal.h"
#include "pg/statement.h"
#include "pg/tool_render.h"
#include "executor/executor.h"
#include "utils/fmgrprotos.h"
#include "utils/numeric.h"
#include "miscadmin.h"

/* The cursor preserves execution order without evaluating tool rows for
 * later executions on a full page. Each tool probe consumes the remaining budget. */
RETAINED_STATEMENT(candidate_executions, CURSOR_OPT_GENERIC_PLAN,
    "SELECT e.session,e.id,e.epoch,e.state='canceling', e.state IN ('waiting','doing'), "
    "e.state IN ('doing','canceling') "
    "FROM harness.app_execution e WHERE (e.v2_owner,e.v2_workspace)=($1,$2) "
    "AND e.id >= $3 AND e.v2 AND e.state IN ('waiting','doing','canceling') "
    "AND (SELECT NOT s.legacy FROM harness.app_v2_session s WHERE s.session=e.session) ORDER BY e.id",
    UUIDOID,UUIDOID,INT8OID);

RETAINED_STATEMENT(candidates_plan, CURSOR_OPT_GENERIC_PLAN,
    "SELECT t.ordinal,t.action,t.version,t.operation,t.attempt,t.generation,t.evidence_nonce "
    "FROM LATERAL (SELECT t.ordinal,t.action,t.operation,t.attempt,t.generation,t.evidence_nonce,"
    "(SELECT p.version::bigint FROM harness.app_primitive p WHERE p.primitive_id=t.primitive_id) AS version "
    "FROM harness.app_tool t WHERE t.execution=$9 AND t.epoch=$14 AND t.completion IS NULL "
    "AND t.ordinal > $13 ORDER BY t.ordinal OFFSET 0) t "
    "WHERE ($15 AND t.operation IS NULL AND EXISTS "
    "(SELECT FROM unnest($11,$12) a(action,version) WHERE (a.action,a.version)=(t.action,t.version))) OR "
    "($16 AND t.operation IS NOT NULL AND "
    "(SELECT " RECIPIENT_MATCH " FROM harness.app_v2_tool_grant g WHERE g.operation=t.operation)) "
    "ORDER BY t.ordinal LIMIT $10",
    RECIPIENT_TYPES, INT8OID, INT4OID, TEXTARRAYOID, INT8ARRAYOID, INT4OID, INT4OID, BOOLOID, BOOLOID);

/* The incoming address supplies both keys. An independent scope check and
 * a locked execution PK lookup share one snapshot and have no join order. */
RETAINED_STATEMENT(execution_plan, CURSOR_OPT_GENERIC_PLAN,
    "SELECT e.epoch,e.state IN ('doing','canceling'),e.state='canceling' "
    "FROM harness.app_execution e WHERE (e.id,e.session)=($4,$3) AND e.v2 "
    "AND (SELECT NOT s.legacy AND (s.owner,s.workspace)=($1,$2) FROM harness.app_v2_session s "
    "WHERE s.session=$3) FOR NO KEY UPDATE OF e",
    UUIDOID,UUIDOID,UUIDOID,INT8OID);

/* The operation is unique. Check the execution as an address field
 * rather than offering the planner an execution-wide tool index path. */
RETAINED_STATEMENT(grant_plan, CURSOR_OPT_GENERIC_PLAN,
    "SELECT t.action,(SELECT p.version::bigint FROM harness.app_primitive p WHERE p.primitive_id=t.primitive_id),"
    "t.arguments_sha256,t.snapshot_sha256,t.epoch,t.received,t.completion IS NOT NULL,"
    "t.last_chunk,t.output_bytes,t.reconciliation_requested "
    "FROM harness.app_tool t WHERE t.operation=$11 AND t.execution IS NOT DISTINCT FROM $10 "
    "AND (t.attempt,t.generation,t.evidence_nonce)=($12,$13,$14) AND t.offered "
    "AND (SELECT " RECIPIENT_MATCH " AND (g.session,g.attempt,g.generation,g.nonce)=($9,$12,$13,$14) "
    "FROM harness.app_v2_tool_grant g WHERE g.operation=$11) FOR NO KEY UPDATE OF t",
    RECIPIENT_TYPES,UUIDOID,INT8OID,INT8OID,INT8OID,INT8OID,BYTEAOID);

RETAINED_STATEMENT(authority_plan, CURSOR_OPT_GENERIC_PLAN,
    "SELECT true FROM harness.operation o WHERE (o.run,o.id,o.generation,o.worker)=($1,$2,$4,$5) "
    "AND (SELECT (a.generation,a.worker)=($4,$5) FROM harness.attempt a WHERE (a.operation,a.id)=($2,$3)) "
    "AND o.recipient='app-external-runner' "
    "AND (($6 AND o.obligation='discharged') OR (NOT $6 AND o.obligation='open')) FOR NO KEY UPDATE OF o",
    INT8OID,INT8OID,INT8OID,INT8OID,OIDOID,BOOLOID);

static SPIPlanPtr reconcile_plan, receipt_plan, batch_plan, report_plan, chunks_plan;
static bool unusable;

void
run_plan(SPIPlanPtr *saved, const char *sql, unsigned n, Oid *types,
         Datum *args, const char *nulls, long rows, int expected)
{
    if (!*saved) {
        SPIPlanPtr plan = SPI_prepare(sql, n, types);
        if (!plan || SPI_keepplan(plan) != 0)
            elog(ERROR, "RELMOOR tool could not prepare SPI plan");
        *saved = plan;
    }
    if (SPI_execute_plan(*saved, args, nulls, false, rows) != expected)
        elog(ERROR, "RELMOOR tool unexpected SPI result");
}

void
select_plan(SPIPlanPtr *saved, const char *sql, unsigned n, Oid *types,
            Datum *args, const char *nulls, long rows)
{
    run_plan(saved, sql, n, types, args, nulls, rows, SPI_OK_SELECT);
}

void
write_one(SPIPlanPtr *saved, const char *sql, unsigned n, Oid *types,
          Datum *args, const char *nulls, int expected)
{
    run_plan(saved, sql, n, types, args, nulls, 0, expected);
    if (SPI_processed != 1)
        elog(ERROR, "RELMOOR tool expected one affected row");
}

Datum
field(HeapTuple row, TupleDesc desc, unsigned column)
{
    bool isnull;
    Datum value = SPI_getbinval(row, desc, column, &isnull);
    if (isnull)
        elog(ERROR, "RELMOOR tool unexpected null field %u", column);
    return value;
}

HeapTuple
one_row(void)
{
    if (SPI_processed != 1)
        elog(ERROR, "RELMOOR tool expected one SPI row");
    return SPI_tuptable->vals[0];
}

static enum HarnessToolResult
result_row(void)
{
    int32_t result = DatumGetInt32(field(one_row(), SPI_tuptable->tupdesc, 1));
    SPI_freetuptable(SPI_tuptable);
    if (result < HARNESS_TOOL_OK || result > HARNESS_TOOL_INVALID)
        elog(ERROR, "RELMOOR tool unknown SQL result");
    return result;
}

size_t
copy_value(Datum value, void *out, size_t minimum, size_t capacity)
{
    struct varlena *data = PG_DETOAST_DATUM_PACKED(value);
    size_t size = VARSIZE_ANY_EXHDR(data);
    if (size < minimum || size > capacity)
        elog(ERROR, "RELMOOR tool durable payload is out of bounds");
    memcpy(out, VARDATA_ANY(data), size);
    if ((Pointer) data != DatumGetPointer(value))
        pfree(data);
    return size;
}

void
read_primitive(HeapTuple row, TupleDesc desc, unsigned first, struct HarnessToolPrimitive *out)
{
    size_t n = copy_value(field(row, desc, first), out->action, 1, sizeof(out->action) - 1);
    int64_t version = DatumGetInt64(field(row, desc, first + 1));
    if (version <= 0 || version > UINT32_MAX)
        elog(ERROR, "RELMOOR invalid durable primitive version");
    out->action[n] = '\0';
    out->version = version;
}

Datum
bind_uuid(pg_uuid_t *uuid, const uint8_t bytes[16])
{
    memcpy(uuid->data, bytes, 16);
    return UUIDPGetDatum(uuid);
}

Datum
bind_bytes(const void *bytes, size_t size)
{
    bytea *out = palloc(VARHDRSZ + size);
    SET_VARSIZE(out, VARHDRSZ + size);
    memcpy(VARDATA(out), bytes, size);
    return PointerGetDatum(out);
}

void
recipient(const struct HarnessBinding *binding, pg_uuid_t uuid[5], Datum *args)
{
    args[0] = bind_uuid(uuid, binding->owner);
    args[1] = bind_uuid(uuid + 1, binding->workspace);
    args[2] = bind_uuid(uuid + 2, binding->binding_id);
    args[3] = Int64GetDatum(binding->binding_version);
    args[4] = bind_uuid(uuid + 3, binding->runner_id);
    args[5] = Int64GetDatum(binding->runner_incarnation);
    args[6] = bind_uuid(uuid + 4, binding->observer_id);
    args[7] = Int64GetDatum(binding->observer_key_version);
}

static bool
valid_id(uint64_t id)
{
    return id && id <= PG_INT64_MAX;
}

static bool
valid_primitive(const struct HarnessToolPrimitive *p)
{
    if (!p->version || !p->action[0]) return false;
    for (size_t i = 0; i < sizeof(p->action); ++i) {
        unsigned char c = p->action[i];
        if (!c) return true;
        if (c >= 128) return false;
    }
    return false;
}

static bool
valid_primitives(const struct HarnessToolPrimitive *primitives, size_t n)
{
    if (n > 64 || (n && !primitives)) return false;
    for (size_t i = 0; i < n; ++i)
        if (!valid_primitive(&primitives[i])) return false;
    return true;
}

static bool
valid_ref(const struct HarnessToolRef *ref)
{
    return ref && valid_id(ref->execution) && valid_id(ref->operation) && valid_id(ref->attempt) && valid_id(ref->generation);
}

static enum HarnessToolResult
transaction(enum HarnessToolResult (*execute)(struct Work *), struct Work *work, bool write)
{
    MemoryContext caller = CurrentMemoryContext;
    volatile enum HarnessToolResult result = HARNESS_TOOL_ABORTED;

    if (unusable) return HARNESS_TOOL_UNUSABLE;
    if (harness_pg_stopping()) return HARNESS_TOOL_ABORTED;
    if (!work->binding || !(work->binding->role_mask & HARNESS_ROLE_RUNNER)) return HARNESS_TOOL_FORBIDDEN;
    PG_TRY();
    {
        StartTransactionCommand();
        if (write)
            set_config_option("synchronous_commit", "on", PGC_USERSET, PGC_S_SESSION,
                              GUC_ACTION_LOCAL, true, 0, false);
        PushActiveSnapshot(GetTransactionSnapshot());
        if (SPI_connect() != SPI_OK_CONNECT)
            elog(ERROR, "RELMOOR tool could not connect SPI");
        result = execute(work);
        if (SPI_finish() != SPI_OK_FINISH)
            elog(ERROR, "RELMOOR tool could not finish SPI");
        PopActiveSnapshot();
        harness_pg_commit_worker_transaction();
    }
    PG_CATCH();
    {
        int sqlstate = geterrcode();
        MemoryContextSwitchTo(caller);
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
        ErrorData *diagnostic = CopyErrorData();
#endif
        FlushErrorState();
        result = HARNESS_TOOL_ABORTED;
        PG_TRY();
        {
            AbortCurrentTransaction();
            elog(LOG, "RELMOOR tool SPI transaction failed [%s]", unpack_sql_state(sqlstate));
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
            elog(LOG, "RELMOOR fixture tool diagnostic: %s", diagnostic->message);
            FreeErrorData(diagnostic);
#endif
        }
        PG_CATCH();
        {
            MemoryContextSwitchTo(caller);
            FlushErrorState();
            unusable = true;
            result = HARNESS_TOOL_UNUSABLE;
        }
        PG_END_TRY();
    }
    PG_END_TRY();
    MemoryContextSwitchTo(caller);
    return result;
}

static enum HarnessToolResult
execute_candidates(struct Work *w)
{
    Datum args[lengthof(candidates_plan_types)], actions[64], versions[64];
    pg_uuid_t uuids[5];
    TupleDesc desc;
    if (!harness_binding_lock(w->binding, HARNESS_ROLE_RUNNER, NULL, 0)) return HARNESS_TOOL_FORBIDDEN;
    recipient(w->binding, uuids, args);
    args[8] = Int64GetDatum(w->after);
    args[9] = Int32GetDatum(w->capacity);
    for (size_t i = 0; i < w->primitive_count; ++i) {
        actions[i] = CStringGetTextDatum(w->primitives[i].action);
        versions[i] = Int64GetDatum(w->primitives[i].version);
    }
    args[10] = PointerGetDatum(construct_array(actions, w->primitive_count, TEXTOID, -1, false, 'i'));
    args[11] = PointerGetDatum(construct_array_builtin(versions, w->primitive_count, INT8OID));
    Datum scope[] = {args[0], args[1], args[8]};
    PushActiveSnapshot(GetTransactionSnapshot());
    Portal executions = SPI_cursor_open(NULL, statement_plan(&candidate_executions), scope, NULL, true);
    if (!executions)
        elog(ERROR, "RELMOOR could not open candidate execution scan");
    w->rows = 0;
    while (w->rows < w->capacity) {
        pg_uuid_t session;
        SPI_cursor_fetch(executions, true, 1);
        if (!SPI_processed) {
            SPI_freetuptable(SPI_tuptable);
            break;
        }
        HeapTuple execution = one_row();
        desc = SPI_tuptable->tupdesc;
        memcpy(session.data, DatumGetUUIDP(field(execution, desc, 1))->data, sizeof(session.data));
        args[8] = field(execution, desc, 2);
        args[9] = Int32GetDatum(w->capacity - w->rows);
        args[12] = Int32GetDatum(DatumGetInt64(args[8]) == (int64) w->after ? w->after_ordinal : 0);
        args[13] = field(execution, desc, 3);
        args[14] = field(execution, desc, 5);
        args[15] = field(execution, desc, 6);
        bool cancel = DatumGetBool(field(execution, desc, 4));
        SPI_freetuptable(SPI_tuptable);
        if (statement_execute(&candidates_plan, args, NULL, true, DatumGetInt32(args[9])) != SPI_OK_SELECT)
            elog(ERROR, "RELMOOR could not read candidates");
        desc = SPI_tuptable->tupdesc;
        for (uint64 i = 0; i < SPI_processed; ++i) {
            HeapTuple row = SPI_tuptable->vals[i];
            struct HarnessToolCandidate *c = &w->page[w->rows++];
            bool null_operation;
            Datum op = SPI_getbinval(row, desc, 4, &null_operation);
            *c = (struct HarnessToolCandidate) {0};
            memcpy(c->ref.session, session.data, sizeof(session.data));
            c->ref.execution = DatumGetInt64(args[8]);
            c->epoch = DatumGetInt32(args[13]);
            c->ordinal = DatumGetInt32(field(row, desc, 1));
            read_primitive(row, desc, 2, &c->primitive);
            if (!null_operation) {
                c->ref.operation = DatumGetInt64(op);
                c->ref.attempt = DatumGetInt64(field(row, desc, 5));
                c->ref.generation = DatumGetInt64(field(row, desc, 6));
                copy_value(field(row, desc, 7), c->ref.nonce, 16, 16);
            }
            c->cancel_requested = cancel;
        }
        SPI_freetuptable(SPI_tuptable);
    }
    SPI_cursor_close(executions);
    PopActiveSnapshot();
    return HARNESS_TOOL_OK;
}

void
copy_recipient(struct HarnessToolGrant *out, const struct HarnessBinding *binding)
{
    memcpy(out->owner, binding->owner, 16);
    memcpy(out->workspace, binding->workspace, 16);
    memcpy(out->binding_id, binding->binding_id, 16);
    memcpy(out->runner_id, binding->runner_id, 16);
    memcpy(out->observer_id, binding->observer_id, 16);
    out->binding_version = binding->binding_version;
    out->runner_incarnation = binding->runner_incarnation;
    out->observer_key_version = binding->observer_key_version;
}

void
append_tool_status(Datum session, Datum execution, enum HarnessExecutionPhase phase, Datum detail)
{
    static SPIPlanPtr plan;
    Oid types[] = {UUIDOID,INT8OID,INT4OID,TEXTOID};
    Datum args[] = {session, execution, Int32GetDatum((int32) phase), detail};
    select_plan(&plan, "SELECT harness._app_v2_append_status($1,$2,$3,$4)", lengthof(types), types, args, NULL, 1);
    SPI_freetuptable(SPI_tuptable);
}

void
lock_workspace_domain(Datum workspace)
{
    static SPIPlanPtr plan;
    Oid type = UUIDOID;
    select_plan(&plan,
        "SELECT pg_catalog.pg_advisory_xact_lock_shared(4859972357858807::bigint), "
        "harness._app_v2_workspace_lock($1)", 1, &type, &workspace, NULL, 1);
    SPI_freetuptable(SPI_tuptable);
}

bool
primitive_allowed(const struct HarnessToolPrimitive *primitives, size_t count,
                  const struct HarnessToolPrimitive *wanted)
{
    for (size_t i = 0; i < count; ++i)
        if (primitives[i].version == wanted->version && strcmp(primitives[i].action, wanted->action) == 0)
            return true;
    return false;
}

static enum HarnessToolResult
lock_grant(const struct Work *w, struct LockedGrant *g)
{
    Datum args[lengthof(grant_plan_types)], ex_args[lengthof(execution_plan_types)], authority[lengthof(authority_plan_types)];
    pg_uuid_t uuids[5], session;
    HeapTuple row;
    TupleDesc desc;
    Datum snapshot;
    bool null_snapshot, current_epoch, live_state, held;
    int32_t epoch;
    const struct HarnessToolRef *ref = w->ref;
    if (!harness_binding_lock(w->binding, HARNESS_ROLE_RUNNER, NULL, 0)) return HARNESS_TOOL_FORBIDDEN;
    recipient(w->binding, uuids, args);
    args[8] = bind_uuid(&session, ref->session);
    args[9] = Int64GetDatum(ref->execution);
    args[10] = Int64GetDatum(ref->operation);
    args[11] = Int64GetDatum(ref->attempt);
    args[12] = Int64GetDatum(ref->generation);
    args[13] = bind_bytes(ref->nonce, sizeof(ref->nonce));
    ex_args[0] = args[0]; ex_args[1] = args[1]; ex_args[2] = args[8]; ex_args[3] = args[9];
    statement_run(&execution_plan, ex_args, NULL, 1, SPI_OK_SELECT);
    if (!SPI_processed) {
        SPI_freetuptable(SPI_tuptable);
        return HARNESS_TOOL_FORBIDDEN;
    }
    row = one_row(); desc = SPI_tuptable->tupdesc;
    epoch = DatumGetInt32(field(row, desc, 1));
    live_state = DatumGetBool(field(row, desc, 2));
    g->cancel = DatumGetBool(field(row, desc, 3));
    SPI_freetuptable(SPI_tuptable);

    statement_run(&grant_plan, args, NULL, 1, SPI_OK_SELECT);
    if (!SPI_processed) {
        SPI_freetuptable(SPI_tuptable);
        return HARNESS_TOOL_FORBIDDEN;
    }
    row = one_row(); desc = SPI_tuptable->tupdesc;
    read_primitive(row, desc, 1, &g->primitive);
    copy_value(field(row, desc, 3), g->digest, 32, 32);
    snapshot = SPI_getbinval(row, desc, 4, &null_snapshot);
    g->has_snapshot = !null_snapshot;
    if (!null_snapshot) copy_value(snapshot, g->snapshot, 32, 32);
    current_epoch = DatumGetInt32(field(row, desc, 5)) == epoch;
    g->received = DatumGetBool(field(row, desc, 6));
    g->settled = DatumGetBool(field(row, desc, 7));
    g->last_chunk = DatumGetInt32(field(row, desc, 8));
    g->output_bytes = DatumGetInt32(field(row, desc, 9));
    g->reconciling = DatumGetBool(field(row, desc, 10));
    SPI_freetuptable(SPI_tuptable);
    if (!harness_binding_primitive_locked(w->binding, g->primitive.action, g->primitive.version))
        return HARNESS_TOOL_FORBIDDEN;
    if (!g->settled && (!current_epoch || !live_state)) return HARNESS_TOOL_STALE;
    authority[0] = args[9]; authority[1] = args[10]; authority[2] = args[11]; authority[3] = args[12];
    authority[4] = ObjectIdGetDatum(harness_app_principal_oid(HARNESS_APP_WORKER));
    authority[5] = BoolGetDatum(g->settled);
    statement_run(&authority_plan, authority, NULL, 1, SPI_OK_SELECT);
    held = SPI_processed != 0;
    SPI_freetuptable(SPI_tuptable);
    return held ? HARNESS_TOOL_OK : HARNESS_TOOL_STALE;
}

static enum HarnessToolResult
execute_reconcile(struct Work *w)
{
    struct LockedGrant g;
    enum HarnessToolResult result = lock_grant(w, &g);
    if (result != HARNESS_TOOL_OK) return result;
    if (g.settled) return HARNESS_TOOL_STALE;
    session_invalidate(w->ref->session);
    if (!g.reconciling && !g.cancel) {
        Oid types[] = {INT8OID,UUIDOID,INT8OID};
        pg_uuid_t session;
        Datum args[] = {Int64GetDatum(w->ref->operation), bind_uuid(&session, w->ref->session),
                        Int64GetDatum(w->ref->execution)};
        select_plan(&reconcile_plan, "WITH parked AS (UPDATE harness.app_tool SET reconciliation_requested=true "
            "WHERE operation=$1 RETURNING operation) SELECT harness._app_v2_append_status($2,$3,5,"
            "'Requesting the existing runner journal without authorizing another effect.') FROM parked",
            lengthof(types), types, args, NULL, 1);
        (void) one_row();
        SPI_freetuptable(SPI_tuptable);
    }
    w->grant->ref = *w->ref;
    w->grant->primitive = g.primitive;
    w->grant->cancel_requested = g.cancel;
    w->grant->arguments_size = 0;
    copy_recipient(w->grant, w->binding);
    w->grant->has_snapshot = g.has_snapshot;
    memcpy(w->grant->arguments_sha256, g.digest, 32);
    if (g.has_snapshot) memcpy(w->grant->snapshot_sha256, g.snapshot, 32);
    return HARNESS_TOOL_RECONCILE;
}

/* Build the packed arguments once without allocating one bytea per chunk. */
void
chunk_arrays(const struct Work *w, Datum args[2], size_t *added_bytes)
{
    Datum channels[HARNESS_TOOL_BATCH_MAX];
    Size size = ARR_OVERHEAD_NONULLS(1);
    *added_bytes = 0;
    for (size_t i = 0; i < w->chunk_count; ++i) {
        size += INTALIGN(VARHDRSZ + w->chunks[i].size);
        *added_bytes += w->chunks[i].size;
    }
    ArrayType *array = palloc(size);
    SET_VARSIZE(array, size);
    ARR_NDIM(array) = 1;
    array->dataoffset = 0;
    ARR_ELEMTYPE(array) = BYTEAOID;
    ARR_DIMS(array)[0] = w->chunk_count;
    ARR_LBOUND(array)[0] = 1;
    char *next = ARR_DATA_PTR(array);
    for (size_t i = 0; i < w->chunk_count; ++i) {
        const struct HarnessToolChunk *c = &w->chunks[i];
        const Size bytes = VARHDRSZ + c->size;
        SET_VARSIZE(next, bytes);
        memcpy(VARDATA(next), c->data, c->size);
        memset(next + bytes, 0, INTALIGN(bytes) - bytes);
        next += INTALIGN(bytes);
        channels[i] = Int32GetDatum(c->channel);
    }
    args[0] = PointerGetDatum(construct_array_builtin(channels, w->chunk_count, INT4OID));
    args[1] = PointerGetDatum(array);
}

static enum HarnessToolResult
apply_chunks(const struct Work *w, const struct LockedGrant *grant)
{
    static SPIPlanPtr fast_chunks_plan;
    Oid types[] = {INT8OID,INT4OID,INT4ARRAYOID,BYTEAARRAYOID};
    Datum args[lengthof(types)];
    size_t added_bytes;
    chunk_arrays(w, &args[2], &added_bytes);
    /* Fast path for fresh contiguous chunks on an open grant: one prepared CTE,
     * skipping PL/pgSQL, app_tool/grant re-lookup, and LEFT JOIN app_tool_chunk. */
    if (!grant->settled && w->chunks[0].sequence == (uint32_t) grant->last_chunk + 1) {
        Oid fast_types[] = {UUIDOID,INT8OID,INT8OID,INT4OID,INT4OID,INT4ARRAYOID,BYTEAARRAYOID,INT4OID};
        pg_uuid_t session;
        Datum fast_args[lengthof(fast_types)];
        if ((size_t) grant->last_chunk + w->chunk_count > HARNESS_TOOL_CHUNK_LIMIT ||
            (size_t) grant->output_bytes + added_bytes > HARNESS_TOOL_OUTPUT_MAX)
            return HARNESS_TOOL_INVALID;
        fast_args[0] = bind_uuid(&session, w->ref->session);
        fast_args[1] = Int64GetDatum(w->ref->execution);
        fast_args[2] = Int64GetDatum(w->ref->operation);
        fast_args[3] = Int32GetDatum((int32_t) w->chunk_count);
        fast_args[4] = Int32GetDatum((int32_t) w->chunks[0].sequence);
        fast_args[5] = args[2];
        fast_args[6] = args[3];
        fast_args[7] = Int32GetDatum((int32_t) added_bytes);
        run_plan(&fast_chunks_plan,
            "WITH seq AS MATERIALIZED ("
            "  UPDATE harness.app_session AS s SET latest = latest + $4 "
            "  WHERE s.id = $1 AND EXISTS (SELECT FROM harness.app_v2_session v WHERE v.session = s.id AND NOT v.legacy) "
            "  RETURNING latest AS hi"
            "), written_chunks AS ("
            "  INSERT INTO harness.app_tool_chunk(operation, sequence, channel, data) "
            "  SELECT $3, $5 + b.ord::integer - 1, b.channel, b.data "
            "  FROM unnest($6, $7) WITH ORDINALITY AS b(channel, data, ord) ORDER BY b.ord "
            "  RETURNING sequence, channel"
            "), written_events AS ("
            "  INSERT INTO harness.app_event(session, sequence, execution, kind, created_at, operation, chunk_sequence, channel) "
            "  SELECT $1, seq.hi - ($5 + $4 - 1 - c.sequence), $2, 'tool_output', "
            "         pg_catalog.clock_timestamp(), $3, c.sequence, c.channel "
            "  FROM written_chunks c CROSS JOIN seq ORDER BY c.sequence "
            "  RETURNING sequence, created_at"
            "), upd_session AS ("
            "  UPDATE harness.app_v2_session v SET updated_at = e.created_at, "
            "         summary_revision = harness._app_v2_queue_summary(v.session) "
            "  FROM written_events e CROSS JOIN seq "
            "  WHERE v.session = $1 AND NOT v.legacy AND e.sequence = seq.hi "
            "  RETURNING 1"
            ") "
            "UPDATE harness.app_tool t SET last_chunk = $5 + $4 - 1, output_bytes = t.output_bytes + $8 "
            "FROM upd_session WHERE t.operation = $3",
            lengthof(fast_types), fast_types, fast_args, NULL, 0, SPI_OK_UPDATE);
        if (SPI_processed != 1)
            elog(ERROR, "RELMOOR fast chunk write did not update tool");
        return HARNESS_TOOL_OK;
    }
    args[0] = Int64GetDatum(w->ref->operation);
    args[1] = Int32GetDatum(w->chunks[0].sequence);
    select_plan(&batch_plan, "SELECT harness._app_v2_write_chunks($1,$2,$3,$4)",
                lengthof(types), types, args, NULL, 1);
    return result_row();
}

/* Marshal the exact typed report and compare it with the durable report before
 * doing expensive proof/output work. This never replays a digest alone. */
static SPITupleTable *
report(const struct Work *w)
{
    const struct HarnessToolCompletion *c = w->completion;
    Oid types[] = {INT8OID,INT4OID,INT4OID,INT4OID,INT8OID,BOOLOID,TEXTOID,BYTEAOID,BYTEAOID,BYTEAOID};
    Datum args[lengthof(types)] = {Int64GetDatum(w->ref->operation), Int32GetDatum(c->outcome),
        Int32GetDatum(c->final_sequence), Int32GetDatum(c->exit_code), Int64GetDatum(c->signal),
        BoolGetDatum(c->truncated), PointerGetDatum(cstring_to_text_with_len(c->detail ? c->detail : "", c->detail_size)),
        bind_bytes(c->request_id, 16)};
    char nulls[] = "          ";
    if (!c->has_exit_code) nulls[3] = 'n';
    if (!c->has_signal) nulls[4] = 'n';
    if (c->signed_proof) {
        args[8] = bind_bytes(c->chunk_sha256, 32);
        args[9] = bind_bytes(c->signature, 64);
    } else nulls[8] = nulls[9] = 'n';
    select_plan(&report_plan, "SELECT CASE WHEN t.completion IS NOT NULL THEN "
        "CASE WHEN r.proof IS NOT NULL AND t.completion=r.disposition AND t.joined_evidence=r.proof THEN 5 "
        "WHEN r.proof IS NULL AND t.runner_report=r.unverified THEN 7 ELSE 12 END "
        "WHEN r.proof IS NULL AND t.runner_report IS NOT NULL THEN "
        "CASE WHEN t.runner_report=r.unverified THEN 7 ELSE 12 END ELSE 0 END, "
        "CASE WHEN r.proof IS NULL THEN r.unverified ELSE r.disposition END,r.proof,t.call_id "
        "FROM harness.app_tool t CROSS JOIN LATERAL (SELECT d.doc AS disposition, "
        "d.doc || jsonb_build_object('request_id',encode($8,'hex')) AS unverified, "
        "CASE WHEN $9 IS NOT NULL THEN jsonb_build_object('request_id',encode($8,'hex'),"
        "'digest',encode($9,'hex'),'signature',encode($10,'hex')) END AS proof "
        "FROM (SELECT jsonb_build_object('outcome',$2,'final_sequence',$3,'exit_code',$4,"
        "'signal',$5,'truncated',$6,'detail',$7) AS doc) d) r WHERE t.operation=$1",
        lengthof(types), types, args, nulls, 1);
    (void) one_row();
    return SPI_tuptable;
}

static void
be32(uint8_t *dest, uint32_t n)
{
    dest[0] = n >> 24; dest[1] = n >> 16; dest[2] = n >> 8; dest[3] = n;
}

/* Hash the durable prefix followed by the proposed suffix, using the same
 * spans for provider-context rendering. All-inline output needs no SPI read. */
static bool
hash_output(uint64_t operation, const struct LockedGrant *grant,
            const struct HarnessToolChunk *suffix, size_t suffix_count,
            const uint8_t expected[32], struct HarnessRenderSpan *spans, SPITupleTable **kept)
{
    const size_t prefix_count = (size_t) grant->last_chunk - suffix_count;
    SPITupleTable *rows = NULL;
    volatile bool valid = false;

    if (prefix_count || !suffix_count) {
        Oid type = INT8OID;
        Datum op = Int64GetDatum(operation);
        select_plan(&chunks_plan, "SELECT sequence,channel,data FROM harness.app_tool_chunk "
            "WHERE operation=$1 ORDER BY sequence", 1, &type, &op, NULL, HARNESS_TOOL_CHUNK_LIMIT + 1);
        rows = SPI_tuptable;
        if (SPI_processed != prefix_count) {
            SPI_freetuptable(rows);
            return false;
        }
    }
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    if (!ctx) elog(ERROR, "RELMOOR tool could not allocate digest context");
    PG_TRY();
    {
        uint8_t encoded[12], digest[32];
        unsigned digest_size;
        size_t total = 0;
        bool good = EVP_DigestInit_ex(ctx, EVP_sha256(), NULL) == 1;
        for (size_t i = 0; good && i < (size_t) grant->last_chunk; ++i) {
            struct HarnessToolChunk c;
            Datum value = 0;
            bytea *bytes = NULL;
            if (i < prefix_count) {
                HeapTuple row = rows->vals[i];
                TupleDesc desc = rows->tupdesc;
                value = field(row, desc, 3);
                bytes = DatumGetByteaPP(value);
                c = (struct HarnessToolChunk) {
                    .sequence = DatumGetInt32(field(row, desc, 1)),
                    .channel = DatumGetInt32(field(row, desc, 2)),
                    .data = (const unsigned char *) VARDATA_ANY(bytes), .size = VARSIZE_ANY_EXHDR(bytes)
                };
            } else {
                c = suffix[i - prefix_count];
            }
            if (c.sequence != i + 1 || c.channel < 1 || c.channel > 2 || !c.size ||
                c.size > (size_t) grant->output_bytes - total) {
                good = false;
            } else {
                be32(encoded, c.sequence); be32(encoded + 4, c.channel); be32(encoded + 8, (uint32_t) c.size);
                good = EVP_DigestUpdate(ctx, encoded, sizeof(encoded)) == 1 &&
                       EVP_DigestUpdate(ctx, c.data, c.size) == 1;
                if (spans)
                    spans[i] = (struct HarnessRenderSpan) {c.data, c.size, c.channel};
                total += c.size;
            }
            if (!spans && bytes && (Pointer) bytes != DatumGetPointer(value)) pfree(bytes);
        }
        valid = good && total == (size_t) grant->output_bytes &&
            EVP_DigestFinal_ex(ctx, digest, &digest_size) == 1 && digest_size == sizeof(digest) &&
            memcmp(digest, expected, sizeof(digest)) == 0;
    }
    PG_FINALLY();
    {
        EVP_MD_CTX_free(ctx);
    }
    PG_END_TRY();
    if (spans)
        *kept = rows;
    else if (rows)
        SPI_freetuptable(rows);
    return valid;
}

static enum HarnessToolResult
complete_locked(const struct Work *w, const struct LockedGrant *grant, bool inline_chunks, bool fused)
{
    SPITupleTable *reported;
    struct ToolReport terminal = {0};
    SPITupleTable *chunks = NULL;
    const struct HarnessToolCompletion *c = w->completion;
    enum HarnessToolResult result;
    bool absent;
    if (!grant->received) return HARNESS_TOOL_CONFLICT;
    if (!pg_verify_mbstr(PG_UTF8, c->detail ? c->detail : "", c->detail_size, true)) return HARNESS_TOOL_INVALID;

    reported = report(w);
    result = DatumGetInt32(field(reported->vals[0], reported->tupdesc, 1));
    if (result != HARNESS_TOOL_OK) goto done;
    if ((uint32_t) grant->last_chunk != c->final_sequence) {
        result = HARNESS_TOOL_CONFLICT;
        goto done;
    }
    terminal.completion = field(reported->vals[0], reported->tupdesc, 2);
    terminal.call = field(reported->vals[0], reported->tupdesc, 4);
    terminal.proof = SPI_getbinval(reported->vals[0], reported->tupdesc, 3, &absent);
    if (absent) {
        terminal.proof = 0;
    } else {
        if (!grant->cancel) {
            terminal.span_count = grant->last_chunk;
            terminal.spans = palloc_array(struct HarnessRenderSpan, Max(terminal.span_count, 1));
        }
        if (!harness_tool_verify(w->binding, w->ref, &grant->primitive, &grant->digest,
                grant->has_snapshot ? &grant->snapshot : NULL, c) ||
            !hash_output(w->ref->operation, grant, w->chunks, inline_chunks ? w->chunk_count : 0,
                         c->chunk_sha256, terminal.spans, &chunks)) {
            result = HARNESS_TOOL_INVALID;
            goto done;
        }
        terminal.digest = bind_bytes(c->chunk_sha256, 32);
    }
    result = finish_tool(w->ref, grant, &terminal, c->signed_proof ? w->begin : NULL, fused ? w : NULL);
done:
    if (chunks)
        SPI_freetuptable(chunks);
    SPI_freetuptable(reported);
    return result;
}

static enum HarnessToolResult
execute_ingest(struct Work *w)
{
    struct LockedGrant grant;
    enum HarnessToolResult result = lock_grant(w, &grant);
    if (result != HARNESS_TOOL_OK) return result;
    session_invalidate(w->ref->session);
    if (!grant.settled && w->completion && w->completion->signed_proof &&
        (grant.received || w->receipt) &&
        (!w->chunk_count || w->chunks[0].sequence == (uint32_t) grant.last_chunk + 1)) {
        struct LockedGrant prospective = grant;
        prospective.received = true;
        prospective.last_chunk += (int32_t) w->chunk_count;
        for (size_t i = 0; i < w->chunk_count; ++i)
            prospective.output_bytes += (int32_t) w->chunks[i].size;
        if (prospective.last_chunk <= HARNESS_TOOL_CHUNK_LIMIT &&
            prospective.output_bytes <= HARNESS_TOOL_OUTPUT_MAX &&
            complete_locked(w, &prospective, true, true) == HARNESS_TOOL_SETTLED)
            return HARNESS_TOOL_SETTLED;
        /* A rejected completion must still permit valid receipt/chunk writes. */
    }
    if (w->receipt) {
        if (!grant.received) {
            if (grant.settled) return HARNESS_TOOL_STALE;
            Oid type = INT8OID;
            Datum operation = Int64GetDatum(w->ref->operation);
            write_one(&receipt_plan, "UPDATE harness.app_tool SET received=true WHERE operation=$1",
                      1, &type, &operation, NULL, SPI_OK_UPDATE);
            grant.received = true;
        } else if (!w->chunk_count && !w->completion) {
            return HARNESS_TOOL_DUPLICATE;
        }
    }
    if (w->chunk_count) {
        if (!grant.received) return HARNESS_TOOL_CONFLICT;
        result = apply_chunks(w, &grant);
        if (result != HARNESS_TOOL_OK && result != HARNESS_TOOL_DUPLICATE)
            return result;
        if (result == HARNESS_TOOL_OK) {
            uint32_t first = w->chunks[0].sequence;
            size_t retry = grant.last_chunk >= (int32_t) first ?
                Min(w->chunk_count, (size_t) (grant.last_chunk - (int32_t) first + 1)) : 0;
            for (size_t i = retry; i < w->chunk_count; ++i)
                grant.output_bytes += (int32_t) w->chunks[i].size;
            grant.last_chunk = (int32_t) (first + w->chunk_count - 1);
        }
    }
    if (w->completion) {
        bool inline_ok = w->chunk_count > 0 && w->chunks[0].sequence == 1 &&
                         (size_t) grant.last_chunk == w->chunk_count;
        return complete_locked(w, &grant, inline_ok, false);
    }
    return result;
}

enum HarnessToolResult
harness_tool_candidates(const struct HarnessBinding *binding, const struct HarnessToolPrimitive *primitives,
    size_t primitive_count, uint64_t after_execution, uint32_t after_ordinal, struct HarnessToolCandidate *out, size_t capacity, size_t *count)
{
    struct Work work = {.binding = binding, .primitives = primitives, .primitive_count = primitive_count,
                        .after = after_execution, .after_ordinal = after_ordinal, .page = out, .capacity = capacity};
    enum HarnessToolResult result;
    if (!count) return HARNESS_TOOL_INVALID;
    *count = 0;
    if (!out || !capacity || capacity > HARNESS_TOOL_CANDIDATE_MAX || after_execution > PG_INT64_MAX ||
        !valid_primitives(primitives, primitive_count)) return HARNESS_TOOL_INVALID;
    result = transaction(execute_candidates, &work, false);
    if (result == HARNESS_TOOL_OK) *count = work.rows;
    return result;
}

enum HarnessToolResult
harness_tool_offer_batch(const struct HarnessBinding *binding, const struct HarnessToolPrimitive *primitives,
    size_t primitive_count, const struct HarnessToolCandidate *candidate, struct HarnessToolGrant *out,
    struct HarnessSplitDispatch *permits, size_t capacity, HarnessDispatchBatch *batch, HarnessDispatchRecord *records, size_t *count)
{
    struct Work work = {.binding = binding, .primitives = primitives, .primitive_count = primitive_count,
        .candidate = candidate, .grant = out, .permit = permits, .capacity = capacity, .batch = batch, .records = records};
    enum HarnessToolResult result;
    if (count) *count = 0;
    if (!candidate || !out || !permits || !batch || !records || !capacity || capacity > HARNESS_TOOL_OFFER_MAX ||
        !valid_id(candidate->ref.execution) || !valid_primitive(&candidate->primitive) ||
        !valid_primitives(primitives, primitive_count)) return HARNESS_TOOL_INVALID;
    if (candidate->ref.operation) {
        result = harness_tool_reconcile(binding, &candidate->ref, out);
        if (result == HARNESS_TOOL_RECONCILE && count) *count = 1;
        return result;
    }
    if (candidate->epoch < 1 || candidate->epoch > 24 || candidate->ordinal < 1 || candidate->ordinal > 16)
        return HARNESS_TOOL_INVALID;
    if (!primitive_allowed(primitives, primitive_count, &candidate->primitive))
        return HARNESS_TOOL_FORBIDDEN;
    result = transaction(execute_offer_batch, &work, true);
    if (result != HARNESS_TOOL_DISPATCH) {
        for (size_t i = 0; i < capacity; ++i)
            if (permits[i].operation) {
                harness_split_dispatch_withdraw(&permits[i]);
                permits[i].operation = 0;
            }
    } else if (count) {
        *count = work.rows;
    }
    return result;
}

enum HarnessToolResult
harness_tool_reconcile(const struct HarnessBinding *binding, const struct HarnessToolRef *ref, struct HarnessToolGrant *out)
{
    struct Work work = {.binding = binding, .ref = ref, .grant = out};
    return valid_ref(ref) && out ? transaction(execute_reconcile, &work, true) : HARNESS_TOOL_INVALID;
}

enum HarnessToolResult
harness_tool_ingest(const struct HarnessBinding *binding, const struct HarnessToolRef *ref,
                     bool receipt, const struct HarnessToolChunk *chunks, size_t chunk_count,
                     const struct HarnessToolCompletion *c, struct HarnessBeginBuffer *begin)
{
    static const uint8_t zero[16];
    struct Work work = {.binding = binding, .ref = ref, .chunks = chunks, .chunk_count = chunk_count,
                        .completion = c, .begin = begin, .receipt = receipt};
    enum HarnessToolResult result;
    if (begin)
        begin->intent = (struct HarnessBeginIntent) {0};
    if (!valid_ref(ref) || (!receipt && !chunk_count && !c)) return HARNESS_TOOL_INVALID;
    if (chunk_count) {
        size_t bytes = 0;
        if (!chunks || chunk_count > HARNESS_TOOL_BATCH_MAX) return HARNESS_TOOL_INVALID;
        for (size_t i = 0; i < chunk_count; ++i) {
            const struct HarnessToolChunk *ch = &chunks[i];
            if (!ch->sequence || ch->sequence > HARNESS_TOOL_CHUNK_LIMIT || ch->sequence != chunks[0].sequence + i ||
                ch->channel < 1 || ch->channel > 2 || !ch->data || !ch->size || ch->size > HARNESS_TOOL_OUTPUT_MAX - bytes)
                return HARNESS_TOOL_INVALID;
            bytes += ch->size;
        }
    }
    if (c) {
        if (memcmp(zero, c->request_id, sizeof(zero)) == 0 || !c->outcome ||
            c->outcome > (c->signed_proof ? 5 : 6) || c->final_sequence > HARNESS_TOOL_CHUNK_LIMIT ||
            c->detail_size > HARNESS_TOOL_DETAIL_MAX ||
            (c->detail_size && (!c->detail || memchr(c->detail, '\0', c->detail_size))))
            return HARNESS_TOOL_INVALID;
    }
    result = transaction(execute_ingest, &work, true);
    if (result != HARNESS_TOOL_SETTLED && begin)
        begin->intent = (struct HarnessBeginIntent) {0};
    return result;
}
