#include "pg/session_internal.h"
#include "pg/statement.h"
#include "pg/identity.h"
#include "miscadmin.h"
#include "lib/ilist.h"
#include "utils/hsearch.h"
#include "pg/tool_render.h"
#include "utils/tuplestore.h"

RETAINED_STATEMENT(context_plan, CURSOR_OPT_GENERIC_PLAN,
    "SELECT i.execution,i.ordinal,CASE WHEN i.source<>'tool' THEN i.item::text END,i.byte_len,"
    "CASE WHEN i.source='tool' THEN (i.item->>'operation_id')::bigint END, "
    "CASE WHEN i.source='tool' THEN i.item->>'chunk_sha256' END "
    "FROM harness.app_context_item i "
    "WHERE i.execution=ANY($1) ORDER BY i.execution,i.ordinal", INT8ARRAYOID);
RETAINED_STATEMENT(context_tool, CURSOR_OPT_GENERIC_PLAN,
    "SELECT t.call_id,t.completion FROM harness.app_tool t WHERE t.operation=$1 "
    "AND t.execution=$2 AND t.rendered_bytes=$3 AND t.joined_evidence IS NOT NULL "
    "AND t.output_ref->>'chunk_sha256'=$4",
    INT8OID,INT8OID,INT4OID,TEXTOID);

RETAINED_STATEMENT(tool_schemas, CURSOR_OPT_GENERIC_PLAN,
    "SELECT CASE WHEN count(*)=0 THEN '[]' ELSE jsonb_build_array(jsonb_build_object("
    "'type','namespace','name','workspace',"
    "'description','Typed local workspace operations subject to the addressed runner''s policy.',"
    "'tools',jsonb_agg(harness._app_primitive_schema(p) ORDER BY p.ordinal,p.action)))::text END "
    "FROM harness.app_primitive p WHERE p.primitive_id=ANY($1)",
    INT8ARRAYOID);

RETAINED_STATEMENT(pinned_primitives, CURSOR_OPT_CUSTOM_PLAN,
    "SELECT p.primitive_id,p.action,p.version FROM harness.app_definition_tool d "
    "JOIN harness.app_primitive p USING (primitive_id) "
    "WHERE d.revision=$1 AND p.routing_class='external_runner' ORDER BY p.ordinal,p.action",
    INT8OID);

RETAINED_STATEMENT(eligible_primitives, CURSOR_OPT_CUSTOM_PLAN,
    "SELECT p.primitive_id "
    "FROM harness.app_definition_tool d JOIN harness.app_primitive p USING (primitive_id) "
    "WHERE d.revision = $1 AND p.routing_class = 'external_runner' "
    "AND EXISTS (SELECT FROM harness.app_v2_binding_primitive bp "
    "JOIN harness.app_v2_binding b USING (binding_id) "
    "JOIN harness.app_v2_observer o ON (o.observer_id, o.key_version) = (b.observer_id, b.observer_key_version) "
    "WHERE (bp.action, bp.version) = (p.action, p.version) "
    "AND (b.owner, b.workspace) = ($2, $3) "
    "AND (b.role_mask & 2) = 2 AND NOT b.revoked AND NOT o.revoked) "
    "ORDER BY p.ordinal,p.action ",
    INT8OID, UUIDOID, UUIDOID);

static struct ToolSchemaCache {
    Oid database;
    int64 revision;
    pg_uuid_t owner, workspace;
    uint64_t stamp;
    text *rendered;
} tool_schema_cache[8];
static unsigned tool_schema_victim;
static uint64 inference_generation;

PG_FUNCTION_INFO_V1(harness_app_v2_tool_schemas);
Datum
harness_app_v2_tool_schemas(PG_FUNCTION_ARGS)
{
    Datum scope[] = {PG_GETARG_DATUM(0), PG_GETARG_DATUM(1), PG_GETARG_DATUM(2)};
    pg_uuid_t *owner = DatumGetUUIDP(scope[1]), *workspace = DatumGetUUIDP(scope[2]);
    int64 revision = DatumGetInt64(scope[0]);
    uint64_t stamp = 0;
    const struct VerifierBank *bank = inference_generation ? harness_registry_scope_view(&stamp) : NULL;
    const struct HarnessBinding *rows[HARNESS_BINDINGS_MAX];
    size_t row_count = 0;
    MemoryContext caller = CurrentMemoryContext;
    text *rendered;

    if (bank)
    {
        for (unsigned i = 0; i < lengthof(tool_schema_cache); ++i)
        {
            const struct ToolSchemaCache *entry = &tool_schema_cache[i];
            if (entry->rendered && entry->stamp == stamp && entry->database == MyDatabaseId &&
                entry->revision == revision && memcmp(&entry->owner, owner, sizeof(*owner)) == 0 &&
                memcmp(&entry->workspace, workspace, sizeof(*workspace)) == 0)
                PG_RETURN_TEXT_P(DatumGetTextPCopy(PointerGetDatum(entry->rendered)));
        }
        row_count = harness_registry_scope_rows(bank, owner->data, workspace->data, rows);
    }

    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "cannot connect to render tool schemas");
    HarnessStatement *plan = bank ? &pinned_primitives : &eligible_primitives;
    if ((row_count || !bank) && statement_execute(plan, scope, NULL, true, 0) != SPI_OK_SELECT)
        session_bad_row("unexpected eligible primitive result");
    const uint64 population = row_count || !bank ? SPI_processed : 0;
    Datum *eligible = palloc_array(Datum, Max(population, 1));
    int count = 0;
    for (uint64 i = 0; i < population; ++i)
    {
        struct Row row = session_row(i);
        if (bank)
        {
            text *action = DatumGetTextPP(session_required(row, 2));
            size_t size = VARSIZE_ANY_EXHDR(action);
            uint32_t version = DatumGetInt32(session_required(row, 3));
            bool allowed = false;
            for (size_t j = 0; j < row_count && !allowed; ++j)
            {
                const struct HarnessBinding *binding = rows[j];
                for (uint32_t k = 0; k < binding->primitive_count; ++k)
                {
                    const char *name = binding->primitives[k].action;
                    if (binding->primitives[k].version == version &&
                        strlen(name) == size && memcmp(name, VARDATA_ANY(action), size) == 0)
                    {
                        allowed = true;
                        break;
                    }
                }
            }
            if (!allowed)
                continue;
        }
        eligible[count++] = session_required(row, 1);
    }
    if (row_count || !bank)
        SPI_freetuptable(SPI_tuptable);

    if (count)
    {
        Datum argument = PointerGetDatum(construct_array_builtin(eligible, count, INT8OID));
        if (statement_execute(&tool_schemas, &argument, NULL, true, 1) != SPI_OK_SELECT || SPI_processed != 1)
            session_bad_row("unexpected tool schemas result");
        Datum value = session_required(session_row(0), 1);
        MemoryContextSwitchTo(caller);
        rendered = DatumGetTextPCopy(value);
    }
    else
    {
        MemoryContextSwitchTo(caller);
        rendered = cstring_to_text("[]");
    }
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "cannot finish rendering tool schemas");

    if (bank && VARSIZE(rendered) <= HARNESS_BEGIN_METADATA_BYTES)
    {
        struct ToolSchemaCache *entry = &tool_schema_cache[tool_schema_victim++ % lengthof(tool_schema_cache)];
        text *copy = MemoryContextAlloc(TopMemoryContext, VARSIZE(rendered));
        memcpy(copy, rendered, VARSIZE(rendered));
        if (entry->rendered)
            pfree(entry->rendered);
        *entry = (struct ToolSchemaCache) {MyDatabaseId, revision, *owner, *workspace, stamp, copy};
    }
    PG_RETURN_TEXT_P(rendered);
}

RETAINED_STATEMENT(begin_fence, CURSOR_OPT_GENERIC_PLAN,
    "SELECT pg_catalog.pg_advisory_xact_lock_shared(4859972357858807::bigint)", INT8OID);
RETAINED_STATEMENT(begin_try_fence, CURSOR_OPT_GENERIC_PLAN,
    "SELECT pg_catalog.pg_try_advisory_xact_lock_shared(4859972357858807::bigint)", INT8OID);
RETAINED_STATEMENT(begin_oldest, CURSOR_OPT_GENERIC_PLAN,
    "SELECT id,session,epoch,credential_id,trace_id FROM harness.app_execution "
    "WHERE v2 AND state='ready' ORDER BY id LIMIT 1 FOR NO KEY UPDATE SKIP LOCKED", INT8OID);
RETAINED_STATEMENT(begin_older, CURSOR_OPT_GENERIC_PLAN,
    "SELECT 1 FROM harness.app_execution WHERE v2 AND state='ready' AND id<$1 "
    "ORDER BY id LIMIT 1 FOR NO KEY UPDATE SKIP LOCKED", INT8OID);
RETAINED_STATEMENT(begin_target, CURSOR_OPT_GENERIC_PLAN,
    "SELECT id,session,epoch,credential_id,trace_id FROM harness.app_execution "
    "WHERE id=$1 AND v2 AND state='ready' AND epoch<24 FOR NO KEY UPDATE SKIP LOCKED", INT8OID);
RETAINED_STATEMENT(begin_resume_target, CURSOR_OPT_GENERIC_PLAN,
    "SELECT id,session,epoch,credential_id,trace_id FROM harness.app_execution "
    "WHERE id=$1 AND v2 AND state='doing' AND epoch<24 FOR NO KEY UPDATE SKIP LOCKED", INT8OID);
RETAINED_STATEMENT(begin_has_ready, CURSOR_OPT_GENERIC_PLAN,
    "SELECT EXISTS (SELECT FROM harness.app_execution WHERE v2 AND state='ready')", INT8OID);
RETAINED_STATEMENT(begin_metadata, CURSOR_OPT_GENERIC_PLAN,
    "SELECT v.owner,v.workspace,(SELECT model FROM harness.app_session WHERE id=$1),r.revision,"
    "(SELECT instructions FROM harness.app_definition WHERE revision=r.revision AND tools_sealed) "
    "FROM harness.run r CROSS JOIN LATERAL (SELECT owner,workspace FROM harness.app_v2_session "
    "WHERE session=$1 AND NOT legacy OFFSET 0) v WHERE r.id=$2", UUIDOID,INT8OID);
RETAINED_STATEMENT(begin_limit, CURSOR_OPT_GENERIC_PLAN,
    "SELECT harness._app_v2_append_status($1,$2,7,'Inference turn limit reached.')", UUIDOID,INT8OID);
RETAINED_STATEMENT(begin_inference, CURSOR_OPT_GENERIC_PLAN,
    "INSERT INTO harness.app_inference(execution,epoch,worker_index,worker_generation) VALUES ($1,$2,$3,$4)",
    INT8OID,INT4OID,INT4OID,INT8OID);
RETAINED_STATEMENT(begin_sequence, CURSOR_OPT_GENERIC_PLAN,
    "UPDATE harness.app_session SET latest=latest+$2 WHERE id=$1 RETURNING latest", UUIDOID,INT4OID);
RETAINED_STATEMENT(begin_event, CURSOR_OPT_GENERIC_PLAN,
    "INSERT INTO harness.app_event(session,sequence,execution,kind,created_at,event_text,phase) "
    "VALUES ($1,$3,$2,'status',pg_catalog.clock_timestamp(),'',2)", UUIDOID,INT8OID,INT8OID);
RETAINED_STATEMENT(begin_prompt_events, CURSOR_OPT_GENERIC_PLAN,
    "INSERT INTO harness.app_event(session,sequence,execution,kind,created_at,event_text,phase) "
    "VALUES ($1,$3-2,$2,'user',pg_catalog.clock_timestamp(),$4,NULL),"
    "($1,$3-1,$2,'status',pg_catalog.clock_timestamp(),'',1),"
    "($1,$3,$2,'status',pg_catalog.clock_timestamp(),'',2)", UUIDOID,INT8OID,INT8OID,TEXTOID);

/* The SQL entrypoint has no optional Begin savepoint of its own. Release an
 * older row acquired during a declined probe before returning to its caller. */
static bool
older_claimable(Datum target, bool worker_savepoint)
{
    if (worker_savepoint)
    {
        statement_run(&begin_older, &target, NULL, 1, SPI_OK_SELECT);
        return SPI_processed != 0;
    }

    MemoryContext caller = CurrentMemoryContext;
    ResourceOwner owner = CurrentResourceOwner;
    volatile bool found = false;
    BeginInternalSubTransaction(NULL);
    PG_TRY();
    {
        statement_run(&begin_older, &target, NULL, 1, SPI_OK_SELECT);
        found = SPI_processed != 0;
    }
    PG_FINALLY();
    {
        RollbackAndReleaseCurrentSubTransaction();
        MemoryContextSwitchTo(caller);
        CurrentResourceOwner = owner;
    }
    PG_END_TRY();
    return found;
}

struct BeginClaim {
    enum HarnessBeginDisposition disposition;
    Datum session, execution, owner, workspace, credential, trace, model, instructions, tools;
    int32 epoch;
};

static struct BeginClaim
claim_begin(bool targeted, Datum target, Datum worker, Datum generation, const char *owner_nulls, Datum prompt,
            const struct HarnessResumeContext *resume, bool worker_savepoint, bool defer_events)
{
    struct BeginClaim claim = {.disposition = HARNESS_BEGIN_EMPTY};
    bool is_null;
    statement_run(targeted ? &begin_try_fence : &begin_fence, &target, NULL, 1, SPI_OK_SELECT);
    if (targeted && !session_flag(session_row(0), 1))
        return claim;
    if (targeted && older_claimable(target, worker_savepoint))
        return claim;
    statement_run(targeted ? (resume ? &begin_resume_target : &begin_target) : &begin_oldest, &target, NULL, 1, SPI_OK_SELECT);
    if (!SPI_processed)
    {
        if (!targeted)
        {
            statement_run(&begin_has_ready, &target, NULL, 1, SPI_OK_SELECT);
            if (session_flag(session_row(0), 1))
                claim.disposition = HARNESS_BEGIN_BLOCKED;
        }
        return claim;
    }

    struct Row execution = session_row(0);
    Datum id = session_required(execution, 1), session = session_required(execution, 2);
    int32 epoch = DatumGetInt32(session_required(execution, 3));
    set_config_option("synchronous_commit", "on", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_LOCAL, true, 0, false);
    if (!defer_events)
        session_invalidate(DatumGetUUIDP(session)->data);
    claim.session = session;
    if (epoch == 24)
    {
        Datum args[] = {session, id};
        harness_managed_step(id, "fail", 0, NULL, false);
        statement_run(&begin_limit, args, NULL, 1, SPI_OK_SELECT);
        claim.disposition = HARNESS_BEGIN_PROGRESS;
        return claim;
    }

    Datum keys[] = {session, id};
    statement_run(&begin_metadata, keys, NULL, 1, SPI_OK_SELECT);
    struct Row metadata = session_row(0);
    claim.execution = id;
    claim.epoch = epoch + 1;
    claim.owner = session_required(metadata, 1);
    claim.workspace = session_required(metadata, 2);
    claim.credential = session_get(execution, 4, &is_null);
    claim.trace = session_get(execution, 5, &is_null);
    claim.model = session_required(metadata, 3);
    claim.instructions = session_required(metadata, 5);
    claim.tools = DirectFunctionCall3(harness_app_v2_tool_schemas,
        session_required(metadata, 4), claim.owner, claim.workspace);
    harness_managed_step(id, resume ? "resume" : "infer", claim.epoch, resume, resume != NULL);
    Datum inference[] = {id, Int32GetDatum(claim.epoch), worker, generation};
    statement_run(&begin_inference, inference, owner_nulls, 0, SPI_OK_INSERT);
    if (!defer_events)
    {
        Datum reserve[] = {session, Int32GetDatum(prompt ? 3 : 1)};
        statement_run(&begin_sequence, reserve, NULL, 1, SPI_OK_UPDATE_RETURNING);
        Datum events[] = {session, id, session_required(session_row(0), 1), prompt};
        statement_run(prompt ? &begin_prompt_events : &begin_event, events, NULL, 0, SPI_OK_INSERT);
    }
    claim.disposition = HARNESS_BEGIN_INTENT;
    return claim;
}

PG_FUNCTION_INFO_V1(harness_app_v2_begin);
Datum
harness_app_v2_begin(PG_FUNCTION_ARGS)
{
    ReturnSetInfo *result = (ReturnSetInfo *) fcinfo->resultinfo;
    Datum target = PG_ARGISNULL(0) ? 0 : PG_GETARG_DATUM(0);
    Datum prompt = PG_NARGS() >= 4 && !PG_ARGISNULL(3) ? PG_GETARG_DATUM(3) : 0;
    struct HarnessResumeContext resumed;
    bool resume = PG_NARGS() == 6 && !PG_ARGISNULL(4) && !PG_ARGISNULL(5);
    char owner_nulls[] = {' ', ' ', PG_ARGISNULL(1) ? 'n' : ' ', PG_ARGISNULL(2) ? 'n' : ' '};

    if (resume)
        resumed = (struct HarnessResumeContext) {PG_GETARG_INT32(4), PG_GETARG_INT32(5)};
    InitMaterializedSRF(fcinfo, MAT_SRF_USE_EXPECTED_DESC);
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "cannot connect SPI for Begin");
    struct BeginClaim claim = claim_begin(!PG_ARGISNULL(0), target, PG_ARGISNULL(1) ? 0 : PG_GETARG_DATUM(1),
        PG_ARGISNULL(2) ? 0 : PG_GETARG_DATUM(2), owner_nulls, prompt, resume ? &resumed : NULL, false, false);
    Datum values[] = {Int32GetDatum(claim.disposition), claim.execution, Int32GetDatum(claim.epoch),
        claim.session, claim.owner, claim.workspace, claim.credential, claim.trace, claim.model,
        claim.instructions, claim.tools};
    bool nulls[] = {false, !claim.execution, !claim.epoch, !claim.session, !claim.owner, !claim.workspace,
        !claim.credential, !claim.trace, !claim.model, !claim.instructions, !claim.tools};
    tuplestore_putvalues(result->setResult, result->setDesc, values, nulls);
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "cannot finish Begin SPI");
    PG_RETURN_NULL();
}

static int32 inference_worker;
static SPIPlanPtr memory_plan, context_metadata_plan, recover_plan;

struct BeginScratch {
    struct HarnessBeginIntent intent;
    char *metadata, *input;
    uint64_t execution;
    Datum admission_prompt;
    bool defer_events;
    const struct HarnessResumeContext *resume;
    size_t metadata_capacity, input_capacity;
};

struct ContextTurn {
    uint64 id;
    uint32 count, ordinal, bytes;
    size_t offset, end;
};

enum { CONTEXT_CACHE_BYTES = 16 * 1024 * 1024, CONTEXT_CACHE_COUNT = 1024 };

struct ContextKey {
    int64 operation;
    uint64 database; /* Widen the Oid to avoid padding in the binary hash key. */
};

struct CachedContext {
    struct ContextKey key;
    dlist_node lru;
    int64 execution;
    size_t size;
    SubTransactionId pending;
    char proof_digest[64];
    char *bytes;
};

static HTAB *context_cache;
static dlist_head context_lru = DLIST_STATIC_INIT(context_lru);
static size_t context_cache_bytes;
static unsigned context_pending;

static void
drop_context(struct CachedContext *item)
{
    struct ContextKey key = item->key;
    context_cache_bytes -= item->size;
    context_pending -= item->pending != InvalidSubTransactionId;
    dlist_delete(&item->lru);
    pfree(item->bytes);
    hash_search(context_cache, &key, HASH_REMOVE, NULL);
}

static void
context_cache_xact(XactEvent event, void *arg)
{
    (void) arg;
    bool commit = event == XACT_EVENT_COMMIT || event == XACT_EVENT_PARALLEL_COMMIT;
    bool discard = event == XACT_EVENT_ABORT || event == XACT_EVENT_PARALLEL_ABORT ||
                   event == XACT_EVENT_PREPARE;
    if (!context_pending || (!commit && !discard))
        return;
    dlist_mutable_iter it;
    dlist_foreach_modify(it, &context_lru)
    {
        struct CachedContext *item = dlist_container(struct CachedContext, lru, it.cur);
        if (item->pending == InvalidSubTransactionId)
            continue;
        if (discard)
            drop_context(item);
        else
        {
            item->pending = InvalidSubTransactionId;
            --context_pending;
        }
    }
}

static void
context_cache_subxact(SubXactEvent event, SubTransactionId id, SubTransactionId parent, void *arg)
{
    (void) arg;
    if (!context_pending || (event != SUBXACT_EVENT_ABORT_SUB && event != SUBXACT_EVENT_COMMIT_SUB))
        return;
    dlist_mutable_iter it;
    dlist_foreach_modify(it, &context_lru)
    {
        struct CachedContext *item = dlist_container(struct CachedContext, lru, it.cur);
        if (item->pending != id)
            continue;
        if (event == SUBXACT_EVENT_ABORT_SUB)
            drop_context(item);
        else
            item->pending = parent;
    }
}

void
session_stage_tool_context(int64 operation, int64 execution, const char digest[64], const char *bytes, size_t size)
{
    if (size > CONTEXT_CACHE_BYTES)
        return;
    struct ContextKey key = {.operation = operation, .database = MyDatabaseId};
    if (!context_cache)
    {
        HASHCTL ctl = {.keysize = sizeof(key), .entrysize = sizeof(struct CachedContext)};
        context_cache = hash_create("RELMOOR tool context", CONTEXT_CACHE_COUNT, &ctl, HASH_ELEM | HASH_BLOBS);
        RegisterXactCallback(context_cache_xact, NULL);
        RegisterSubXactCallback(context_cache_subxact, NULL);
    }
    if (hash_search(context_cache, &key, HASH_FIND, NULL))
        return;
    while (size > CONTEXT_CACHE_BYTES - context_cache_bytes ||
           hash_get_num_entries(context_cache) >= CONTEXT_CACHE_COUNT)
        drop_context(dlist_tail_element(struct CachedContext, lru, &context_lru));
    SubTransactionId pending = GetCurrentSubTransactionId();
    struct CachedContext *item = hash_search(context_cache, &key, HASH_ENTER, NULL);
    item->bytes = MemoryContextAllocExtended(TopMemoryContext, size, MCXT_ALLOC_NO_OOM);
    if (!item->bytes)
    {
        hash_search(context_cache, &key, HASH_REMOVE, NULL);
        return;
    }
    memcpy(item->bytes, bytes, size);
    memcpy(item->proof_digest, digest, sizeof(item->proof_digest));
    item->execution = execution;
    item->size = size;
    item->pending = pending;
    ++context_pending;
    context_cache_bytes += size;
    dlist_push_head(&context_lru, &item->lru);
}

struct ContextMiss {
    struct ContextMiss *next;
    int64 operation, execution;
    size_t offset, size;
    char proof_digest[64];
};

struct ContextDest {
    DestReceiver api;
    struct BeginScratch *scratch;
    struct ContextTurn turns[9]; /* Eight remembered turns and the current turn. */
    unsigned count;
    struct ContextTurn *active;
    struct ContextMiss *misses;
    struct ContextMiss **tail;
    MemoryContext memory;
    size_t miss_count;
};

static struct ContextTurn *
context_turn(struct ContextDest *dest, uint64 id)
{
    for (unsigned i = 0; i < dest->count; ++i)
        if (dest->turns[i].id == id)
            return &dest->turns[i];
    session_bad_row("unexpected context execution");
}

static void
context_start(DestReceiver *self, int operation, TupleDesc desc)
{
    (void) self;
    if (operation != CMD_SELECT || desc->natts != 6 ||
        TupleDescAttr(desc, 0)->atttypid != INT8OID || TupleDescAttr(desc, 1)->atttypid != INT4OID ||
        TupleDescAttr(desc, 2)->atttypid != TEXTOID || TupleDescAttr(desc, 3)->atttypid != INT4OID ||
        TupleDescAttr(desc, 4)->atttypid != INT8OID || TupleDescAttr(desc, 5)->atttypid != TEXTOID)
        session_bad_row("unexpected context projection");
}

static void
context_noop(DestReceiver *self)
{
    (void) self;
}

static bool
context_item(TupleTableSlot *slot, DestReceiver *self)
{
    struct ContextDest *dest = (struct ContextDest *) self;
    struct ContextTurn *turn = dest->active;
    uint64 execution;
    int32 ordinal, accounted;
    Datum d;
    size_t size, separator;

    slot_getallattrs(slot);
    if (slot->tts_isnull[0] || slot->tts_isnull[1] || slot->tts_isnull[3])
        session_bad_row("missing context item");
    execution = session_nonnegative(slot->tts_values[0]);
    if (!turn || turn->id != execution)
        dest->active = turn = context_turn(dest, execution);
    ordinal = DatumGetInt32(slot->tts_values[1]);
    accounted = DatumGetInt32(slot->tts_values[3]);
    separator = turn->ordinal ? 2 : 0;
    bool tool = !slot->tts_isnull[4];
    if (tool == !slot->tts_isnull[2])
        session_bad_row("invalid context projection");
    d = slot->tts_values[2];
    size = tool ? accounted : toast_raw_datum_size(d) - VARHDRSZ;
    if (ordinal < 1 || (uint32) ordinal != turn->ordinal + 1 || (uint32) ordinal > turn->count ||
        accounted <= 0 || (size_t) accounted != size || size + separator > turn->end - turn->offset)
        session_bad_row("context disagrees with bounded accounting");
    if (separator)
    {
        memcpy(dest->scratch->input + turn->offset, ", ", separator);
        turn->offset += separator;
    }
    if (tool)
    {
        int64 operation = DatumGetInt64(slot->tts_values[4]);
        if (slot->tts_isnull[5] || operation <= 0)
            session_bad_row("invalid signed context coordinates");
        text *digest = DatumGetTextPP(slot->tts_values[5]);
        if (VARSIZE_ANY_EXHDR(digest) != 64)
            session_bad_row("invalid signed context digest");
        struct ContextKey key = {.operation = operation, .database = MyDatabaseId};
        struct CachedContext *cached = context_cache ? hash_search(context_cache, &key, HASH_FIND, NULL) : NULL;
        /* The context row is visible to this command. Pending bytes in this
         * backend belong to the current transaction, including during a resume
         * savepoint. Abort callbacks remove entries from rolled-back writes. */
        if (cached && cached->execution == (int64) execution && cached->size == size &&
            memcmp(cached->proof_digest, VARDATA_ANY(digest), sizeof(cached->proof_digest)) == 0)
        {
            memcpy(dest->scratch->input + turn->offset, cached->bytes, size);
            dlist_move_head(&context_lru, &cached->lru);
        }
        else
        {
            if (++dest->miss_count > lengthof(dest->turns) * 24 * HARNESS_TOOL_BATCH_MAX)
                session_bad_row("too many tool context references");
            struct ContextMiss *item = MemoryContextAlloc(dest->memory, sizeof(*item));
            *item = (struct ContextMiss) {.operation = operation, .execution = execution,
                .offset = turn->offset, .size = size};
            memcpy(item->proof_digest, VARDATA_ANY(digest), sizeof(item->proof_digest));
            *dest->tail = item;
            dest->tail = &item->next;
        }
        turn->offset += size;
    }
    else
        (void) session_copy_value((struct Value) {d, size}, dest->scratch->input, &turn->offset);
    turn->ordinal = (uint32) ordinal;
    return true;
}

static struct Value
begin_text(Datum value, size_t limit)
{
    size_t length = toast_raw_datum_size(value) - VARHDRSZ;
    if (length > limit)
        session_bad_row("inference metadata exceeds its field limit");
    return (struct Value) {value, length};
}

static void
begin_tx(void *opaque)
{
    struct BeginScratch *s = opaque;
    struct HarnessBeginIntent *intent = &s->intent;
    struct ContextDest dest = {.api = {context_item, context_start, context_noop, context_noop, DestNone}, .scratch = s};
    dest.tail = &dest.misses;
    dest.memory = CurrentMemoryContext;
    SPIExecuteOptions options = {.must_return_tuples = true, .dest = &dest.api};
    Oid uuid_type = UUIDOID;
    Oid metadata_types[] = {INT8ARRAYOID, UUIDOID};
    Datum ids[lengthof(dest.turns)], args[lengthof(metadata_types)];
    size_t memory = 0;
    struct Row r;
    struct Value model, instructions, tools;
    size_t used = 0;

    if (!s->execution && !harness_registry_try_share())
    {
        intent->disposition = HARNESS_BEGIN_BLOCKED;
        return;
    }

    /* Use the caller's SPI connection and the same search path as the SQL
     * entry point. The optional claim already runs inside a savepoint. */
    int nest = NewGUCNestLevel();
    set_config_option("search_path", "pg_catalog, harness, pg_temp",
                      PGC_USERSET, PGC_S_SESSION, GUC_ACTION_SAVE, true, 0, false);
    struct BeginClaim claim = claim_begin(s->execution != 0, Int64GetDatum((int64) s->execution),
        Int32GetDatum(inference_worker), Int64GetDatum((int64) inference_generation), NULL,
        s->admission_prompt, s->resume, s->execution != 0, s->defer_events);
    AtEOXact_GUC(true, nest);
    intent->disposition = claim.disposition;
    if (claim.disposition < HARNESS_BEGIN_PROGRESS)
        return;
    memcpy(intent->session, DatumGetUUIDP(claim.session)->data, sizeof(intent->session));
    if (claim.disposition != HARNESS_BEGIN_INTENT)
        return;
    intent->execution = session_nonnegative(claim.execution);
    intent->epoch = claim.epoch;
    if (!session_valid_epoch(intent->execution, intent->epoch) || !claim.credential)
        session_bad_row("inference omitted durable intent coordinates");
    memcpy(intent->owner, DatumGetUUIDP(claim.owner)->data, sizeof(intent->owner));
    memcpy(intent->workspace, DatumGetUUIDP(claim.workspace)->data, sizeof(intent->workspace));
    memcpy(intent->credential_id, DatumGetUUIDP(claim.credential)->data, sizeof(intent->credential_id));
    intent->has_trace_id = claim.trace != 0;
    if (intent->has_trace_id)
        memcpy(intent->trace_id, DatumGetUUIDP(claim.trace)->data, sizeof(intent->trace_id));
    model = begin_text(claim.model, HARNESS_MODEL_BYTES);
    instructions = begin_text(claim.instructions, 32768);
    tools = begin_text(claim.tools, HARNESS_BEGIN_METADATA_BYTES);
    if (!model.length || !instructions.length || !tools.length ||
        model.length + instructions.length + tools.length > s->metadata_capacity)
        session_bad_row("inference metadata exceeds prepared mailbox");
    intent->model = session_copy_value(model, s->metadata, &used);
    intent->instructions = session_copy_value(instructions, s->metadata, &used);
    intent->tools = session_copy_value(tools, s->metadata, &used);
    args[1] = session_make_uuid_datum(intent->session);
    /* Current command snapshots after scheduler claim. Each persistent
     * plan touches one indexed table: no generic sort over a context join. */
    session_select_plan(&memory_plan, "SELECT execution FROM harness.app_session_memory WHERE session=$1 ORDER BY turn_seq",
        1, &uuid_type, &args[1], NULL, false, lengthof(dest.turns), 1);
    if (SPI_processed >= lengthof(dest.turns))
        session_bad_row("too many remembered turns");
    dest.count = (unsigned) SPI_processed;
    for (unsigned i = 0; i < dest.count; ++i)
        dest.turns[i].id = session_nonnegative(session_required(session_row(i), 1));
    SPI_freetuptable(SPI_tuptable);
    dest.turns[dest.count++].id = intent->execution;
    for (unsigned i = 0; i < dest.count; ++i)
        ids[i] = Int64GetDatum((int64) dest.turns[i].id);
    args[0] = PointerGetDatum(construct_array_builtin(ids, dest.count, INT8OID));
    session_select_plan(&context_metadata_plan, "SELECT id, item_count, context_bytes FROM harness.app_execution "
        "WHERE id=ANY($1) AND session=$2", lengthof(metadata_types), metadata_types, args, NULL, false, 0, 3);
    if (SPI_processed != dest.count)
        session_bad_row("missing provider context metadata");
    for (unsigned i = 0; i < dest.count; ++i)
    {
        r = session_row(i);
        struct ContextTurn *turn = context_turn(&dest, session_nonnegative(session_required(r, 1)));
        turn->count = session_u32(r, 2);
        turn->bytes = session_u32(r, 3);
    }
    SPI_freetuptable(SPI_tuptable);

    /* Write each item straight into its turn's final position while the
     * query scans in (execution, ordinal) order. */
    used = 1;
    s->input[0] = '[';
    for (unsigned i = 0; i < dest.count; ++i)
    {
        struct ContextTurn *turn = &dest.turns[i];
        if (!turn->count || turn->bytes < 3 || turn->bytes > HARNESS_CONTEXT_BYTES ||
            used + turn->bytes - (i ? 0 : 2) >= s->input_capacity)
            session_bad_row("invalid provider context size");
        if (i + 1 < dest.count)
        {
            memory += turn->bytes + 2;
            if (memory > HARNESS_MEMORY_BYTES)
                session_bad_row("provider session memory exceeds its limit");
        }
        if (i)
        {
            memcpy(s->input + used, ", ", 2);
            used += 2;
        }
        turn->offset = used;
        used += turn->bytes - 2;
        turn->end = used;
    }
    options.params = makeParamList(1);
    options.params->params[0] = (ParamExternData) {.value = args[0], .ptype = INT8ARRAYOID};
    if (SPI_execute_plan_extended(statement_plan(&context_plan), &options) != SPI_OK_UTILITY)
        session_bad_row("inference context query failed");
    for (unsigned i = 0; i < dest.count; ++i)
        if (dest.turns[i].ordinal != dest.turns[i].count || dest.turns[i].offset != dest.turns[i].end)
            session_bad_row("incomplete inference context");
    for (struct ContextMiss *item = dest.misses; item; item = item->next)
    {
        Datum tool_args[] = {Int64GetDatum(item->operation), Int64GetDatum(item->execution),
            Int32GetDatum(item->size), PointerGetDatum(cstring_to_text_with_len(item->proof_digest, sizeof(item->proof_digest)))};
        statement_run(&context_tool, tool_args, NULL, 1, SPI_OK_SELECT);
        struct Row tool = session_row(0);
        SPITupleTable *metadata = SPI_tuptable;
        char *out = s->input + item->offset;
        if (harness_tool_context_into(tool_args[0], session_required(tool, 1), session_required(tool, 2),
                                      out, item->size) != item->size)
            session_bad_row("tool context disagrees with bounded accounting");
        SPI_freetuptable(metadata);
        session_stage_tool_context(item->operation, item->execution, item->proof_digest, out, item->size);
    }
    s->input[used++] = ']';
    intent->input_size = used;
}

static bool
try_begin(uint64_t execution, struct HarnessBeginBuffer *buffer, Datum prompt,
          const struct HarnessResumeContext *resume, bool defer_events)
{
    MemoryContext parent = CurrentMemoryContext;
    ResourceOwner owner = CurrentResourceOwner;
    struct BeginScratch scratch = {.execution = execution, .metadata = buffer ? buffer->metadata : NULL,
        .input = buffer ? buffer->input : NULL, .admission_prompt = prompt, .resume = resume, .defer_events = defer_events, .metadata_capacity = HARNESS_BEGIN_METADATA_BYTES,
        .input_capacity = HARNESS_CONTEXT_BYTES + HARNESS_MEMORY_BYTES};
    volatile bool success = false;
    volatile bool failed = false;

    if (!buffer)
        return false;
    buffer->intent = (struct HarnessBeginIntent) {0};
    if (!execution || execution > PG_INT64_MAX || !buffer->metadata || !buffer->input)
        return false;
    BeginInternalSubTransaction(NULL);
    PG_TRY();
    {
        int nest = NewGUCNestLevel();
        set_config_option("lock_timeout", "1ms", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_SAVE, true, 0, false);
        begin_tx(&scratch);
        success = scratch.intent.disposition == HARNESS_BEGIN_INTENT;
        if (success)
            AtEOXact_GUC(true, nest);
    }
    PG_CATCH();
    {
        ErrorData *error;
        MemoryContextSwitchTo(parent);
        error = CopyErrorData();
        FlushErrorState();
        RollbackAndReleaseCurrentSubTransaction();
        MemoryContextSwitchTo(parent);
        CurrentResourceOwner = owner;
        if (error->sqlerrcode == ERRCODE_QUERY_CANCELED ||
            ERRCODE_TO_CATEGORY(error->sqlerrcode) == ERRCODE_TRANSACTION_ROLLBACK ||
            error->sqlerrcode == ERRCODE_ADMIN_SHUTDOWN || error->sqlerrcode == ERRCODE_CRASH_SHUTDOWN)
            ReThrowError(error);
        elog(DEBUG1, "RELMOOR optional Begin failed [%s]", unpack_sql_state(error->sqlerrcode));
        FreeErrorData(error);
        failed = true;
    }
    PG_END_TRY();
    if (failed)
        return false;
    if (success)
        ReleaseCurrentSubTransaction();
    else
        RollbackAndReleaseCurrentSubTransaction();
    MemoryContextSwitchTo(parent);
    CurrentResourceOwner = owner;
    if (success)
        buffer->intent = scratch.intent;
    return success;
}

bool
session_try_begin_prompt(uint64_t execution, struct HarnessBeginBuffer *buffer, Datum prompt)
{
    return try_begin(execution, buffer, prompt, NULL, false);
}

bool
session_try_resume(uint64_t execution, struct HarnessBeginBuffer *buffer, const struct HarnessResumeContext *context,
                   bool defer_events)
{
    return try_begin(execution, buffer, 0, context, defer_events);
}

int
harness_session_begin(struct HarnessBeginIntent *intent, char *metadata, size_t metadata_capacity,
                       char *input, size_t input_capacity)
{
    struct BeginScratch scratch = {.metadata = metadata, .input = input,
        .metadata_capacity = metadata_capacity, .input_capacity = input_capacity};
    int status;

    if (!intent || !metadata || !input || metadata_capacity < HARNESS_BEGIN_METADATA_BYTES ||
        input_capacity < HARNESS_CONTEXT_BYTES + HARNESS_MEMORY_BYTES)
        return HARNESS_PG_ABORTED;
    /* Do not relax an internal invariant if the caller lends a larger slab. */
    scratch.metadata_capacity = HARNESS_BEGIN_METADATA_BYTES;
    scratch.input_capacity = HARNESS_CONTEXT_BYTES + HARNESS_MEMORY_BYTES;
    status = session_tx(begin_tx, &scratch);
    if (status == HARNESS_PG_COMMITTED)
        *intent = scratch.intent;
    return status;
}

static void
recover_tx(void *opaque)
{
    (void) opaque;
    Oid types[] = {INT4OID, INT4OID};
    Datum args[] = {Int32GetDatum(inference_worker), Int32GetDatum(harness_split_worker_count())};
    session_select_plan(&recover_plan, "SELECT harness._app_v2_recover_inference($1,$2)",
        lengthof(types), types, args, NULL, false, 1, 1);
}

int
harness_recover_inference(int worker, uint64_t generation)
{
    inference_worker = worker;
    inference_generation = generation;
    return session_tx(recover_tx, NULL);
}
