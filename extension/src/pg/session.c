#include "pg/session_internal.h"

static SPIPlanPtr position_plan;

static bool unusable;
static void (*invalidate_frontier)(const uint8_t[16]);

void session_invalidate(const uint8_t session[16])
{
    if (invalidate_frontier) invalidate_frontier(session);
}

void
harness_session_set_invalidator(void (*invalidate)(const uint8_t[16]))
{
    invalidate_frontier = invalidate;
}

PG_FUNCTION_INFO_V1(harness_app_v2_invalidate_frontier);
Datum
harness_app_v2_invalidate_frontier(PG_FUNCTION_ARGS)
{
    session_invalidate(PG_GETARG_UUID_P(0)->data);
    PG_RETURN_VOID();
}

int
session_tx(void (*execute)(void *), void *scratch)
{
    MemoryContext caller = CurrentMemoryContext;
    volatile int status = HARNESS_PG_COMMITTED;

    if (unusable)
        return HARNESS_PG_UNUSABLE;
    if (harness_pg_stopping())
        return HARNESS_PG_ABORTED;
    PG_TRY();
    {
        StartTransactionCommand();
        PushActiveSnapshot(GetTransactionSnapshot());
        if (SPI_connect() != SPI_OK_CONNECT)
            elog(ERROR, "RELMOOR session could not connect SPI");
        execute(scratch);
        if (SPI_finish() != SPI_OK_FINISH)
            elog(ERROR, "RELMOOR session could not finish SPI");
        PopActiveSnapshot();
        harness_pg_commit_worker_transaction();
    }
    PG_CATCH();
    {
        const int sqlstate = geterrcode();

        MemoryContextSwitchTo(caller);
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
        ErrorData *diagnostic = CopyErrorData();
#endif
        FlushErrorState();
        status = sqlstate == ERRCODE_DATA_CORRUPTED ? HARNESS_PG_CORRUPT : HARNESS_PG_ABORTED;
        PG_TRY();
        {
            AbortCurrentTransaction();
            elog(LOG, "RELMOOR session transaction failed [%s]", unpack_sql_state(sqlstate));
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
            elog(LOG, "RELMOOR fixture session diagnostic: %s", diagnostic->message);
            FreeErrorData(diagnostic);
#endif
        }
        PG_CATCH();
        {
            MemoryContextSwitchTo(caller);
            FlushErrorState();
            unusable = true;
            status = HARNESS_PG_UNUSABLE;
        }
        PG_END_TRY();
    }
    PG_END_TRY();
    MemoryContextSwitchTo(caller);
    return status;
}


pg_noreturn void
session_bad_row(const char *detail)
{
    ereport(ERROR, (errcode(ERRCODE_DATA_CORRUPTED), errmsg("RELMOOR session: %s", detail)));
}

void
session_prepare(SPIPlanPtr *slot, const char *sql, int n, Oid *types)
{
    if (*slot == NULL)
    {
        SPIPlanPtr plan = SPI_prepare(sql, n, types);

        if (!plan || SPI_keepplan(plan) != 0)
            elog(ERROR, "RELMOOR session could not prepare SPI plan");
        *slot = plan;
    }
}

void
session_select_plan(SPIPlanPtr *slot, const char *sql, int n, Oid *types, Datum *args,
            const char *nulls, bool read_only, long count, int columns)
{
    session_prepare(slot, sql, n, types);
    if (SPI_execute_plan(*slot, args, nulls, read_only, count) != SPI_OK_SELECT ||
        !SPI_tuptable || SPI_tuptable->tupdesc->natts != columns)
        session_bad_row("unexpected SPI result shape");
}

struct Row
session_row(size_t i)
{
    if (i >= SPI_processed)
        session_bad_row("missing SPI tuple");
    return (struct Row) {SPI_tuptable->tupdesc, SPI_tuptable->vals[i]};
}

Datum
session_get(struct Row r, int i, bool *is_null)
{
    return SPI_getbinval(r.tuple, r.desc, i, is_null);
}

Datum
session_required(struct Row r, int i)
{
    bool is_null;
    Datum d = session_get(r, i, &is_null);

    if (is_null)
        session_bad_row("missing required column");
    return d;
}

uint64_t
session_nonnegative(Datum d)
{
    const int64 n = DatumGetInt64(d);

    if (n < 0)
        session_bad_row("negative unsigned field");
    return (uint64_t) n;
}

uint64_t
session_u64(struct Row r, int i)
{
    bool is_null;
    Datum d = session_get(r, i, &is_null);

    return is_null ? 0 : session_nonnegative(d);
}

uint32_t
session_u32(struct Row r, int i)
{
    bool is_null;
    Datum d = session_get(r, i, &is_null);
    const int32 n = is_null ? 0 : DatumGetInt32(d);

    if (n < 0)
        session_bad_row("negative unsigned field");
    return (uint32_t) n;
}

uint32_t
session_wide_u32(struct Row r, int i)
{
    const uint64_t n = session_u64(r, i);

    if (n > UINT32_MAX)
        session_bad_row("oversized uint32 field");
    return (uint32_t) n;
}

bool
session_flag(struct Row r, int i)
{
    bool is_null;
    Datum d = session_get(r, i, &is_null);

    return !is_null && DatumGetBool(d);
}

bool
session_read_uuid_column(struct Row r, int i, uint8_t id[16])
{
    bool is_null;
    Datum d = session_get(r, i, &is_null);

    if (is_null)
        return false;
    memcpy(id, DatumGetUUIDP(d)->data, 16);
    return true;
}

Datum
session_make_uuid_datum(const uint8_t id[16])
{
    return PointerGetDatum(id);
}

bool
session_empty_id(const uint8_t id[16])
{
    static const uint8_t zero[16];

    return !id || memcmp(id, zero, sizeof(zero)) == 0;
}

bool
session_valid_text(struct HarnessSessionBytes s, size_t max)
{
    return s.size <= max && (s.size == 0 ||
        (s.data && pg_verify_mbstr(PG_UTF8, s.data, (int) s.size, true)));
}

Datum
session_text_arg(struct HarnessSessionBytes s)
{
    return PointerGetDatum(cstring_to_text_with_len(s.size ? s.data : "", (int) s.size));
}

Datum
session_opt_uuid(const uint8_t id[16], char *null)
{
    if (session_empty_id(id))
    {
        *null = 'n';
        return 0;
    }
    return session_make_uuid_datum(id);
}

Datum
session_opt_text(struct HarnessSessionBytes s, char *null)
{
    if (s.size == 0)
    {
        *null = 'n';
        return 0;
    }
    return session_text_arg(s);
}


struct Value
session_bounded_column(struct Row r, int i, size_t max)
{
    bool is_null;
    Datum d = session_get(r, i, &is_null);
    const size_t len = is_null ? 0 : toast_raw_datum_size(d) - VARHDRSZ;

    if (len > max)
        session_bad_row("text or bytes exceed the row limit");
    return (struct Value) {d, len};
}

struct HarnessSessionSlice
session_copy_value(struct Value s, char *payload, size_t *used)
{
    struct HarnessSessionSlice slice = {(uint32_t) *used, (uint32_t) s.length};

    if (s.length)
    {
        struct varlena *v = PG_DETOAST_DATUM_PACKED(s.datum);

        memcpy(payload + *used, VARDATA_ANY(v), s.length);
        *used += s.length;
        if (PointerGetDatum(v) != s.datum)
            pfree(v);
    }
    return slice;
}

enum HarnessSessionOutcome
session_get_outcome(struct Row r)
{
    const uint32_t n = session_u32(r, 1);

    switch (n)
    {
        case HARNESS_SESSION_OK:
        case HARNESS_SESSION_INVALID:
        case HARNESS_SESSION_UNAUTHENTICATED:
        case HARNESS_SESSION_FORBIDDEN:
        case HARNESS_SESSION_CONFLICT:
        case HARNESS_SESSION_UNAVAILABLE:
        case HARNESS_SESSION_CURSOR_EXPIRED:
        case HARNESS_SESSION_STALE:
            (void) session_required(r, 1);
            return (enum HarnessSessionOutcome) n;
        default:
            session_bad_row("unexpected application outcome");
    }
}

bool
session_binding_lock(const struct HarnessBinding *b, bool summary)
{
    return b && (summary || b->visibility_scope != HARNESS_SCOPE_HUB) &&
        harness_binding_lock(b, 1, NULL, 0);
}

struct Row
session_position(const struct HarnessBinding *b, const uint8_t session[16], uint64_t after)
{
    Oid types[] = {UUIDOID, UUIDOID, UUIDOID, INT8OID};
    Datum args[] = {session_make_uuid_datum(b->owner), session_make_uuid_datum(b->workspace), session_make_uuid_datum(session), Int64GetDatum((int64) after)};

    session_select_plan(&position_plan, "SELECT * FROM harness._app_v2_session_position($1,$2,$3,$4)",
        lengthof(types), types, args, NULL, true, 1, 13);
    return session_row(0);
}

bool
session_room(struct HarnessSessionPage *page, size_t capacity, size_t need)
{
    if (need <= capacity - page->used)
        return true;
    page->more = true;
    page->required = need;
    if (!page->count)
        page->outcome = HARNESS_SESSION_BUFFER;
    return false;
}

bool
session_valid_epoch(uint64_t execution, uint32_t epoch)
{
    return execution > 0 && execution <= PG_INT64_MAX && epoch > 0 && epoch <= 24;
}
