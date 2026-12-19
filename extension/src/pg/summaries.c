#include "pg/session_internal.h"
#include "pg/statement.h"

static SPIPlanPtr labels_plan, list_plan, summary_head_plan, summary_clock_plan;

struct SummaryScratch {
    const struct HarnessBinding *binding;
    const struct HarnessSessionFilter *filter;
    bool watch;
    size_t limit, capacity;
    struct HarnessSessionSummary *rows;
    char *payload;
    struct HarnessSessionPage page;
};

#define SUMMARY_MATCH "(v.labels @> $7 AND ($6 = 0 OR ($6 & (1 << v.phase)) <> 0))"
#define SUMMARY_PAGE(revision) "SELECT v.session, v.workspace, " revision ", " \
    "harness._app_v2_nanos(v.created_at), harness._app_v2_nanos(v.updated_at), " \
    "v.total_input_tokens, v.total_output_tokens, v.total_tool_calls, v.phase, " \
    "v.phase IN (0, 6, 7, 8), " SUMMARY_MATCH ", v.labels::text, " \
    "v.first_prompt_summary, v.parent_session_id FROM harness.app_v2_session v "
#define SUMMARY_SCOPE(rel) "WHERE (($3 = 1 AND " rel ".owner = $1 AND " rel ".workspace = $2) OR " \
    "($3 = 2 AND " rel ".owner = $1) OR $3 = 3) AND ($4 IS NULL OR " rel ".workspace = $4) "

PG_FUNCTION_INFO_V1(harness_app_v2_queue_summary);
Datum
harness_app_v2_queue_summary(PG_FUNCTION_ARGS)
{
    static SPIPlanPtr plan;
    Oid type = UUIDOID;
    Datum session = PG_GETARG_DATUM(0), revision;

    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "cannot connect to queue a session summary");
    session_select_plan(&plan,
        "WITH queued AS (INSERT INTO harness.app_v2_summary_outbox(writer,session) "
        "VALUES (pg_catalog.pg_current_xact_id(),$1) ON CONFLICT DO NOTHING) "
        "SELECT pg_catalog.nextval('harness.app_v2_summary_revision_seq'::regclass)",
        1, &type, &session, NULL, false, 1, 1);
    revision = session_required(session_row(0), 1);
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "cannot finish queuing a session summary");
    harness_split_summary_queued();
    PG_RETURN_DATUM(revision);
}

static void
publish_summaries_tx(void *opaque)
{
    static SPIPlanPtr plan;
    session_select_plan(&plan, "SELECT harness._app_v2_publish_summaries(NULL)", 0, NULL, NULL,
                        NULL, false, 1, 1);
    *(int *) opaque = DatumGetInt32(session_required(session_row(0), 1));
    /* The combined worker does not gate replies by WAL position. */
    if (!harness_pg_group_commit_enabled())
        set_config_option("synchronous_commit", "on", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_LOCAL, true, 0, false);
}

int
harness_session_publish_summaries(int *consumed)
{
    return session_tx(publish_summaries_tx, consumed);
}

static void
summaries_tx(void *opaque)
{
    struct SummaryScratch *s = opaque;
    const struct HarnessBinding *b = s->binding;
    const struct HarnessSessionFilter *f = s->filter;
    Oid types[] = {UUIDOID, UUIDOID, INT4OID, UUIDOID, s->watch ? INT8OID : UUIDOID, INT4OID, JSONBOID, INT4OID};
    Oid uuid_type = UUIDOID;
    SPITupleTable *page_rows;
    uint64 page_count;
    Oid text_type = TEXTOID;
    char nulls[lengthof(types)], label_null = ' ';
    Datum args[lengthof(types)], label_input;
    bool invalid_labels;
    uint64_t high_water = 0;
    size_t i;

    if (!session_binding_lock(b, true))
    {
        s->page.outcome = HARNESS_SESSION_FORBIDDEN;
        return;
    }
    if (s->watch)
    {
        /* The outbox publisher commits positions as a batch. Page and cutoff
         * use the same MVCC snapshot, including during concurrent publication. */
        session_select_plan(&summary_clock_plan, "SELECT coalesce((SELECT revision FROM harness.app_v2_summary_publication"
            " ORDER BY revision DESC LIMIT 1), 0::bigint)", 0, NULL, NULL, NULL, true, 1, 1);
        high_water = session_nonnegative(session_required(session_row(0), 1));
        if (f->after_revision > high_water)
        {
            s->page.outcome = HARNESS_SESSION_INVALID;
            return;
        }
    }
    label_input = session_opt_text(f->labels_json, &label_null);
    session_select_plan(&labels_plan, "SELECT harness._app_v2_parse_labels($1)",
        1, &text_type, &label_input, &label_null, true, 1, 1);
    args[6] = session_get(session_row(0), 1, &invalid_labels);
    if (invalid_labels)
    {
        s->page.outcome = HARNESS_SESSION_INVALID;
        return;
    }
    memset(nulls, ' ', sizeof(nulls));
    args[0] = session_make_uuid_datum(b->owner);
    args[1] = session_make_uuid_datum(b->workspace);
    args[2] = Int32GetDatum(b->visibility_scope);
    args[3] = session_opt_uuid(f->workspace, &nulls[3]);
    args[4] = s->watch ? Int64GetDatum((int64) f->after_revision) : session_opt_uuid(f->after_session, &nulls[4]);
    args[5] = Int32GetDatum(f->phase_mask);
    args[7] = Int32GetDatum((int32) s->limit + 1);
    if (s->watch)
    {
        RETAINED_STATEMENT(watch_page, CURSOR_OPT_CUSTOM_PLAN, SUMMARY_PAGE("pos.revision")
            "JOIN harness.app_v2_summary_publication pos USING (session) " SUMMARY_SCOPE("pos")
            "AND pos.revision > $5 ORDER BY pos.revision LIMIT $8",
            UUIDOID, UUIDOID, INT4OID, UUIDOID, INT8OID, INT4OID, JSONBOID, INT4OID);
        if (statement_execute(&watch_page, args, nulls, true, (long) s->limit + 1) != SPI_OK_SELECT ||
            !SPI_tuptable || SPI_tuptable->tupdesc->natts != 14)
            session_bad_row("unexpected watch page result shape");
    }
    else
        session_select_plan(&list_plan, SUMMARY_PAGE("v.summary_revision") SUMMARY_SCOPE("v") "AND ($5 IS NULL OR v.session > $5) AND " SUMMARY_MATCH
            " ORDER BY v.session LIMIT $8",
            lengthof(types), types, args, nulls, true, (long) s->limit + 1, 14);
    page_rows = SPI_tuptable;
    page_count = SPI_processed;
    s->page.next_revision = s->watch ? f->after_revision : 0;
    for (i = 0; i < page_count && i < s->limit; ++i)
    {
        const struct Row r = {page_rows->tupdesc, page_rows->vals[i]};
        struct HarnessSessionSummary *dst = &s->rows[i];
        Datum session = session_required(r, 1);
        struct Row head;
        struct Value model;
        const struct Value labels = session_bounded_column(r, 12, HARNESS_LABEL_JSON_BYTES);
        const struct Value prompt = session_bounded_column(r, 13, 256);

        session_select_plan(&summary_head_plan, "SELECT latest, min_retained_sequence, model FROM harness.app_session WHERE id = $1",
            1, &uuid_type, &session, NULL, true, 1, 3);
        head = session_row(0);
        model = session_bounded_column(head, 3, HARNESS_MODEL_BYTES);

        if (!session_room(&s->page, s->capacity, model.length + labels.length + prompt.length))
            break;
        if (!session_read_uuid_column(r, 1, dst->session) || !session_read_uuid_column(r, 2, dst->workspace))
            session_bad_row("summary is missing coordinates");
        if (!session_read_uuid_column(r, 14, dst->parent_session))
            memset(dst->parent_session, 0, sizeof(dst->parent_session));
        dst->revision = session_u64(r, 3);
        dst->latest_sequence = session_u64(head, 1);
        dst->min_retained_sequence = session_u64(head, 2);
        dst->created_at_unix_ns = session_u64(r, 4);
        dst->updated_at_unix_ns = session_u64(r, 5);
        dst->total_input_tokens = session_u64(r, 6);
        dst->total_output_tokens = session_u64(r, 7);
        dst->total_tool_calls = session_u64(r, 8);
        dst->phase = session_u32(r, 9);
        dst->needs_input = session_flag(r, 10);
        dst->matches = session_flag(r, 11);
        dst->model = session_copy_value(model, s->payload, &s->page.used);
        dst->labels_json = session_copy_value(labels, s->payload, &s->page.used);
        dst->first_prompt_summary = session_copy_value(prompt, s->payload, &s->page.used);
        SPI_freetuptable(SPI_tuptable);
        ++s->page.count;
        if (s->watch)
            s->page.next_revision = dst->revision;
    }
    SPI_freetuptable(page_rows);
    s->page.more = i < page_count;
    if (s->watch && !s->page.more)
        s->page.next_revision = high_water;
}

#undef SUMMARY_SCOPE
#undef SUMMARY_PAGE
#undef SUMMARY_MATCH

int
harness_session_summaries(const struct HarnessBinding *b, const struct HarnessSessionFilter *f, bool watch,
                          size_t limit, struct HarnessSessionSummary *rows, char *payload, size_t capacity,
                          struct HarnessSessionPage *page)
{
    struct SummaryScratch scratch = {.binding = b, .filter = f, .watch = watch, .limit = limit,
        .capacity = capacity, .rows = rows, .payload = payload};
    int status;

    if (!page)
        return HARNESS_PG_ABORTED;
    if (!b || !f || !rows || (!payload && capacity) || limit == 0 || limit > HARNESS_SUMMARY_ROWS ||
        f->after_revision > PG_INT64_MAX || (f->phase_mask & ~UINT32_C(0x7fe)) ||
        !session_valid_text(f->labels_json, HARNESS_LABEL_JSON_BYTES))
    {
        *page = (struct HarnessSessionPage) {.outcome = HARNESS_SESSION_INVALID};
        return HARNESS_PG_COMMITTED;
    }
    status = session_tx(summaries_tx, &scratch);
    if (status == HARNESS_PG_COMMITTED)
        *page = scratch.page;
    return status;
}
