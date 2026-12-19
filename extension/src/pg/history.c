#include "pg/session_internal.h"

static SPIPlanPtr replay_plan;

struct ReplayScratch {
    const struct HarnessBinding *binding;
    const uint8_t *session;
    uint64_t after;
    size_t limit, capacity;
    struct HarnessEventRow *rows;
    char *payload;
    struct HarnessReplayPage result;
};

static bool
replay_event(struct Row r, struct HarnessEventRow *e, struct HarnessSessionPage *page,
             char *payload, size_t capacity, uint64_t expected)
{
    const uint32_t kind = session_u32(r, 3);
    const size_t text_limit = kind == HARNESS_EVENT_ASSISTANT ? HARNESS_DISPLAY_BYTES :
        kind == HARNESS_EVENT_USER ? HARNESS_PROMPT_BYTES :
        kind == HARNESS_EVENT_LEGACY_MODEL ? HARNESS_EVENT_ARGUMENT_BYTES : HARNESS_EVENT_DETAIL_BYTES;
    const struct Value values[] = {
        session_bounded_column(r, 24, text_limit), session_bounded_column(r, 25, 64),
        session_bounded_column(r, kind == HARNESS_EVENT_TOOL_OFFERED ? 32 : 26,
            kind == HARNESS_EVENT_LEGACY_OUTPUT ? 16384 : HARNESS_EVENT_ARGUMENT_BYTES),
        session_bounded_column(r, 27, HARNESS_MODEL_BYTES), session_bounded_column(r, 28, HARNESS_EVENT_ARGUMENT_BYTES),
        session_bounded_column(r, 29, HARNESS_EVENT_ARGUMENT_BYTES), session_bounded_column(r, 30, 128), session_bounded_column(r, 31, 128)
    };
    struct HarnessSessionSlice *const slices[] = {&e->text, &e->action, &e->data, &e->usage_model,
        &e->extra1, &e->extra2, &e->legacy_owner, &e->legacy_workspace};
    size_t need = 0;
    size_t i;
    bool is_null;
    Datum optional;

    memset(e, 0, sizeof(*e));
    e->sequence = session_nonnegative(session_required(r, 1));
    e->execution = session_nonnegative(session_required(r, 2));
    if (kind < HARNESS_EVENT_USER || kind > HARNESS_EVENT_LEGACY_OBSERVATION ||
        e->sequence != expected || !e->execution)
        session_bad_row("missing or malformed ordered event");
    e->kind = (enum HarnessEventKind) kind;
    e->created_at_unix_ns = session_u64(r, 4);
    e->operation = session_u64(r, 5);
    e->attempt = session_u64(r, 6);
    e->generation = session_u64(r, 7);
    e->epoch = session_u32(r, 8);
    e->phase = session_u32(r, 9);
    e->primitive_version = session_wide_u32(r, 10);
    e->chunk_sequence = session_u32(r, 11);
    e->channel = session_u32(r, 12);
    e->outcome = session_u32(r, 13);
    optional = session_get(r, 14, &is_null);
    e->has_exit_code = !is_null;
    if (!is_null)
        e->exit_code = DatumGetInt32(optional);
    optional = session_get(r, 15, &is_null);
    e->has_signal = !is_null;
    if (!is_null)
    {
        const uint64_t signal = session_nonnegative(optional);
        if (signal > UINT32_MAX)
            session_bad_row("signal exceeds uint32");
        e->signal = (uint32_t) signal;
    }
    e->truncated = session_flag(r, 16);
    e->usage = (struct HarnessUsage) {session_u64(r, 17), session_u64(r, 18), session_u64(r, 19), session_u64(r, 20), session_u64(r, 21)};
    e->arg1 = session_wide_u32(r, 22);
    e->arg2 = session_wide_u32(r, 23);
    if ((kind == HARNESS_EVENT_ASSISTANT && (!e->epoch || !values[0].length)) ||
        (kind == HARNESS_EVENT_STATUS && (!e->phase || e->phase > 10)) ||
        (kind == HARNESS_EVENT_TOOL_OFFERED && (!values[1].length || !values[2].length || !e->primitive_version)) ||
        ((kind == HARNESS_EVENT_TOOL_OUTPUT || kind == HARNESS_EVENT_LEGACY_OUTPUT) &&
            (!values[2].length || !e->chunk_sequence || (e->channel != 1 && e->channel != 2))) ||
        ((kind == HARNESS_EVENT_TOOL_OBSERVATION || kind == HARNESS_EVENT_LEGACY_OBSERVATION) &&
            (e->outcome < 1 || e->outcome > 6)) ||
        (kind >= HARNESS_EVENT_LEGACY_TOOL && (!e->operation || !e->attempt || !e->generation ||
            !values[6].length || !values[7].length)))
        session_bad_row("invalid typed event payload");
    for (i = 0; i < lengthof(values); ++i)
        need += values[i].length;
    if (kind >= HARNESS_EVENT_LEGACY_TOOL && need > HARNESS_EVENT_ARGUMENT_BYTES - 256)
        session_bad_row("legacy public event projection exceeds framing limit");
    if (!session_room(page, capacity, need))
        return false;
    for (i = 0; i < lengthof(values); ++i)
        *slices[i] = session_copy_value(values[i], payload, &page->used);
    return true;
}

static void
replay_tx(void *opaque)
{
    struct ReplayScratch *s = opaque;
    struct HarnessSessionPage *page = &s->result.page;
    Oid types[] = {UUIDOID, INT8OID, INT4OID};
    Datum args[] = {session_make_uuid_datum(s->session), Int64GetDatum((int64) s->after), Int32GetDatum((int32) s->limit)};
    struct Row r;
    size_t i;

    if (!session_binding_lock(s->binding, false))
    {
        page->outcome = HARNESS_SESSION_FORBIDDEN;
        return;
    }
    r = session_position(s->binding, s->session, s->after);
    page->outcome = session_get_outcome(r);
    s->result.latest_sequence = session_u64(r, 4);
    s->result.min_retained_sequence = session_u64(r, 5);
    s->result.archived = session_flag(r, 6);
    if (page->outcome == HARNESS_SESSION_OK)
    {
        s->result.execution = session_u64(r, 3);
        s->result.epoch = session_u32(r, 12);
    }
    if (page->outcome != HARNESS_SESSION_OK || s->after == s->result.latest_sequence)
        return;
    SPI_freetuptable(SPI_tuptable);
    if (!replay_plan)
    {
        /* The SQL body inlines. Cache one ordered bounded app_event path,
         * not a custom optimizer run for each attachment/cursor. */
        SPIPlanPtr plan = SPI_prepare_cursor(
            "SELECT e.*, a.arguments_json FROM harness._app_v2_replay($1,$2,$3) e "
            "LEFT JOIN LATERAL (SELECT t.arguments_json FROM harness.app_tool t "
            "WHERE e.kind=5 AND t.operation=e.operation OFFSET 0) a ON true ORDER BY e.sequence",
            lengthof(types), types, CURSOR_OPT_GENERIC_PLAN);

        if (!plan || SPI_keepplan(plan) != 0)
            elog(ERROR, "RELMOOR session could not prepare replay SPI plan");
        replay_plan = plan;
    }
    if (SPI_execute_plan(replay_plan, args, NULL, true, (long) s->limit) != SPI_OK_SELECT ||
        !SPI_tuptable || SPI_tuptable->tupdesc->natts != 32)
        session_bad_row("unexpected SPI replay projection");
    if (SPI_processed != Min((uint64_t) s->limit, s->result.latest_sequence - s->after))
        session_bad_row("replay contains a hole");
    for (i = 0; i < SPI_processed; ++i)
    {
        if (!replay_event(session_row(i), &s->rows[i], page, s->payload, s->capacity, s->after + i + 1))
            break;
        ++page->count;
    }
    page->more = s->after + page->count < s->result.latest_sequence;
}

int
harness_session_replay(const struct HarnessBinding *b, const uint8_t session[16], uint64_t after, size_t limit,
                       struct HarnessEventRow *rows, char *payload, size_t capacity, struct HarnessReplayPage *result)
{
    struct ReplayScratch scratch = {.binding = b, .session = session, .after = after, .limit = limit,
        .capacity = capacity, .rows = rows, .payload = payload};
    int status;

    if (!result)
        return HARNESS_PG_ABORTED;
    if (!b || session_empty_id(session) || after > PG_INT64_MAX || !rows || (!payload && capacity) ||
        limit == 0 || limit > HARNESS_REPLAY_ROWS)
    {
        *result = (struct HarnessReplayPage) {.page = {.outcome = HARNESS_SESSION_INVALID}};
        return HARNESS_PG_COMMITTED;
    }
    status = session_tx(replay_tx, &scratch);
    if (status == HARNESS_PG_COMMITTED)
        *result = scratch.result;
    return status;
}
