#include "pg/session_internal.h"

static SPIPlanPtr fail_plan;

struct FailScratch {
    uint64_t execution;
    uint32_t epoch;
    struct HarnessSessionBytes detail;
    enum HarnessSessionOutcome outcome;
};

static void
failure_tx(void *opaque)
{
    struct FailScratch *s = opaque;
    Oid types[] = {INT8OID, INT4OID, TEXTOID};
    Datum args[] = {Int64GetDatum((int64) s->execution), Int32GetDatum(s->epoch), session_text_arg(s->detail)};

    session_select_plan(&fail_plan, "SELECT harness._app_v2_fail_inference($1,$2,$3)",
        lengthof(types), types, args, NULL, false, 1, 1);
    s->outcome = session_get_outcome(session_row(0));
}

int
harness_fail_inference(uint64_t execution, uint32_t epoch, struct HarnessSessionBytes detail,
                        enum HarnessSessionOutcome *outcome)
{
    struct FailScratch scratch = {.execution = execution, .epoch = epoch, .detail = detail};
    int status;

    if (!outcome)
        return HARNESS_PG_ABORTED;
    if (!session_valid_epoch(execution, epoch) || !session_valid_text(detail, HARNESS_EVENT_DETAIL_BYTES) || !detail.size)
    {
        *outcome = HARNESS_SESSION_INVALID;
        return HARNESS_PG_COMMITTED;
    }
    status = session_tx(failure_tx, &scratch);
    if (status == HARNESS_PG_COMMITTED)
        *outcome = scratch.outcome;
    return status;
}

struct CancelScratch {
    struct HarnessCancelCheck *checks;
    size_t count;
};

static void
cancel_checks_tx(void *opaque)
{
    static SPIPlanPtr plan;
    struct CancelScratch *s = opaque;
    Oid types[] = {INT8OID, INT4OID};
    for (size_t i = 0; i < s->count; ++i)
    {
        struct HarnessCancelCheck *check = &s->checks[i];
        Datum args[] = {Int64GetDatum((int64) check->execution), Int32GetDatum(check->epoch)};
        session_select_plan(&plan, "SELECT state IN ('canceling','canceled') FROM harness.app_execution "
            "WHERE id=$1 AND ($2=0 OR epoch=$2)", lengthof(types), types, args, NULL, true, 1, 1);
        check->canceled = SPI_processed && DatumGetBool(session_required(session_row(0), 1));
        SPI_freetuptable(SPI_tuptable);
    }
}

int
harness_session_cancellations(struct HarnessCancelCheck *checks, size_t count)
{
    struct CancelScratch scratch = {.checks = checks, .count = count};
    return session_tx(cancel_checks_tx, &scratch);
}
