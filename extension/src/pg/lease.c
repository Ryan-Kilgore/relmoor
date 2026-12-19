#include "pg/session_internal.h"

static bool
catalog_current(void)
{
    static SPIPlanPtr plan;
    session_select_plan(&plan, "SELECT EXISTS (SELECT FROM pg_catalog.pg_extension WHERE extname = 'harness' "
        "AND extversion = '" RELMOOR_MODULE_VERSION "') AND to_regclass('harness.app_v2_session') IS NOT NULL "
        "AND to_regclass('harness.app_v2_tool_grant') IS NOT NULL",
        0, NULL, NULL, NULL, false, 1, 1);
    return DatumGetBool(session_required(session_row(0), 1));
}

static void
lease_tx(void *opaque)
{
    static SPIPlanPtr acquire, release;
    bool *acquired = opaque;
    if (!catalog_current())
        return;
    session_select_plan(&acquire, "SELECT pg_catalog.pg_try_advisory_lock(4859972357858806::bigint)",
        0, NULL, NULL, NULL, false, 1, 1);
    if (!DatumGetBool(session_required(session_row(0), 1)))
        return;
    *acquired = true; /* A session lock survives a later transaction error. */
    if (catalog_current())
        return;
    session_select_plan(&release, "SELECT pg_catalog.pg_advisory_unlock(4859972357858806::bigint)",
        0, NULL, NULL, NULL, false, 1, 1);
    if (!DatumGetBool(session_required(session_row(0), 1)))
        session_bad_row("cannot release a mismatched application lease");
    *acquired = false;
}

static void
verify_worker_tx(void *opaque)
{
    static SPIPlanPtr share_lock;
    bool *ready = opaque;
    session_select_plan(&share_lock, "SELECT pg_catalog.pg_advisory_xact_lock_shared(4859972357858807::bigint)",
        0, NULL, NULL, NULL, false, 1, 1);
    *ready = catalog_current();
}

int
harness_session_verify_worker(bool *ready)
{
    *ready = false;
    return session_tx(verify_worker_tx, ready);
}

int
harness_session_lease(bool *acquired)
{
    *acquired = false;
    int result = session_tx(lease_tx, acquired);
    return *acquired && result != HARNESS_PG_COMMITTED ? HARNESS_PG_UNUSABLE : result;
}
