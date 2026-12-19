#include "pg/tool_internal.h"
#include "pg/session_internal.h"

/* The persistence fixture exercises below the authenticated worker gates.
 * There is no installed SQL entry into either mutation in a product build. */
PG_FUNCTION_INFO_V1(harness_app_v2_fixture_issue_tool);
PG_FUNCTION_INFO_V1(harness_app_v2_fixture_tool_finish);

static void
fixture_tool_superuser(void)
{
    Oid user = GetSessionUserId();
    if (user != GetUserId() || !superuser_arg(user) || InLocalUserIdChange())
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("RELMOOR tool fixture requires a session superuser")));
    set_config_option("synchronous_commit", "on", PGC_USERSET, PGC_S_SESSION,
                      GUC_ACTION_LOCAL, true, 0, false);
}

Datum
harness_app_v2_fixture_issue_tool(PG_FUNCTION_ARGS)
{
    TupleDesc desc;
    HeapTuple row;
    MemoryContext caller = CurrentMemoryContext;
    Datum hint[6], identity[8], values[8] = {0};
    bool nulls[8] = {false, true, true, true, true, true, true, true};
    struct HarnessBinding binding = {0};
    struct HarnessToolPrimitive prim = {0};
    struct HarnessToolCandidate cand = {0};
    struct HarnessToolGrant *grant_buf;
    struct Work work = {0};
    enum HarnessToolResult result;
    char *act;

    fixture_tool_superuser();
    if (get_call_result_type(fcinfo, NULL, &desc) != TYPEFUNC_COMPOSITE)
        elog(ERROR, "RELMOOR tool fixture needs a composite return type");
    desc = BlessTupleDesc(desc);
    for (size_t i = 0; i < lengthof(hint); ++i) hint[i] = PG_GETARG_DATUM(i);
    for (size_t i = 0; i < lengthof(identity); ++i) identity[i] = PG_GETARG_DATUM(i + lengthof(hint));
    memcpy(cand.ref.session, DatumGetUUIDP(hint[0])->data, 16);
    cand.ref.execution = (uint64_t) DatumGetInt64(hint[1]);
    cand.epoch = DatumGetInt32(hint[2]);
    cand.ordinal = DatumGetInt32(hint[3]);
    act = text_to_cstring(DatumGetTextPP(hint[4]));
    strlcpy(prim.action, act, sizeof(prim.action));
    prim.version = (uint32_t) DatumGetInt64(hint[5]);
    cand.primitive = prim;
    memcpy(binding.owner, DatumGetUUIDP(identity[0])->data, 16);
    memcpy(binding.workspace, DatumGetUUIDP(identity[1])->data, 16);
    memcpy(binding.binding_id, DatumGetUUIDP(identity[2])->data, 16);
    binding.binding_version = (uint64_t) DatumGetInt64(identity[3]);
    memcpy(binding.runner_id, DatumGetUUIDP(identity[4])->data, 16);
    binding.runner_incarnation = (uint64_t) DatumGetInt64(identity[5]);
    memcpy(binding.observer_id, DatumGetUUIDP(identity[6])->data, 16);
    binding.observer_key_version = (uint64_t) DatumGetInt64(identity[7]);
    binding.role_mask = HARNESS_ROLE_RUNNER;
    grant_buf = palloc0(sizeof(*grant_buf));
    work.binding = &binding;
    work.primitives = &prim;
    work.primitive_count = 1;
    work.candidate = &cand;
    work.grant = grant_buf;
    work.capacity = 1;
    work.fixture_direct = true;
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "RELMOOR tool fixture could not connect SPI");
    result = execute_offer_batch(&work);
    values[0] = Int32GetDatum(result);
    MemoryContextSwitchTo(caller);
    if (result == HARNESS_TOOL_DISPATCH && work.rows == 1) {
        values[1] = Int64GetDatum((int64) grant_buf->ref.operation);
        values[2] = Int64GetDatum((int64) grant_buf->ref.attempt);
        values[3] = Int64GetDatum((int64) grant_buf->ref.generation);
        values[4] = bind_bytes(grant_buf->ref.nonce, 16);
        values[5] = bind_bytes(grant_buf->arguments, grant_buf->arguments_size);
        values[6] = bind_bytes(grant_buf->arguments_sha256, 32);
        if (grant_buf->has_snapshot)
            values[7] = bind_bytes(grant_buf->snapshot_sha256, 32);
        for (size_t i = 1; i < 7; ++i) nulls[i] = false;
        nulls[7] = !grant_buf->has_snapshot;
    }
    row = heap_form_tuple(desc, values, nulls);
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "RELMOOR tool fixture could not finish SPI");
    pfree(grant_buf);
    PG_RETURN_DATUM(HeapTupleGetDatum(row));
}

Datum
harness_app_v2_fixture_tool_finish(PG_FUNCTION_ARGS)
{
    static SPIPlanPtr held_grant;
    struct HarnessToolRef ref = {0};
    struct LockedGrant locked = {0};
    struct ToolReport terminal = {0};
    enum HarnessToolResult result;
    Oid type = INT8OID;
    Datum operation;
    HeapTuple row;
    TupleDesc desc;

    fixture_tool_superuser();
    if (PG_ARGISNULL(0) || PG_ARGISNULL(1))
        elog(ERROR, "RELMOOR tool fixture missing operation or report");
    operation = PG_GETARG_DATUM(0);
    terminal.completion = PG_GETARG_DATUM(1);
    if (!PG_ARGISNULL(2)) terminal.proof = PG_GETARG_DATUM(2);
    if (!PG_ARGISNULL(3)) terminal.digest = PG_GETARG_DATUM(3);
    for (size_t i = 0; i < lengthof(terminal.output); ++i)
        if (!PG_ARGISNULL(i + 4)) terminal.output[i] = PG_GETARG_DATUM(i + 4);
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "RELMOOR tool fixture could not connect SPI");
    select_plan(&held_grant, "WITH execution AS MATERIALIZED (SELECT e.id,e.session,e.state='canceling' AS cancel "
        "FROM harness.app_execution e WHERE e.id=(SELECT t.execution FROM harness.app_tool t WHERE t.operation=$1) "
        "FOR NO KEY UPDATE OF e), tool AS MATERIALIZED (SELECT e.id,e.session,e.cancel,t.attempt,t.generation,"
        "t.last_chunk,t.output_bytes,t.call_id FROM execution e JOIN harness.app_tool t ON (t.execution,t.operation)=(e.id,$1) "
        "FOR NO KEY UPDATE OF t) SELECT t.* FROM tool t JOIN harness.operation o ON o.id=$1 FOR NO KEY UPDATE OF o",
        1, &type, &operation, NULL, 1);
    row = one_row(); desc = SPI_tuptable->tupdesc;
    ref.execution = DatumGetInt64(field(row, desc, 1));
    memcpy(ref.session, DatumGetUUIDP(field(row, desc, 2))->data, sizeof(ref.session));
    locked.cancel = DatumGetBool(field(row, desc, 3));
    ref.operation = DatumGetInt64(operation);
    ref.attempt = DatumGetInt64(field(row, desc, 4));
    ref.generation = DatumGetInt64(field(row, desc, 5));
    locked.last_chunk = DatumGetInt32(field(row, desc, 6));
    locked.output_bytes = DatumGetInt32(field(row, desc, 7));
    terminal.call = PointerGetDatum(DatumGetTextPCopy(field(row, desc, 8)));
    SPI_freetuptable(SPI_tuptable);
    session_invalidate(ref.session);
    result = finish_tool(&ref, &locked, &terminal, NULL, NULL);
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "RELMOOR tool fixture could not finish SPI");
    PG_RETURN_INT32(result);
}
