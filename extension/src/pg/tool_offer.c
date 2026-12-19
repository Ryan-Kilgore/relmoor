#include "pg/tool_internal.h"
#include "pg/session_internal.h"
#include "pg/statement.h"

RETAINED_STATEMENT(lock_execution, CURSOR_OPT_GENERIC_PLAN,
    "SELECT e.state = 'waiting' FROM harness.app_execution e WHERE (e.session,e.id,e.epoch)=($1,$2,$3) "
    "AND e.v2 AND e.state IN ('waiting','doing') AND (SELECT NOT s.legacy AND (s.owner,s.workspace)=($4,$5) "
    "FROM harness.app_v2_session s WHERE s.session=$1) FOR NO KEY UPDATE OF e",
    UUIDOID,INT8OID,INT4OID,UUIDOID,UUIDOID);

/* Keep the primitive lookup parameterized by the bounded, locked slot range.
 * OFFSET 0 prevents flattening the lateral lookup into a whole-table join. */
RETAINED_STATEMENT(list_slots, CURSOR_OPT_GENERIC_PLAN,
    "WITH slots AS MATERIALIZED (SELECT t.ordinal,t.action,t.primitive_id,t.resource_path,"
    "t.arguments_json,t.arguments_sha256,t.snapshot_sha256 "
    "FROM harness.app_tool t WHERE (t.execution,t.epoch)=($2,$3) AND t.operation IS NULL AND t.completion IS NULL "
    "ORDER BY t.ordinal ASC FOR NO KEY UPDATE) "
    "SELECT t.ordinal,t.action,p.version::bigint,t.arguments_json,t.arguments_sha256,t.snapshot_sha256,"
    "p.writes,(SELECT c.resource FROM harness.app_scope_coordinate c WHERE (c.workspace,c.path)=($4::text,t.resource_path)) "
    "FROM slots t CROSS JOIN LATERAL (SELECT p.version,p.writes FROM harness.app_primitive p "
    "WHERE p.primitive_id=t.primitive_id AND p.routing_class='external_runner' AND "
    "(p.capability & (SELECT capabilities FROM harness.app_session WHERE id=$1 AND workspace=$4::text))<>0 OFFSET 0) p "
    "ORDER BY t.ordinal ASC",
    UUIDOID,INT8OID,INT4OID,UUIDOID);

RETAINED_STATEMENT(check_residual, CURSOR_OPT_GENERIC_PLAN,
    "SELECT EXISTS (SELECT FROM harness.app_residual r WHERE r.workspace=$1::text AND (r.writes OR $3) "
    "AND ($2 IS NULL OR r.resource IS NULL OR r.resource=$2)) OR "
    "EXISTS (SELECT FROM harness.app_v2_legacy_scope l WHERE l.workspace=$1 AND l.legacy_workspace<>$1::text "
    "AND (SELECT true FROM harness.app_residual r WHERE r.workspace=l.legacy_workspace "
    "AND (r.writes OR $3) LIMIT 1))",
    UUIDOID,TEXTOID,BOOLOID);

RETAINED_STATEMENT(step, 0,
    "SELECT harness._app_v2_step($1,'tool')",
    INT8OID);

RETAINED_STATEMENT(claim, 0,
    "SELECT (harness._app_transition('claim',pg_catalog.jsonb_build_object('operation',$1))->>'generation')::bigint",
    INT8OID);

RETAINED_STATEMENT(dispatch, 0,
    "SELECT (d->>'attempt')::bigint,(d->>'recipient') IS NOT DISTINCT FROM 'app-external-runner' "
    "FROM (SELECT harness._app_transition('dispatch',pg_catalog.jsonb_build_object('operation',$1,'generation',$2)) d) s",
    INT8OID,INT8OID);

RETAINED_STATEMENT(link_tool, 0,
    "UPDATE harness.app_tool SET operation=$4,attempt=$5,generation=$6,"
    "evidence_nonce=pg_catalog.uuid_send(pg_catalog.gen_random_uuid()),offered=true "
    "WHERE (execution,epoch,ordinal)=($1,$2,$3) RETURNING evidence_nonce",
    INT8OID,INT4OID,INT4OID,INT8OID,INT8OID,INT8OID);

RETAINED_STATEMENT(grant_ins, 0,
    "INSERT INTO harness.app_v2_tool_grant(operation,attempt,generation,nonce,session,"
    "owner,workspace,binding_id,binding_version,runner_id,runner_incarnation,observer_id,observer_key_version) "
    "VALUES ($1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13)",
    INT8OID,INT8OID,INT8OID,BYTEAOID,UUIDOID,RECIPIENT_TYPES);

RETAINED_STATEMENT(residual_ins, 0,
    "INSERT INTO harness.app_residual(operation,workspace,resource,writes) VALUES ($1,$2::text,$3,$4)",
    INT8OID,UUIDOID,TEXTOID,BOOLOID);

RETAINED_STATEMENT(batch_events, 0,
    "WITH items AS (SELECT u.op, u.att, u.gen, u.act, u.ver, u.ord "
    "  FROM unnest($5,$6,$7,$8,$9) WITH ORDINALITY AS u(op,att,gen,act,ver,ord)), "
    "seq AS (SELECT harness._app_v2_reserve_sequences($1, "
    "  (CASE WHEN $4 THEN 1 ELSE 0 END) + array_length($5, 1)) AS hi, "
    "  pg_catalog.clock_timestamp() AS ts) "
    "INSERT INTO harness.app_event(session,sequence,execution,kind,created_at,event_text,phase,"
    "  operation,attempt,generation,primitive_action,primitive_version) "
    "SELECT $1, seq.hi - array_length($5, 1), $2, 'status', seq.ts, '', 4, NULL, NULL, NULL, NULL, NULL "
    "  FROM seq WHERE $4 "
    "UNION ALL "
    "SELECT $1, seq.hi - array_length($5, 1) + i.ord, $2, 'tool_offered', seq.ts, "
    "  'Local runner ' || $3::text, NULL, i.op, i.att, i.gen, i.act, i.ver "
    "  FROM seq CROSS JOIN items i",
    UUIDOID,INT8OID,UUIDOID,BOOLOID,INT8ARRAYOID,INT8ARRAYOID,INT8ARRAYOID,TEXTARRAYOID,INT8ARRAYOID);

enum HarnessToolResult
execute_offer_batch(struct Work *w)
{
    const struct HarnessToolCandidate *c = w->candidate;
    Datum identity[8], exec_args[5], slots_args[4];
    pg_uuid_t uuids[5], session_uuid;
    Datum session_datum;
    bool was_waiting, saw_blocked = false;
    SPITupleTable *slots;
    uint64 slot_count;
    size_t cap = w->capacity < HARNESS_TOOL_OFFER_MAX ? w->capacity : HARNESS_TOOL_OFFER_MAX;
    size_t issued = 0;
    Datum ev_ops[HARNESS_TOOL_OFFER_MAX], ev_atts[HARNESS_TOOL_OFFER_MAX],
          ev_gens[HARNESS_TOOL_OFFER_MAX], ev_acts[HARNESS_TOOL_OFFER_MAX],
          ev_vers[HARNESS_TOOL_OFFER_MAX];

    w->rows = 0;
    if (!cap) return HARNESS_TOOL_INVALID;
    if (!w->fixture_direct && !harness_split_dispatch_begin(w->batch)) return HARNESS_TOOL_STALE;
    if (!w->fixture_direct && !harness_binding_lock(w->binding, HARNESS_ROLE_RUNNER, NULL, 0))
        return HARNESS_TOOL_FORBIDDEN;
    recipient(w->binding, uuids, identity);
    lock_workspace_domain(identity[1]);

    session_datum = bind_uuid(&session_uuid, c->ref.session);
    exec_args[0] = session_datum;
    exec_args[1] = Int64GetDatum(c->ref.execution);
    exec_args[2] = Int32GetDatum(c->epoch);
    exec_args[3] = identity[0];
    exec_args[4] = identity[1];
    statement_run(&lock_execution, exec_args, NULL, 1, SPI_OK_SELECT);
    if (!SPI_processed) {
        SPI_freetuptable(SPI_tuptable);
        return HARNESS_TOOL_STALE;
    }
    was_waiting = DatumGetBool(field(one_row(), SPI_tuptable->tupdesc, 1));
    SPI_freetuptable(SPI_tuptable);

    slots_args[0] = session_datum;
    slots_args[1] = exec_args[1];
    slots_args[2] = exec_args[2];
    slots_args[3] = identity[1];
    statement_run(&list_slots, slots_args, NULL, HARNESS_TOOL_OFFER_MAX, SPI_OK_SELECT);
    slot_count = SPI_processed;
    slots = SPI_tuptable;
    if (!slot_count) {
        SPI_freetuptable(slots);
        return HARNESS_TOOL_STALE;
    }

    for (uint64 i = 0; i < slot_count && issued < cap; ++i) {
        HeapTuple r = slots->vals[i];
        TupleDesc desc = slots->tupdesc;
        struct HarnessToolPrimitive prim = {0};
        struct HarnessToolGrant *out;
        struct HarnessSplitDispatch *permit;
        int32 ord = DatumGetInt32(field(r, desc, 1));
        Datum act_datum = field(r, desc, 2);
        Datum ver_datum = field(r, desc, 3);
        Datum args_datum = field(r, desc, 4);
        Datum dig_datum = field(r, desc, 5);
        bool null_snap, null_res;
        Datum snap_datum = SPI_getbinval(r, desc, 6, &null_snap);
        Datum writes_datum = field(r, desc, 7);
        Datum res_datum = SPI_getbinval(r, desc, 8, &null_res);
        Datum chk_args[3] = {identity[1], res_datum, writes_datum};
        Datum op_datum, gen_datum, att_datum, nonce_datum;
        Datum dispatch_args[2], link_args[6], grant_args[13], residual_args[4];
        SPITupleTable *link_tbl;

        read_primitive(r, desc, 2, &prim);
        if (!primitive_allowed(w->primitives, w->primitive_count, &prim)) {
            if (DatumGetBool(writes_datum))
                break;
            continue;
        }
        /* Check residual conflict against both prior and same-batch residuals. */
        statement_run(&check_residual, chk_args, null_res ? " n " : NULL, 1, SPI_OK_SELECT);
        if (DatumGetBool(field(one_row(), SPI_tuptable->tupdesc, 1))) {
            SPI_freetuptable(SPI_tuptable);
            saw_blocked = true;
            if (DatumGetBool(writes_datum))
                break;
            continue;
        }
        SPI_freetuptable(SPI_tuptable);

        out = &w->grant[issued];
        out->arguments_size = copy_value(args_datum, out->arguments, 1, sizeof(out->arguments));
        copy_value(dig_datum, out->arguments_sha256, 32, 32);
        out->has_snapshot = !null_snap;
        if (!null_snap) copy_value(snap_datum, out->snapshot_sha256, 32, 32);
        out->cancel_requested = false;
        out->primitive = prim;
        copy_recipient(out, w->binding);
        if (!w->fixture_direct) {
            int staged = harness_tool_stage(w->batch, &w->records[issued], out);
            if (staged == HARNESS_SPLIT_ERROR)
                elog(ERROR, "could not encode tool dispatch");
            if (staged == HARNESS_SPLIT_WAIT) {
                if (issued) break;
                SPI_freetuptable(slots);
                return HARNESS_TOOL_PRESSURE;
            }
        }
        if (issued == 0)
            session_invalidate(DatumGetUUIDP(session_datum)->data);

        statement_run(&step, &exec_args[1], NULL, 1, SPI_OK_SELECT);
        op_datum = Int64GetDatum(DatumGetInt64(field(one_row(), SPI_tuptable->tupdesc, 1)));
        SPI_freetuptable(SPI_tuptable);
        statement_run(&claim, &op_datum, NULL, 1, SPI_OK_SELECT);
        gen_datum = Int64GetDatum(DatumGetInt64(field(one_row(), SPI_tuptable->tupdesc, 1)));
        SPI_freetuptable(SPI_tuptable);
        dispatch_args[0] = op_datum;
        dispatch_args[1] = gen_datum;
        statement_run(&dispatch, dispatch_args, NULL, 1, SPI_OK_SELECT);
        if (!DatumGetBool(field(one_row(), SPI_tuptable->tupdesc, 2)))
            elog(ERROR, "v2 graph addressed an unexpected recipient");
        att_datum = Int64GetDatum(DatumGetInt64(field(one_row(), SPI_tuptable->tupdesc, 1)));
        SPI_freetuptable(SPI_tuptable);

        link_args[0] = exec_args[1]; link_args[1] = exec_args[2]; link_args[2] = Int32GetDatum(ord);
        link_args[3] = op_datum; link_args[4] = att_datum; link_args[5] = gen_datum;
        statement_run(&link_tool, link_args, NULL, 0, SPI_OK_UPDATE_RETURNING);
        nonce_datum = field(one_row(), SPI_tuptable->tupdesc, 1);
        link_tbl = SPI_tuptable;

        grant_args[0] = op_datum; grant_args[1] = att_datum; grant_args[2] = gen_datum;
        grant_args[3] = nonce_datum; grant_args[4] = session_datum;
        memcpy(grant_args + 5, identity, sizeof(grant_args) - 5 * sizeof(Datum));
        statement_run(&grant_ins, grant_args, NULL, 0, SPI_OK_INSERT);
        if (SPI_processed != 1) elog(ERROR, "expected one tool grant row");
        residual_args[0] = op_datum; residual_args[1] = identity[1];
        residual_args[2] = res_datum; residual_args[3] = writes_datum;
        statement_run(&residual_ins, residual_args, null_res ? "  n " : NULL, 0, SPI_OK_INSERT);
        if (SPI_processed != 1) elog(ERROR, "expected one tool grant row");

        out->ref = c->ref;
        out->ref.operation = DatumGetInt64(op_datum);
        out->ref.attempt = DatumGetInt64(att_datum);
        out->ref.generation = DatumGetInt64(gen_datum);
        copy_value(nonce_datum, out->ref.nonce, 16, 16);
        SPI_freetuptable(link_tbl);

        if (w->permit) {
            permit = &w->permit[issued];
            permit->operation = out->ref.operation;
            permit->operation_generation = out->ref.generation;
            if (!harness_split_dispatch_prepare(permit))
                permit->operation = 0;
            harness_tool_stage_headers(&w->records[issued], out, permit);
        }

        ev_ops[issued] = op_datum;
        ev_atts[issued] = att_datum;
        ev_gens[issued] = gen_datum;
        ev_acts[issued] = act_datum;
        ev_vers[issued] = ver_datum;
        ++issued;
    }

    if (issued > 0) {
        Datum ev_args[lengthof(batch_events_types)];
        ev_args[0] = session_datum;
        ev_args[1] = exec_args[1];
        ev_args[2] = identity[4];
        ev_args[3] = BoolGetDatum(was_waiting);
        ev_args[4] = PointerGetDatum(construct_array_builtin(ev_ops, (int) issued, INT8OID));
        ev_args[5] = PointerGetDatum(construct_array_builtin(ev_atts, (int) issued, INT8OID));
        ev_args[6] = PointerGetDatum(construct_array_builtin(ev_gens, (int) issued, INT8OID));
        ev_args[7] = PointerGetDatum(construct_array(ev_acts, (int) issued, TEXTOID, -1, false, 'i'));
        ev_args[8] = PointerGetDatum(construct_array_builtin(ev_vers, (int) issued, INT8OID));
        statement_run(&batch_events, ev_args, NULL, 0, SPI_OK_INSERT);
    }

    SPI_freetuptable(slots);
    if (!issued)
        return saw_blocked ? HARNESS_TOOL_BLOCKED : HARNESS_TOOL_STALE;
    w->rows = issued;
    return HARNESS_TOOL_DISPATCH;
}
