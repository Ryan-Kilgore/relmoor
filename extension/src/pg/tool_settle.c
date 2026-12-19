#include "pg/tool_internal.h"
#include "pg/session_internal.h"
#include "pg/statement.h"
#include "pg/tool_render.h"
#include "utils/fmgrprotos.h"
#include "utils/numeric.h"
#include "miscadmin.h"

/* The native verified-join path shares the same durable receipt and history
 * shapes as the general kernel API. The execution, tool, and operation locks
 * are already held, but the private principal and exact claim are rechecked. */
static SPITupleTable *
settle_signed_tool(const struct HarnessToolRef *ref, const struct LockedGrant *locked,
                   const struct ToolReport *report)
{
    RETAINED_STATEMENT(join_claim, CURSOR_OPT_GENERIC_PLAN,
        "SELECT o.report,o.credit_generation,(SELECT rolname FROM pg_catalog.pg_roles WHERE oid=$5),"
        "(SELECT rolname FROM pg_catalog.pg_roles WHERE oid=$6) "
        "FROM harness.operation o WHERE o.id=$1 AND o.run=$2 AND o.generation=$4 AND o.worker=$6 "
        "AND o.recipient='app-external-runner' AND o.obligation='open' "
        "AND o.capabilities @> '{\"fenced\":true,\"quiescence\":true}'::jsonb "
        "AND (SELECT a.generation=$4 AND a.worker=$6 FROM harness.attempt a WHERE (a.operation,a.id)=($1,$3)) "
        "AND (SELECT kind='recipient' FROM harness.principal WHERE role_id=$5) "
        "AND (SELECT kind='worker' FROM harness.principal WHERE role_id=$6) FOR NO KEY UPDATE OF o",
        INT8OID,INT8OID,INT8OID,INT8OID,OIDOID,OIDOID);
    RETAINED_STATEMENT(join_run, CURSOR_OPT_GENERIC_PLAN,
        "SELECT 1 FROM harness.run WHERE id=$1 FOR NO KEY UPDATE", INT8OID);
    RETAINED_STATEMENT(join_receipt, CURSOR_OPT_GENERIC_PLAN,
        "WITH output_ref AS MATERIALIZED (SELECT pg_catalog.jsonb_build_object('operation_id',$1,"
        "'chunk_sha256',pg_catalog.encode($6,'hex'),'byte_len',$7) AS ref), saved AS ("
        "INSERT INTO harness.receipt(operation,attempt,body) SELECT $1,$2,pg_catalog.jsonb_build_object("
        "'kind',CASE WHEN $3 THEN 'joinedNotCommitted' ELSE 'joinedCommitted' END,"
        "'value',$4 || ref,'firstAttempt',NULL,'fence',true,'drained',true,'joinedProof',$5) "
        "FROM output_ref RETURNING id,body->'value' AS value) SELECT id,ref,value FROM saved CROSS JOIN output_ref",
        INT8OID,INT8OID,BOOLOID,JSONBOID,JSONBOID,BYTEAOID,INT4OID);
    RETAINED_STATEMENT(join_event, CURSOR_OPT_GENERIC_PLAN,
        "INSERT INTO harness.history(run,prior,kind,actor,actor_name,command,operation,attempt,generation,"
        "evidence,observation,credit_generation) VALUES ($1,"
        "(SELECT id FROM harness.history WHERE run=$1 ORDER BY id DESC LIMIT 1),$2,$3,$4,$5,$6,$7,$8,$9,"
        "CASE WHEN $10 IS NOT NULL THEN pg_catalog.jsonb_build_object('operation',$6,'report',$10,'value',$11) END,$12)",
        INT8OID,TEXTOID,OIDOID,NAMEOID,TEXTOID,INT8OID,INT8OID,INT8OID,INT8OID,TEXTOID,JSONBOID,INT8OID);
    RETAINED_STATEMENT(join_discharge, CURSOR_OPT_GENERIC_PLAN,
        "UPDATE harness.operation SET status='settled',obligation='discharged',report=$2 WHERE id=$1",
        INT8OID,TEXTOID);
    Oid current = GetSessionUserId();
    Oid recipient_oid = harness_app_principal_oid(HARNESS_APP_RECIPIENT);
    Oid worker_oid = harness_app_principal_oid(HARNESS_APP_WORKER);
    if (current != GetUserId() || !superuser_arg(current) || InLocalUserIdChange() ||
        !OidIsValid(recipient_oid) || superuser_arg(recipient_oid) ||
        !OidIsValid(worker_oid) || superuser_arg(worker_oid))
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("invalid native tool settlement principal")));

    Datum claim[] = {Int64GetDatum(ref->operation), Int64GetDatum(ref->execution),
        Int64GetDatum(ref->attempt), Int64GetDatum(ref->generation),
        ObjectIdGetDatum(recipient_oid), ObjectIdGetDatum(worker_oid)};
    statement_run(&join_claim, claim, NULL, 1, SPI_OK_SELECT);
    HeapTuple row = one_row();
    TupleDesc desc = SPI_tuptable->tupdesc;
    char *prior = TextDatumGetCString(field(row, desc, 1));
    bool credit_null;
    Datum credit = SPI_getbinval(row, desc, 2, &credit_null);
    Datum recipient_name = field(row, desc, 3), worker_name = field(row, desc, 4);

    Jsonb *completion = DatumGetJsonbP(report->completion);
    JsonbValue outcome;
    JsonbValue *value = getKeyJsonValueFromContainer(&completion->root, "outcome", 7, &outcome);
    if (!value || value->type != jbvNumeric)
        elog(ERROR, "signed v2 tool report lacks a typed outcome");
    bool canceled = DatumGetInt32(DirectFunctionCall1(numeric_int4, NumericGetDatum(value->val.numeric))) == 3;
    const char *verified_report = canceled ? "notCommitted" : "committed";
    bool first = strcmp(prior, "unknown") == 0;
    if (!first && strcmp(prior, verified_report) != 0)
        ereport(ERROR, (errcode(ERRCODE_INVALID_PARAMETER_VALUE),
                        errmsg("recipient evidence conflicts with the established report")));

    statement_run(&join_run, &claim[1], NULL, 1, SPI_OK_SELECT);
    (void) one_row();
    Datum receipt[] = {claim[0], claim[2], BoolGetDatum(canceled), report->completion,
        report->proof, report->digest, Int32GetDatum(locked->output_bytes)};
    statement_run(&join_receipt, receipt, report->digest ? NULL : "     n ", 1, SPI_OK_SELECT);
    SPITupleTable *saved = SPI_tuptable;
    row = one_row();
    Datum history[] = {claim[1], CStringGetTextDatum("evidence"), claim[4], recipient_name,
        CStringGetTextDatum("record_evidence"), claim[0], claim[2], claim[3],
        field(row, saved->tupdesc, 1), CStringGetTextDatum(verified_report), field(row, saved->tupdesc, 3), credit};
    statement_run(&join_event, history, "         n n", 0, SPI_OK_INSERT);
    Datum discharge[] = {claim[0], history[9]};
    statement_run(&join_discharge, discharge, NULL, 0, SPI_OK_UPDATE);
    if (SPI_processed != 1)
        elog(ERROR, "native tool settlement did not discharge the verified claim");
    history[1] = CStringGetTextDatum("settle");
    history[2] = claim[5];
    history[3] = worker_name;
    history[4] = history[1];
    char history_nulls[] = "            ";
    history_nulls[9] = first ? ' ' : 'n';
    history_nulls[11] = credit_null ? 'n' : ' ';
    statement_run(&join_event, history, history_nulls, 0, SPI_OK_INSERT);
    return saved;
}

static void
write_settled_events(Datum session, Datum execution, Datum operation, Datum completion,
                     int32 last_chunk, int32 chunk_count, enum HarnessExecutionPhase phase, const char *detail)
{
    static SPIPlanPtr reserve, events;
    Oid sequence_types[] = {UUIDOID, INT4OID};
    Datum sequence_args[] = {session, Int32GetDatum(chunk_count + 1 + (phase != HARNESS_PHASE_UNSPECIFIED))};
    run_plan(&reserve, "UPDATE harness.app_session SET latest=latest+$2 WHERE id=$1 RETURNING latest",
             lengthof(sequence_types), sequence_types, sequence_args, NULL, 1, SPI_OK_UPDATE_RETURNING);
    int64 observation = DatumGetInt64(field(one_row(), SPI_tuptable->tupdesc, 1)) - (phase != HARNESS_PHASE_UNSPECIFIED);
    SPI_freetuptable(SPI_tuptable);

    Oid types[] = {UUIDOID,INT8OID,INT8OID,JSONBOID,INT8OID,INT4OID,INT4OID,INT4OID,TEXTOID};
    Datum args[] = {session, execution, operation, completion, Int64GetDatum(observation),
        Int32GetDatum(last_chunk - chunk_count), Int32GetDatum(last_chunk), Int32GetDatum((int32) phase),
        CStringGetTextDatum(detail)};
    run_plan(&events, "INSERT INTO harness.app_event(session,sequence,execution,kind,created_at,operation,"
        "chunk_sequence,channel,outcome,event_text,exit_code,signal,truncated,phase) "
        "SELECT $1,e.sequence,$2,e.kind,pg_catalog.clock_timestamp(),e.operation,e.chunk,e.channel,"
        "e.outcome,e.detail,e.exit_code,e.signal,e.truncated,e.phase FROM ("
        "SELECT $5 - ($7 - c.sequence) - 1, 'tool_output'::text, $3, c.sequence, c.channel,"
        "NULL::integer,NULL::text,NULL::integer,NULL::bigint,NULL::boolean,NULL::integer "
        "FROM harness.app_tool_chunk c WHERE c.operation=$3 AND c.sequence>$6 AND c.sequence<=$7 "
        "UNION ALL SELECT $5, 'tool_observation', $3, $7, NULL, ($4->>'outcome')::integer,"
        "$4->>'detail',($4->>'exit_code')::integer,($4->>'signal')::bigint,($4->>'truncated')::boolean,NULL "
        "UNION ALL SELECT $5+1, 'status', NULL,NULL,NULL,NULL,$9,NULL,NULL,NULL,$8 WHERE $8<>0"
        ") AS e(sequence,kind,operation,chunk,channel,outcome,detail,exit_code,signal,truncated,phase) ORDER BY e.sequence",
        lengthof(types), types, args, NULL, 0, SPI_OK_INSERT);
    if (SPI_processed != (uint64) (chunk_count + 1 + (phase != HARNESS_PHASE_UNSPECIFIED)))
        elog(ERROR, "RELMOOR tool settlement emitted an incomplete event interval");
}

/* The worker only calls this after locking authority and, for a signed join,
 * verifying both the signature and the ordered durable output digest. */
enum HarnessToolResult
finish_tool(const struct HarnessToolRef *ref, const struct LockedGrant *locked,
            const struct ToolReport *report, struct HarnessBeginBuffer *begin, const struct Work *fused)
{
    static SPIPlanPtr save_report, ambiguous_event, save_completion, save_fused, save_chunks,
        clear_residual, observation, epoch_state, context_size, step, append_context;
    Oid save_types[] = {INT8OID,JSONBOID,JSONBOID,JSONBOID,INT4OID,INT4OID,INT4OID};
    Datum save_args[] = {Int64GetDatum(ref->operation), report->completion, report->proof, 0, 0,
        Int32GetDatum(locked->last_chunk), Int32GetDatum(locked->output_bytes)};
    Oid event_types[] = {UUIDOID,INT8OID,INT8OID,INT4OID,JSONBOID};
    pg_uuid_t session;
    Datum event_args[] = {bind_uuid(&session, ref->session), Int64GetDatum(ref->execution), save_args[0],
        Int32GetDatum(locked->last_chunk), report->completion};
    Oid batch_types[] = {INT8OID,INT4OID};
    Oid step_types[] = {INT8OID,TEXTOID};
    Datum step_args[] = {event_args[1], 0};
    Oid append_types[] = {INT8OID,INT4OID,INT4OID};
    SPITupleTable *evidence;
    HeapTuple row;
    TupleDesc desc;
    int32 epoch = 0, prior_count = 0, prior_bytes = 0;
    bool open_others = false, unoffered_others = false;
    enum HarnessExecutionPhase phase = HARNESS_PHASE_UNSPECIFIED;
    const char *detail = "";
    if (!report->proof) {
        Datum message = CStringGetTextDatum("Runner report is unverified; the outstanding effect remains unresolved.");
        Oid ambiguous_types[] = {UUIDOID,INT8OID,INT8OID,INT4OID,TEXTOID};
        event_args[4] = message;
        write_one(&save_report, "UPDATE harness.app_tool SET runner_report=$2,reconciliation_requested=true WHERE operation=$1",
                  2, save_types, save_args, NULL, SPI_OK_UPDATE);
        write_one(&ambiguous_event, "INSERT INTO harness.app_event(session,sequence,execution,kind,created_at,"
            "operation,outcome,chunk_sequence,event_text,truncated) VALUES "
            "($1,harness._app_v2_next_sequence($1),$2,'tool_observation',pg_catalog.clock_timestamp(),$3,6,$4,$5,false)",
            lengthof(ambiguous_types), ambiguous_types, event_args, NULL, SPI_OK_INSERT);
        append_tool_status(event_args[0], event_args[1], HARNESS_PHASE_AMBIGUOUS, message);
        return HARNESS_TOOL_AMBIGUOUS;
    }

    evidence = settle_signed_tool(ref, locked, report);
    save_args[3] = field(evidence->vals[0], evidence->tupdesc, 2);
    if (!locked->cancel) {
        if (report->spans) {
            StringInfoData rendered;
            char digest_hex[64];
            bytea *digest = DatumGetByteaPP(report->digest);
            hex_encode(VARDATA_ANY(digest), sizeof(digest_hex) / 2, digest_hex);
            initStringInfo(&rendered);
            enlargeStringInfo(&rendered, locked->output_bytes + 256);
            size_t size = harness_tool_render_spans(&rendered, report->call, report->completion,
                                                    report->spans, report->span_count);
            session_stage_tool_context(ref->operation, ref->execution, digest_hex, rendered.data, size);
            save_args[4] = Int32GetDatum(size);
            pfree(rendered.data);
        } else {
            save_args[4] = Int32GetDatum(harness_tool_render(NULL, report->call, report->completion, report->output));
        }
    }
    if (fused) {
        write_one(&save_fused, "UPDATE harness.app_tool SET completion=$2,joined_evidence=$3,output_ref=$4,"
            "rendered_bytes=$5,received=true,last_chunk=$6,output_bytes=$7 WHERE operation=$1",
            lengthof(save_types), save_types, save_args, locked->cancel ? "    n  " : NULL, SPI_OK_UPDATE);
        if (fused->chunk_count) {
            Oid types[] = {INT8OID,INT4OID,INT4ARRAYOID,BYTEAARRAYOID};
            Datum args[] = {save_args[0], Int32GetDatum(fused->chunks[0].sequence), 0, 0};
            size_t added_bytes;
            chunk_arrays(fused, &args[2], &added_bytes);
            run_plan(&save_chunks, "INSERT INTO harness.app_tool_chunk(operation,sequence,channel,data) "
                "SELECT $1,$2+b.ord::integer-1,b.channel,b.data "
                "FROM unnest($3,$4) WITH ORDINALITY AS b(channel,data,ord) ORDER BY b.ord",
                lengthof(types), types, args, NULL, 0, SPI_OK_INSERT);
            if (SPI_processed != fused->chunk_count)
                elog(ERROR, "RELMOOR tool settlement lost a validated chunk");
        }
    } else {
        write_one(&save_completion, "UPDATE harness.app_tool SET completion=$2,joined_evidence=$3,output_ref=$4,"
            "rendered_bytes=$5 WHERE operation=$1", 5, save_types, save_args, locked->cancel ? "    n" : NULL, SPI_OK_UPDATE);
    }
    write_one(&clear_residual, "DELETE FROM harness.app_residual WHERE operation=$1", 1, save_types, save_args, NULL, SPI_OK_DELETE);
    if (!fused)
        write_one(&observation, "INSERT INTO harness.app_event(session,sequence,execution,kind,created_at,"
            "operation,outcome,chunk_sequence,event_text,exit_code,signal,truncated) VALUES "
            "($1,harness._app_v2_next_sequence($1),$2,'tool_observation',pg_catalog.clock_timestamp(),$3,"
            "($5->>'outcome')::integer,$4,$5->>'detail',($5->>'exit_code')::integer,($5->>'signal')::bigint,($5->>'truncated')::boolean)",
            lengthof(event_types), event_types, event_args, NULL, SPI_OK_INSERT);

    select_plan(&epoch_state,
        "SELECT e.epoch, e.item_count, e.context_bytes, "
        "EXISTS (SELECT 1 FROM harness.app_tool t WHERE (t.execution,t.epoch)=(e.id,e.epoch) AND t.operation IS NOT NULL AND t.completion IS NULL), "
        "EXISTS (SELECT 1 FROM harness.app_tool t WHERE (t.execution,t.epoch)=(e.id,e.epoch) AND t.operation IS NULL AND t.completion IS NULL) "
        "FROM harness.app_execution e WHERE e.id=$1",
        1, &step_types[0], &event_args[1], NULL, 1);
    row = one_row(); desc = SPI_tuptable->tupdesc;
    epoch = DatumGetInt32(field(row, desc, 1));
    prior_count = DatumGetInt32(field(row, desc, 2));
    prior_bytes = DatumGetInt32(field(row, desc, 3));
    open_others = DatumGetBool(field(row, desc, 4));
    unoffered_others = DatumGetBool(field(row, desc, 5));
    SPI_freetuptable(SPI_tuptable);

    /* M4.1 safety invariant: while any sibling tool in this epoch remains open,
     * never resume, fail, or finish canceling the turn. */
    if (open_others)
        goto settled;

    if (locked->cancel) {
        step_args[1] = CStringGetTextDatum("cancel");
        select_plan(&step, "SELECT harness._app_v2_step($1,$2)", lengthof(step_types), step_types, step_args, NULL, 1);
        SPI_freetuptable(SPI_tuptable);
        phase = HARNESS_PHASE_CANCELED;
        detail = "Outstanding tool fenced and drained; committed effects are not undone.";
        goto settled;
    }

    if (unoffered_others) {
        step_args[1] = CStringGetTextDatum("next");
        select_plan(&step, "SELECT harness._app_v2_step($1,$2)", lengthof(step_types), step_types, step_args, NULL, 1);
        SPI_freetuptable(SPI_tuptable);
        goto settled;
    }

    Datum batch_args[] = {event_args[1], Int32GetDatum(epoch)};
    select_plan(&context_size,
        "SELECT count(*)::integer, count(rendered_bytes)::integer, coalesce(sum(rendered_bytes + 2),0) "
        "FROM harness.app_tool WHERE (execution,epoch)=($1,$2)",
        lengthof(batch_types), batch_types, batch_args, NULL, 1);
    row = one_row(); desc = SPI_tuptable->tupdesc;
    int32 count = DatumGetInt32(field(row, desc, 1));
    if (count != DatumGetInt32(field(row, desc, 2)))
        elog(ERROR, "RELMOOR epoch closed without a rendered tool result");
    int64 total = prior_bytes + DatumGetInt64(field(row, desc, 3));
    SPI_freetuptable(SPI_tuptable);

    if (total > HARNESS_CONTEXT_BYTES) {
        harness_managed_step(event_args[1], "fail", 0, NULL, false);
        phase = HARNESS_PHASE_FAILED;
        detail = "Tool settled, but its observation exceeds the bounded conversation context.";
    } else {
        Datum args[] = {event_args[1], Int32GetDatum(epoch), Int32GetDatum(prior_count)};
        run_plan(&append_context,
            "INSERT INTO harness.app_context_item(execution,ordinal,epoch,source,item,byte_len) "
            "SELECT $1,$3+ordinal,$2,'tool',output_ref || '{\"type\":\"core3_tool_output_ref\"}'::jsonb,rendered_bytes "
            "FROM harness.app_tool WHERE (execution,epoch)=($1,$2) ORDER BY ordinal",
            lengthof(append_types), append_types, args, NULL, 0, SPI_OK_INSERT);
        const struct HarnessResumeContext context = {prior_count + count, (int32) total};
        if (!session_try_resume(ref->execution, begin, &context, fused != NULL))
            harness_managed_step(event_args[1], "resume", 0, &context, false);
        else if (fused)
            phase = HARNESS_PHASE_INFERENCING;
    }

settled:
    if (fused)
        write_settled_events(event_args[0], event_args[1], event_args[2], report->completion,
                             locked->last_chunk, (int32) fused->chunk_count, phase, detail);
    else if (phase != HARNESS_PHASE_UNSPECIFIED)
        append_tool_status(event_args[0], event_args[1], phase, CStringGetTextDatum(detail));
    SPI_freetuptable(evidence);
    return HARNESS_TOOL_SETTLED;
}
