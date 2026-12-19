#include "pg/session_internal.h"
#include "pg/statement.h"
#include "pg/principal.h"
#include "miscadmin.h"

PG_FUNCTION_INFO_V1(harness_app_v2_apply_step);

static struct Row
step_row(HarnessStatement *plan, Datum *args, const char *nulls)
{
    statement_run(plan, args, nulls, 2, SPI_OK_SELECT);
    if (SPI_processed == 0)
        ereport(ERROR, (errcode(ERRCODE_NO_DATA_FOUND), errmsg("managed transition row missing")));
    if (SPI_processed != 1)
        ereport(ERROR, (errcode(ERRCODE_TOO_MANY_ROWS), errmsg("ambiguous managed transition")));
    return session_row(0);
}

static int64
apply_step(Datum run, Datum command, Oid actor_override, int32 epoch_after,
           const struct HarnessResumeContext *context, bool infer_after)
{
    /* Keep the capability check in the execution snapshot and gate the row
     * lock on the same private controller accepted by _require. */
    RETAINED_STATEMENT(execution, CURSOR_OPT_GENERIC_PLAN,
        "WITH principal AS MATERIALIZED ("
        " SELECT (SELECT p.role_id FROM harness.principal p WHERE p.kind='controller' AND p.role_id="
        "   coalesce($2,(SELECT r.oid FROM pg_catalog.pg_roles r WHERE r.rolname=session_user))) AS actor"
        ") SELECT e.epoch,e.state,e.state IN ('doing','canceling'),principal.actor,"
        "principal.actor='harness_app_controller'::regrole::oid "
        "FROM principal LEFT JOIN LATERAL ("
        " SELECT epoch,state FROM harness.app_execution"
        " WHERE id=$1 AND v2 AND principal.actor='harness_app_controller'::regrole::oid"
        " FOR NO KEY UPDATE"
        ") e ON true", INT8OID,OIDOID);
    RETAINED_STATEMENT(ledger, CURSOR_OPT_GENERIC_PLAN,
        "SELECT revision, parent IS NULL AND status='running' AND "
        "(SELECT d.name='harness.application' AND d.managed_controller='harness_app_controller'::regrole::oid "
        " FROM harness.definition d WHERE d.id=r.revision) "
        "FROM harness.run r WHERE id=$1 FOR NO KEY UPDATE", INT8OID);
    RETAINED_STATEMENT(edge, CURSOR_OPT_GENERIC_PLAN,
        "SELECT ordinal,to_node,spec,guard IS NULL AND kind IN ('move','effect','finish'),"
        "kind='effect',kind='finish',from_node<>to_node,command IN ('next','resume','fail','cancel'),command='resume' "
        "FROM harness.edge WHERE revision=$1 AND from_node=$2 AND command=$3", INT8OID,TEXTOID,TEXTOID);
    RETAINED_STATEMENT(obligations, CURSOR_OPT_GENERIC_PLAN,
        "SELECT EXISTS (SELECT FROM harness.app_tool t "
        " WHERE (t.execution,t.epoch)=($1,$2) AND t.operation IS NOT NULL AND "
        " (t.completion IS NULL OR (SELECT obligation FROM harness.operation WHERE id=t.operation) "
        " IS DISTINCT FROM 'discharged' OR EXISTS "
        " (SELECT FROM harness.app_residual r WHERE r.operation=t.operation))),"
        "$3 AND EXISTS (SELECT FROM harness.app_tool WHERE (execution,epoch)=($1,$2) AND completion IS NULL)",
        INT8OID,INT4OID,BOOLOID);
    RETAINED_STATEMENT(effect, CURSOR_OPT_GENERIC_PLAN,
        "WITH op AS MATERIALIZED (SELECT nextval('harness.operation_id_seq') AS id) "
        "INSERT INTO harness.operation(id,run,recipient,key,payload,capabilities) "
        "SELECT id,$1,$2->>'recipient','@harness/'||id,$2->'payload',$2->'capabilities' FROM op RETURNING id",
        INT8OID,JSONBOID);
    RETAINED_STATEMENT(move, CURSOR_OPT_GENERIC_PLAN,
        "UPDATE harness.app_execution SET state=$2,epoch=coalesce($3,epoch),"
        "item_count=coalesce($4,item_count),context_bytes=coalesce($5,context_bytes) WHERE id=$1",
        INT8OID,TEXTOID,INT4OID,INT4OID,INT4OID);
    RETAINED_STATEMENT(finish, CURSOR_OPT_GENERIC_PLAN,
        "UPDATE harness.run SET status='done' WHERE id=$1", INT8OID);
    /* The ledger lookup above the mutation acquires the same run-row lock as
     * _append. Read the prior event in this statement's fresh SPI snapshot. */
    RETAINED_STATEMENT(append, CURSOR_OPT_GENERIC_PLAN,
        "INSERT INTO harness.history(run,prior,kind,actor,actor_name,command,operation,edge,node_after,status_after) "
        "VALUES ($1,(SELECT id FROM harness.history WHERE run=$1 ORDER BY id DESC LIMIT 1),"
        "'step',$7,(SELECT rolname FROM pg_catalog.pg_roles WHERE oid=$7),$2,$3,$4,$5,$6)",
        INT8OID,TEXTOID,INT8OID,INT8OID,TEXTOID,TEXTOID,OIDOID);
    Datum operation = 0;
    Datum lock_args[] = {run, ObjectIdGetDatum(actor_override)};
    char lock_nulls[] = {' ', OidIsValid(actor_override) ? ' ' : 'n'};
    /* Lock execution before ledger, matching admission, settlement and cancel.
     * SPI owns these tuples and their text/jsonb datums until SPI_finish. */
    struct Row ex = step_row(&execution, lock_args, lock_nulls);
    bool missing;
    Datum actor = session_get(ex, 4, &missing);
    if (missing)
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("harness controller capability required")));
    if (!session_flag(ex, 5))
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("application controller required")));
    Datum epoch = session_get(ex, 1, &missing);
    if (missing)
        ereport(ERROR, (errcode(ERRCODE_NO_DATA_FOUND), errmsg("managed transition row missing")));

    struct Row managed = step_row(&ledger, &run, NULL);
    if (!session_flag(managed, 2))
        ereport(ERROR, (errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE), errmsg("invalid managed application run")));
    Datum key[] = {session_required(managed, 1), session_required(ex, 2), command};
    struct Row transition = step_row(&edge, key, NULL);
    if (!session_flag(transition, 4))
        ereport(ERROR, (errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE), errmsg("invalid managed application transition")));
    if (session_flag(ex, 3) && session_flag(transition, 8)) {
        Datum args[] = {run, epoch, session_required(transition, 9)};
        struct Row pending = step_row(&obligations, args, NULL);
        if (session_flag(pending, 1))
            ereport(ERROR, (errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE), errmsg("application tool obligation is not discharged")));
        if (session_flag(pending, 2))
            ereport(ERROR, (errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE), errmsg("cannot resume turn with unsettled tool calls")));
    }
    bool issue = session_flag(transition, 5), done = session_flag(transition, 6);
    Datum node = session_required(transition, 2);
    if (issue) {
        Datum args[] = {run, session_required(transition, 3)};
        statement_run(&effect, args, NULL, 1, SPI_OK_INSERT_RETURNING);
        operation = session_required(session_row(0), 1);
    }
    Datum append_args[] = {run, command, operation, session_required(transition, 1), node,
                    CStringGetTextDatum(done ? "done" : "running"), actor};
    char append_nulls[] = {' ', ' ', issue ? ' ' : 'n', ' ', ' ', ' ', ' '};
    bool moved = session_flag(transition, 7);
    if (infer_after)
    {
        Datum infer = CStringGetTextDatum("infer");
        Datum next_key[] = {key[0], node, infer};
        struct Row next = step_row(&edge, next_key, NULL);
        if (!moved || issue || done || !session_flag(next, 4) || session_flag(next, 5) ||
            session_flag(next, 6) || !session_flag(next, 7))
            elog(ERROR, "invalid fused managed inference edges");
        statement_run(&append, append_args, append_nulls, 0, SPI_OK_INSERT);
        node = session_required(next, 2);
        append_args[1] = infer;
        append_args[3] = session_required(next, 1);
        append_args[4] = node;
    }
    if (moved)
    {
        Datum args[] = {run, node, Int32GetDatum(epoch_after),
            Int32GetDatum(context ? context->count : 0), Int32GetDatum(context ? context->bytes : 0)};
        char nulls[] = {' ', ' ', epoch_after ? ' ' : 'n', context ? ' ' : 'n', context ? ' ' : 'n'};
        statement_run(&move, args, nulls, 0, SPI_OK_UPDATE);
    }
    if (done)
        statement_run(&finish, &run, NULL, 0, SPI_OK_UPDATE);
    statement_run(&append, append_args, append_nulls, 0, SPI_OK_INSERT);
    return issue ? DatumGetInt64(operation) : 0;
}

void
harness_managed_step(Datum run, const char *command, int32 epoch, const struct HarnessResumeContext *context,
                     bool infer_after)
{
    Oid original = GetSessionUserId();
    Oid actor = harness_app_principal_oid(HARNESS_APP_CONTROLLER);
    if (original != GetUserId() || !superuser_arg(original) || InLocalUserIdChange() ||
        !OidIsValid(actor) || superuser_arg(actor))
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
                        errmsg("RELMOOR step requires its install superuser and a private controller")));
    (void) apply_step(run, CStringGetTextDatum(command), actor, epoch, context, infer_after);
}

Datum
harness_app_v2_apply_step(PG_FUNCTION_ARGS)
{
    if (PG_ARGISNULL(0) || PG_ARGISNULL(1))
        ereport(ERROR, (errcode(ERRCODE_NO_DATA_FOUND), errmsg("managed transition row missing")));
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "cannot connect SPI for managed transition");
    int64 operation = apply_step(PG_GETARG_DATUM(0), PG_GETARG_DATUM(1), InvalidOid, 0, NULL, false);
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "cannot finish managed transition");
    PG_RETURN_INT64(operation);
}
