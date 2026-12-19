#include "postgres.h"

#include "catalog/pg_type_d.h"
#include "executor/spi.h"
#include "fmgr.h"
#include "miscadmin.h"
#include "utils/acl.h"
#include "utils/builtins.h"
#include "utils/inval.h"
#include "utils/jsonb.h"
#include "utils/syscache.h"

#include "pg/principal.h"

PG_FUNCTION_INFO_V1(harness_app_transition);
PG_FUNCTION_INFO_V1(harness_app_v2_step);

static const char *const principal_names[HARNESS_APP_PRINCIPALS] = {
    "harness_app_controller", "harness_app_worker", "harness_app_recipient"
};
static Oid principals[HARNESS_APP_PRINCIPALS];
static uint64 principal_epochs[HARNESS_APP_PRINCIPALS];
static bool registered;

static void
invalidate_principals(Datum arg, SysCacheIdentifier cacheid, uint32 hashvalue)
{
    (void) arg;
    (void) cacheid;
    (void) hashvalue;
    memset(principals, 0, sizeof(principals));
}

Oid
harness_app_principal_oid(enum HarnessAppPrincipal principal)
{
    Oid oid;
    Assert(principal >= 0 && principal < HARNESS_APP_PRINCIPALS);
    if (!registered)
    {
        CacheRegisterSyscacheCallback(AUTHNAME, invalidate_principals, (Datum) 0);
        CacheRegisterSyscacheCallback(AUTHOID, invalidate_principals, (Datum) 0);
        registered = true;
    }
    oid = principals[principal];
    if (!OidIsValid(oid))
    {
        oid = get_role_oid(principal_names[principal], true);
        ++principal_epochs[principal];
        if (OidIsValid(oid) && !superuser_arg(oid))
            principals[principal] = oid;
    }
    return oid;
}

struct Transition
{
    const char *name;
    enum HarnessAppPrincipal principal;
    const char *sql;
    SPIPlanPtr plan;
    uint64 epoch;
};
static struct Transition transitions[] = {
    {"publish", HARNESS_APP_CONTROLLER, "SELECT harness.publish($1)", NULL, 0},
    {"admit", HARNESS_APP_CONTROLLER, "SELECT harness._admit_application($1)", NULL, 0},
    {"step", HARNESS_APP_CONTROLLER, "SELECT harness._step_application($1)", NULL, 0},
    {"claim", HARNESS_APP_WORKER, "SELECT harness.claim($1)", NULL, 0},
    {"dispatch", HARNESS_APP_WORKER, "SELECT harness.dispatch($1)", NULL, 0},
    {"record_evidence", HARNESS_APP_RECIPIENT, "SELECT harness.record_evidence($1)", NULL, 0},
    {"settle", HARNESS_APP_WORKER, "SELECT harness.settle($1)", NULL, 0},
};

Datum
harness_app_transition(PG_FUNCTION_ARGS)
{
    Oid original = GetSessionUserId();
    Oid actor;
    const char *name;
    struct Transition *transition = NULL;
    Datum result = 0;

    if (original != GetUserId() || !superuser_arg(original) || InLocalUserIdChange())
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("RELMOOR application transition requires its install superuser")));
    name = text_to_cstring(PG_GETARG_TEXT_PP(0));
    for (unsigned i = 0; i < lengthof(transitions); ++i)
        if (strcmp(name, transitions[i].name) == 0)
        {
            transition = &transitions[i];
            break;
        }
    if (!transition)
        ereport(ERROR, (errcode(ERRCODE_INVALID_PARAMETER_VALUE), errmsg("unknown RELMOOR application transition")));
    actor = harness_app_principal_oid(transition->principal);
    if (!OidIsValid(actor))
        ereport(ERROR, (errcode(ERRCODE_UNDEFINED_OBJECT), errmsg("RELMOOR application principal does not exist")));
    if (superuser_arg(actor))
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("RELMOOR application principal cannot be a superuser")));
    PG_TRY();
    {
        Oid type = JSONBOID;
        Datum request = PG_GETARG_DATUM(1);
        Datum value;
        if (SPI_connect() != SPI_OK_CONNECT)
            elog(ERROR, "RELMOOR application transition could not connect SPI");
        SetSessionAuthorization(actor, false);
        if (transition->plan && transition->epoch != principal_epochs[transition->principal])
        {
            SPI_freeplan(transition->plan);
            transition->plan = NULL;
        }
        if (!transition->plan)
        {
            SPIPlanPtr plan = SPI_prepare(transition->sql, 1, &type);
            if (!plan || SPI_keepplan(plan) != 0)
                elog(ERROR, "RELMOOR application transition could not prepare SPI plan");
            transition->plan = plan;
            transition->epoch = principal_epochs[transition->principal];
        }
        value = harness_pg_spi_value(SPI_execute_plan(transition->plan, &request, NULL, false, 1));
        result = SPI_datumTransfer(value, false, -1);
        if (SPI_finish() != SPI_OK_FINISH)
            elog(ERROR, "RELMOOR application transition could not finish SPI");
        SetSessionAuthorization(original, true);
    }
    PG_CATCH();
    {
        SetSessionAuthorization(original, true);
        PG_RE_THROW();
    }
    PG_END_TRY();
    return result;
}

Datum
harness_app_v2_step(PG_FUNCTION_ARGS)
{
    static SPIPlanPtr plan;
    static uint64 epoch;
    Oid original = GetSessionUserId();
    Oid actor = harness_app_principal_oid(HARNESS_APP_CONTROLLER);
    Oid types[] = {INT8OID, TEXTOID};
    Datum args[] = {PG_GETARG_DATUM(0), PG_GETARG_DATUM(1)};
    volatile int64 operation = 0;

    if (original != GetUserId() || !superuser_arg(original) || InLocalUserIdChange() ||
        !OidIsValid(actor) || superuser_arg(actor))
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
                        errmsg("RELMOOR step requires its install superuser and a private controller")));
    PG_TRY();
    {
        if (SPI_connect() != SPI_OK_CONNECT)
            elog(ERROR, "RELMOOR step could not connect SPI");
        SetSessionAuthorization(actor, false);
        if (plan && epoch != principal_epochs[HARNESS_APP_CONTROLLER])
        {
            SPI_freeplan(plan);
            plan = NULL;
        }
        if (!plan)
        {
            SPIPlanPtr prepared = SPI_prepare("SELECT harness._app_v2_apply_step($1,$2)", lengthof(types), types);
            if (!prepared || SPI_keepplan(prepared) != 0)
                elog(ERROR, "RELMOOR step could not prepare its transition");
            plan = prepared;
            epoch = principal_epochs[HARNESS_APP_CONTROLLER];
        }
        operation = DatumGetInt64(harness_pg_spi_value(SPI_execute_plan(plan, args, NULL, false, 1)));
        if (SPI_finish() != SPI_OK_FINISH)
            elog(ERROR, "RELMOOR step could not finish SPI");
        SetSessionAuthorization(original, true);
    }
    PG_CATCH();
    {
        SetSessionAuthorization(original, true);
        PG_RE_THROW();
    }
    PG_END_TRY();
    PG_RETURN_INT64(operation);
}
