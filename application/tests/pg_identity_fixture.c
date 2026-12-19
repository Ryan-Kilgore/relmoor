#include "postgres.h"
#include "fmgr.h"
#include "miscadmin.h"
#include "utils/uuid.h"

#include "pg/credential.h"
#include "pg/identity_db.h"

PG_FUNCTION_INFO_V1(harness_app_v2_fixture_verifier);
Datum
harness_app_v2_fixture_verifier(PG_FUNCTION_ARGS)
{
    if (!superuser())
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("RELMOOR verifier fixture requires superuser")));
    PG_RETURN_INT64((int64) harness_identity_fixture_stamp(PG_GETARG_UUID_P(0)->data));
}

PG_FUNCTION_INFO_V1(harness_fixture_credential_plans);
Datum
harness_fixture_credential_plans(PG_FUNCTION_ARGS)
{
    (void) fcinfo;
    harness_credential_fixture_verify_plans();
    PG_RETURN_VOID();
}
