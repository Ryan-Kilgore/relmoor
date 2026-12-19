#include "postgres.h"

#include "access/xact.h"
#include "catalog/pg_type_d.h"
#include "mb/pg_wchar.h"
#include "utils/builtins.h"
#include "utils/guc.h"
#include "utils/snapmgr.h"

#include "pg/catalog_decode.h"
#include "pg/credential.h"
#include "pg/identity.h"
#include "pg/identity_db.h"
#include "pg/statement.h"

StaticAssertDecl(sizeof(struct HarnessCredential) <= HARNESS_CREDENTIAL_JOB_MAX,
                 "RELMOOR credential transfer exceeds its lane");

void
harness_credential_cleanse(struct HarnessCredential *value)
{
    if (value)
        explicit_bzero(value, sizeof(*value));
}

static void
read_credential_text(HeapTuple tuple, TupleDesc desc, int col, char *out, size_t capacity, bool optional)
{
    bool isnull;
    Datum value = SPI_getbinval(tuple, desc, col, &isnull);
    text *raw;
    text *data;
    int size;
    bool valid;
    if (isnull)
    {
        if (!optional)
            elog(ERROR, "RELMOOR credential field missing");
        return;
    }
    raw = (text *) DatumGetPointer(value);
    data = DatumGetTextPP(value);
    size = VARSIZE_ANY_EXHDR(data);
    valid = size >= 0 && (size_t) size < capacity && memchr(VARDATA_ANY(data), 0, (size_t) size) == NULL;
    if (valid)
    {
        memcpy(out, VARDATA_ANY(data), (size_t) size);
        out[size] = '\0';
    }
    /* DestSPI copies its heap tuple; detoast copies, if any, are ours too.
     * Do not follow or erase a TOAST pointer in persistent storage. */
    if (size > 0)
        explicit_bzero(VARDATA_ANY(data), (size_t) size);
    if (data != raw)
    {
        if (!VARATT_IS_EXTERNAL(raw))
            explicit_bzero(VARDATA_ANY(raw), VARSIZE_ANY_EXHDR(raw));
        pfree(data);
    }
    if (!valid)
        elog(ERROR, "RELMOOR credential field exceeds its transfer bound");
}

static void
read_credential(struct HarnessCredential *out, const pg_uuid_t *owner)
{
    HeapTuple tuple = SPI_tuptable->vals[0];
    TupleDesc desc = SPI_tuptable->tupdesc;
    int32 provider_kind;
    int64 expires, earliest_refresh;
    memcpy(out->owner, owner->data, sizeof(out->owner));
    if (!copy_uuid(tuple, desc, 1, out->credential_id))
        elog(ERROR, "RELMOOR credential identity missing");
    out->credential_version = nullable_positive(tuple, desc, 2);
    provider_kind = DatumGetInt32(required(tuple, desc, 3));
    if (!out->credential_version || provider_kind < HARNESS_CREDENTIAL_OAUTH_CODEX ||
        provider_kind > HARNESS_CREDENTIAL_OPENAI_COMPATIBLE)
        elog(ERROR, "RELMOOR credential identity invalid");
    out->provider_kind = provider_kind;
    (void) copy_uuid(tuple, desc, 4, out->ca_bundle_id);
    expires = DatumGetInt64(required(tuple, desc, 5));
    earliest_refresh = DatumGetInt64(required(tuple, desc, 6));
    if (expires < 0 || earliest_refresh < 0)
        elog(ERROR, "RELMOOR credential timestamp invalid");
    out->expires = (uint64_t) expires;
    out->earliest_refresh = (uint64_t) earliest_refresh;
#define READ(col, field) read_credential_text(tuple, desc, col, out->field, sizeof(out->field), false)
    READ(7, base_url);
    READ(8, subject);
    READ(9, email);
    READ(10, oauth_client);
    READ(11, scope);
    READ(12, id_token);
    READ(13, access_token);
    READ(14, refresh_token);
    READ(15, bearer);
#undef READ
    read_credential_text(tuple, desc, 16, out->ca_pem, sizeof(out->ca_pem), !uuid_present(out->ca_bundle_id));
}

#define CREDENTIAL_SELECT \
    "SELECT c.credential_id,c.credential_version," \
    " CASE c.provider_kind WHEN 'oauth_codex' THEN 1 WHEN 'openai_compatible' THEN 2 END," \
    " c.ca_bundle_id,c.expires,c.earliest_refresh,c.base_url,c.subject,c.email,c.oauth_client,c.scope," \
    " c.id_token,c.access_token,c.refresh_token,c.bearer,ca.pem" \
    " FROM harness.app_v2_credential c LEFT JOIN harness.app_v2_ca_bundle ca" \
    " ON ca.owner=c.owner AND ca.ca_bundle_id=c.ca_bundle_id WHERE c.owner=$1 AND "

RETAINED_STATEMENT(by_id, CURSOR_OPT_GENERIC_PLAN,
    CREDENTIAL_SELECT "c.credential_id=$2",
    UUIDOID, UUIDOID);
RETAINED_STATEMENT(by_default, CURSOR_OPT_GENERIC_PLAN,
    CREDENTIAL_SELECT "c.is_default",
    UUIDOID);
RETAINED_STATEMENT(update, CURSOR_OPT_GENERIC_PLAN,
    "UPDATE harness.app_v2_credential SET credential_version=credential_version+1,"
    " subject=$4,email=$5,oauth_client=$6,scope=$7,id_token=$8,access_token=$9,refresh_token=$10,"
    " expires=$11,earliest_refresh=$12 "
    "WHERE owner=$1 AND credential_id=$2 AND credential_version=$3 AND provider_kind='oauth_codex' "
    "AND (subject='' OR subject=$4) AND (oauth_client='' OR oauth_client=$6) RETURNING credential_version",
    UUIDOID, UUIDOID, INT8OID, TEXTOID, TEXTOID, TEXTOID, TEXTOID, TEXTOID, TEXTOID, TEXTOID, INT8OID, INT8OID);

/* A session override takes precedence over SPI cursor options at execution. */
static void
credential_plan_policy(void)
{
    set_config_option("plan_cache_mode", "force_generic_plan", PGC_USERSET, PGC_S_SESSION,
                      GUC_ACTION_LOCAL, true, 0, false);
}

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
void
harness_credential_fixture_verify_plans(void)
{
    /* Run the product statements with synthetic parameters and inspect the
     * actual plans selected by SPI. An absent owner makes the CAS a no-op. */
    pg_uuid_t absent = {0};
    Datum dummy = CStringGetTextDatum("fixture");
    Datum values[] = {UUIDPGetDatum(&absent), UUIDPGetDatum(&absent), Int64GetDatum(1),
        dummy, dummy, dummy, dummy, dummy, dummy, dummy, Int64GetDatum(0), Int64GetDatum(0)};
    HarnessStatement *statements[] = {&by_id, &by_default, &update};
    spi_connect();
    credential_plan_policy();
    for (unsigned i = 0; i < lengthof(statements); ++i) {
        HarnessStatement *s = statements[i];
        CachedPlanSource *source = linitial(SPI_plan_get_plan_sources(statement_plan(s)));
        int64 generic = source->num_generic_plans;
        int64 custom = source->num_custom_plans;
        int rc = statement_execute(s, values, NULL, s != &update, 1);
        if (rc != (s == &update ? SPI_OK_UPDATE_RETURNING : SPI_OK_SELECT) ||
            source->num_generic_plans != generic + 1 || source->num_custom_plans != custom)
            elog(ERROR, "credential statement did not execute a generic plan");
        SPI_freetuptable(SPI_tuptable);
    }
    spi_finish();
}
#endif

int
harness_credential_load(const uint8_t owner[16], const uint8_t credential_id[16], struct HarnessCredential *out)
{
    MemoryContext caller = CurrentMemoryContext;
    volatile int status = HARNESS_CREDENTIAL_ABORTED;
    pg_uuid_t owner_id, requested;
    bool valid_owner, explicit_id;
    if (!out)
        return HARNESS_CREDENTIAL_INVALID;
    valid_owner = uuid_present(owner);
    explicit_id = uuid_present(credential_id);
    if (valid_owner)
        memcpy(owner_id.data, owner, 16);
    if (explicit_id)
        memcpy(requested.data, credential_id, 16);
    harness_credential_cleanse(out);
    if (!valid_owner)
        return HARNESS_CREDENTIAL_INVALID;
    if (!harness_identity_db_can_transact())
        return HARNESS_CREDENTIAL_UNUSABLE;

    PG_TRY();
    {
        Datum values[] = {UUIDPGetDatum(&owner_id), UUIDPGetDatum(&requested)};
        int result;
        StartTransactionCommand();
        credential_plan_policy();
        PushActiveSnapshot(GetTransactionSnapshot());
        spi_connect();
        if (explicit_id)
            result = statement_execute(&by_id, values, NULL, true, 1);
        else
            result = statement_execute(&by_default, values, NULL, true, 1);
        if (result != SPI_OK_SELECT)
            elog(ERROR, "RELMOOR credential lookup failed");
        if (SPI_processed)
            read_credential(out, &owner_id);
        spi_finish();
        PopActiveSnapshot();
        CommitTransactionCommand();
        status = out->credential_version ? HARNESS_CREDENTIAL_OK : HARNESS_CREDENTIAL_MISSING;
    }
    PG_CATCH();
    {
        harness_credential_cleanse(out);
        harness_identity_db_abort(caller);
    }
    PG_END_TRY();
    MemoryContextSwitchTo(caller);
    return harness_identity_recovery_failed() ? HARNESS_CREDENTIAL_UNUSABLE : status;
}

#undef CREDENTIAL_SELECT

static void
cleanse_arguments(text *volatile *args, size_t count)
{
    for (size_t i = 0; i < count; ++i)
    {
        if (args[i])
        {
            explicit_bzero(VARDATA(args[i]), VARSIZE(args[i]) - VARHDRSZ);
            args[i] = NULL;
        }
    }
}

int
harness_credential_update(const struct HarnessCredential *value, uint64_t expected_version, uint64_t *out_version)
{
    MemoryContext caller = CurrentMemoryContext;
    volatile int status = HARNESS_CREDENTIAL_ABORTED;
    pg_uuid_t ids[2];
    text *volatile args[7] = {NULL};
    size_t sizes[lengthof(args)];
    uint64_t supplied_version = value ? value->credential_version : 0;
    if (!out_version)
        return HARNESS_CREDENTIAL_INVALID;
    *out_version = 0;
    if (!value || !uuid_present(value->owner) || !uuid_present(value->credential_id) ||
        !expected_version || expected_version >= INT64_MAX || supplied_version != expected_version ||
        value->provider_kind != HARNESS_CREDENTIAL_OAUTH_CODEX ||
        value->expires > INT64_MAX || value->earliest_refresh > INT64_MAX)
        return HARNESS_CREDENTIAL_INVALID;
    if (!harness_identity_db_can_transact())
        return HARNESS_CREDENTIAL_UNUSABLE;

#define FIELD(name) {value->name, sizeof(value->name)}
    const struct { const char *data; size_t capacity; } fields[] = {
        FIELD(subject), FIELD(email), FIELD(oauth_client), FIELD(scope),
        FIELD(id_token), FIELD(access_token), FIELD(refresh_token)
    };
#undef FIELD
    StaticAssertDecl(lengthof(fields) == lengthof(args), "RELMOOR credential SQL argument count");
    for (size_t i = 0; i < lengthof(fields); ++i)
    {
        sizes[i] = strnlen(fields[i].data, fields[i].capacity);
        if (sizes[i] == fields[i].capacity || !pg_verify_mbstr(PG_UTF8, fields[i].data, sizes[i], true))
            return HARNESS_CREDENTIAL_INVALID;
    }
    memcpy(ids[0].data, value->owner, 16);
    memcpy(ids[1].data, value->credential_id, 16);

    PG_TRY();
    {
        Datum values[] = {UUIDPGetDatum(&ids[0]), UUIDPGetDatum(&ids[1]), Int64GetDatum(expected_version),
                          0, 0, 0, 0, 0, 0, 0, Int64GetDatum(value->expires), Int64GetDatum(value->earliest_refresh)};
        uint64_t next = 0;
        StartTransactionCommand();
        credential_plan_policy();
        PushActiveSnapshot(GetTransactionSnapshot());
        ForceSyncCommit();
        spi_connect();
        for (size_t i = 0; i < lengthof(fields); ++i)
        {
            args[i] = cstring_to_text_with_len(fields[i].data, sizes[i]);
            values[3 + i] = PointerGetDatum(args[i]);
        }
        if (statement_execute(&update, values, NULL, false, 1) != SPI_OK_UPDATE_RETURNING)
            elog(ERROR, "RELMOOR credential CAS failed");
        if (SPI_processed)
        {
            next = nullable_positive(SPI_tuptable->vals[0], SPI_tuptable->tupdesc, 1);
            if (next != expected_version + 1)
                elog(ERROR, "RELMOOR credential CAS returned an invalid version");
        }
        cleanse_arguments(args, lengthof(args));
        spi_finish();
        PopActiveSnapshot();
        CommitTransactionCommand();
        *out_version = next;
        status = next ? HARNESS_CREDENTIAL_OK : HARNESS_CREDENTIAL_STALE;
    }
    PG_CATCH();
    {
        cleanse_arguments(args, lengthof(args));
        harness_identity_db_abort(caller);
    }
    PG_END_TRY();
    MemoryContextSwitchTo(caller);
    return harness_identity_recovery_failed() ? HARNESS_CREDENTIAL_UNUSABLE : status;
}
