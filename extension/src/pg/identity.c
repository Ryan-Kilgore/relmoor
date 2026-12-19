#include "postgres.h"

#include "access/htup_details.h"
#include "access/xact.h"
#include "catalog/pg_type_d.h"
#include "commands/trigger.h"
#include "executor/spi.h"
#include "fmgr.h"
#include "miscadmin.h"
#include "nodes/parsenodes.h"
#include "port/pg_bitutils.h"
#include "storage/ipc.h"
#include "storage/latch.h"
#include "storage/lock.h"
#include "storage/proc.h"
#include "storage/shmem.h"
#include "storage/spin.h"
#include "utils/builtins.h"
#include "utils/guc.h"
#include "utils/memutils.h"
#include "utils/snapmgr.h"
#include "utils/uuid.h"

#include "pg/identity.h"
#include "pg/identity_db.h"
#include "pg/catalog_decode.h"
#include "pg/spi.h"
#include "pg/statement.h"

#define BINDING_LOCK_KEY UINT64CONST(4859972357858807)

PG_FUNCTION_INFO_V1(harness_app_v2_identity_invalidate);
PG_FUNCTION_INFO_V1(harness_app_v2_identity_sync_commit);
PG_FUNCTION_INFO_V1(harness_app_v2_identity_write_lock);

StaticAssertDecl(sizeof(pg_uuid_t) == 16, "RELMOOR UUID transfer layout");

struct VerifierBank {
    uint64_t occupied;
    struct HarnessBinding rows[HARNESS_BINDINGS_MAX];
};

/* Only the leased DB backend writes banks. It builds in the inactive bank
 * outside the spinlock. Readers copy a single row, not a bank or pointer.
 * The operator only invalidates the publication stamp, never either bank. */
static struct IdentityMemory {
    slock_t publication;
    ProcNumber db_proc, io_proc;
    Oid db_oid;
    uint64_t generation, serial, stamp;
    unsigned bank;
    struct VerifierBank banks[2];
} *shared;

static uint64_t local_generation;
static bool local_io, exit_registered, recovery_failed;
static bool mutation_pending, callbacks_registered;
static int active_associations, draining_associations, attachments, tool_exchanges;

static void
request_identity_memory(void *arg)
{
    (void) arg;
    ShmemRequestStruct(.name = "RELMOOR verifier", .size = sizeof(*shared), .ptr = (void **) &shared);
}

static void
init_identity_memory(void *arg)
{
    (void) arg;
    SpinLockInit(&shared->publication);
    shared->db_proc = shared->io_proc = INVALID_PROC_NUMBER;
    shared->db_oid = InvalidOid;
    shared->generation = shared->serial = shared->stamp = 0;
    shared->bank = 0;
}

void
harness_identity_shmem_init(void)
{
    static const ShmemCallbacks callbacks = {.request_fn = request_identity_memory, .init_fn = init_identity_memory};
    RegisterShmemCallbacks(&callbacks);
}

void
harness_identity_define_gucs(void)
{
#define ID_LIMIT(name, help, value, ceiling) \
    DefineCustomIntVariable("harness.max_" #name, help, NULL, &name, value, 1, ceiling, PGC_POSTMASTER, 0, NULL, NULL, NULL)
    ID_LIMIT(active_associations, "RELMOOR active or provisional association cap.", 8, 64);
    ID_LIMIT(draining_associations, "RELMOOR draining association cap.", 8, 64);
    ID_LIMIT(attachments, "RELMOOR global session attachment cap, including closing streams.", 12, 64);
    ID_LIMIT(tool_exchanges, "RELMOOR global tool exchange cap, including closing streams.", 16, 64);
#undef ID_LIMIT
}

void
harness_identity_limits(struct HarnessIdentityLimits *out)
{
    *out = (struct HarnessIdentityLimits) {active_associations, draining_associations, attachments, tool_exchanges};
}

static void
wake(ProcNumber proc)
{
    /* Slot reuse can only cause a spurious wake. */
    if (proc != INVALID_PROC_NUMBER)
        SetLatch(&GetPGProcByNumber(proc)->procLatch);
}

void
harness_identity_db_offline(uint64_t generation)
{
    ProcNumber io = INVALID_PROC_NUMBER;
    if (!shared || !generation || generation != local_generation)
        return;

    SpinLockAcquire(&shared->publication);
    if (shared->db_proc == MyProcNumber && shared->generation == generation)
    {
        shared->stamp = shared->generation = 0;
        shared->db_proc = INVALID_PROC_NUMBER;
        shared->db_oid = InvalidOid;
        io = shared->io_proc;
    }
    SpinLockRelease(&shared->publication);
    local_generation = 0;
    wake(io);
}

void
harness_identity_io_offline(void)
{
    if (!shared || !local_io)
        return;
    SpinLockAcquire(&shared->publication);
    if (shared->io_proc == MyProcNumber)
        shared->io_proc = INVALID_PROC_NUMBER;
    SpinLockRelease(&shared->publication);
    local_io = false;
}

static void
identity_exit(int code, Datum arg)
{
    (void) code;
    (void) arg;
    harness_identity_db_offline(local_generation);
    harness_identity_io_offline();
}

static void
register_exit(void)
{
    if (!exit_registered)
    {
        before_shmem_exit(identity_exit, 0);
        exit_registered = true;
    }
}

void
harness_identity_db_online(uint64_t generation)
{
    ProcNumber io = INVALID_PROC_NUMBER;
    if (!shared || !generation || generation == local_generation)
        return;

    register_exit();
    SpinLockAcquire(&shared->publication);
    shared->stamp = 0;
    shared->generation = generation;
    shared->db_proc = MyProcNumber;
    shared->db_oid = MyDatabaseId;
    io = shared->io_proc;
    SpinLockRelease(&shared->publication);
    local_generation = generation;
    wake(io);
}

void
harness_identity_io_online(void)
{
    if (!shared || local_io)
        return;
    register_exit();
    SpinLockAcquire(&shared->publication);
    shared->io_proc = MyProcNumber;
    SpinLockRelease(&shared->publication);
    local_io = true;
}

bool
harness_identity_stamp(uint64_t generation, uint64_t *stamp)
{
    if (!stamp)
        return false;
    *stamp = 0;
    if (!shared || !generation)
        return false;
    SpinLockAcquire(&shared->publication);
    if (shared->generation == generation)
        *stamp = shared->stamp;
    SpinLockRelease(&shared->publication);
    return *stamp != 0;
}

bool
harness_identity_current(uint64_t generation, uint64_t stamp)
{
    bool ok;
    if (!shared || !generation || !stamp)
        return false;
    SpinLockAcquire(&shared->publication);
    ok = shared->generation == generation && shared->stamp == stamp;
    SpinLockRelease(&shared->publication);
    return ok;
}

bool
harness_identity_needs_refresh(uint64_t generation)
{
    bool dirty;
    if (!shared || !generation || generation != local_generation)
        return false;
    SpinLockAcquire(&shared->publication);
    dirty = shared->generation == generation && shared->stamp == 0;
    SpinLockRelease(&shared->publication);
    return dirty;
}

bool
harness_identity_recovery_failed(void)
{
    return recovery_failed;
}

bool
harness_identity_lookup(uint64_t generation, const uint8_t binding_id[16],
                         struct HarnessBinding *out, uint64_t *stamp)
{
    if (!stamp)
        return false;
    *stamp = 0;
    if (!shared || !generation || !binding_id || !out)
        return false;
    SpinLockAcquire(&shared->publication);
    if (shared->generation == generation && shared->stamp)
    {
        const struct VerifierBank *bank = &shared->banks[shared->bank];
        for (unsigned i = 0; i < HARNESS_BINDINGS_MAX; ++i)
        {
            if ((bank->occupied & (UINT64_C(1) << i)) && memcmp(bank->rows[i].binding_id, binding_id, 16) == 0)
            {
                *out = bank->rows[i];
                *stamp = shared->stamp;
                break;
            }
        }
    }
    SpinLockRelease(&shared->publication);
    return *stamp != 0;
}

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
uint64_t
harness_identity_fixture_stamp(const uint8_t binding[16])
{
    uint64_t generation = 0, stamp = 0;
    struct HarnessBinding row;
    if (shared)
    {
        SpinLockAcquire(&shared->publication);
        if (shared->db_oid == MyDatabaseId)
            generation = shared->generation;
        SpinLockRelease(&shared->publication);
    }
    (void) harness_identity_lookup(generation, binding, &row, &stamp);
    return stamp;
}
#endif

static LOCKTAG
binding_tag(void)
{
    LOCKTAG tag;
    SET_LOCKTAG_ADVISORY(tag, MyDatabaseId, (uint32) (BINDING_LOCK_KEY >> 32), (uint32) BINDING_LOCK_KEY, 1);
    return tag;
}

Datum
harness_app_v2_identity_write_lock(PG_FUNCTION_ARGS)
{
    LOCKTAG tag = binding_tag();
    (void) fcinfo;
    /* Advisory ordering cannot refresh a REPEATABLE READ snapshot acquired
     * before a concurrent operator committed cross-table policy. */
    if (IsolationUsesXactSnapshot())
        ereport(ERROR, (errcode(ERRCODE_FEATURE_NOT_SUPPORTED), errmsg("RELMOOR registry writes require READ COMMITTED")));
    LockAcquire(&tag, ExclusiveLock, false, false);
    PG_RETURN_VOID();
}

static void
notify_mutation(void)
{
    ProcNumber db = INVALID_PROC_NUMBER, io = INVALID_PROC_NUMBER;
    SpinLockAcquire(&shared->publication);
    if (shared->db_oid == MyDatabaseId)
    {
        db = shared->db_proc;
        io = shared->io_proc;
    }
    SpinLockRelease(&shared->publication);
    wake(db);
    if (io != db)
        wake(io);
}

static void
mutation_xact(XactEvent event, void *arg)
{
    (void) arg;
    if (!mutation_pending)
        return;
    if (event == XACT_EVENT_PRE_PREPARE)
        ereport(ERROR, (errcode(ERRCODE_FEATURE_NOT_SUPPORTED), errmsg("cannot prepare a RELMOOR registry mutation")));
    if (event == XACT_EVENT_COMMIT || event == XACT_EVENT_ABORT)
    {
        mutation_pending = false;
        notify_mutation();
    }
}

static void
mutation_subxact(SubXactEvent event, SubTransactionId id, SubTransactionId parent, void *arg)
{
    (void) id;
    (void) parent;
    (void) arg;
    if (mutation_pending && event == SUBXACT_EVENT_ABORT_SUB)
        notify_mutation();
}

Datum
harness_app_v2_identity_invalidate(PG_FUNCTION_ARGS)
{
    LOCKTAG tag;
    ProcNumber io = INVALID_PROC_NUMBER;
    if (!CALLED_AS_TRIGGER(fcinfo) || !TRIGGER_FIRED_BEFORE(((TriggerData *) fcinfo->context)->tg_event) ||
        !TRIGGER_FIRED_FOR_STATEMENT(((TriggerData *) fcinfo->context)->tg_event))
        elog(ERROR, "invalid RELMOOR registry trigger context");
    if (TRIGGER_FIRED_BY_TRUNCATE(((TriggerData *) fcinfo->context)->tg_event))
        ereport(ERROR, (errcode(ERRCODE_FEATURE_NOT_SUPPORTED), errmsg("cannot truncate the RELMOOR registry")));
    if (!shared)
        ereport(ERROR, (errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE), errmsg("RELMOOR verifier must be preloaded")));

    tag = binding_tag();
    if (IsolationUsesXactSnapshot() || !LockHeldByMe(&tag, ExclusiveLock, false))
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("use the RELMOOR registry operator API")));
    if (!callbacks_registered)
    {
        RegisterXactCallback(mutation_xact, NULL);
        RegisterSubXactCallback(mutation_subxact, NULL);
        callbacks_registered = true;
    }
    mutation_pending = true;
    ForceSyncCommit();
    SpinLockAcquire(&shared->publication);
    if (shared->db_oid == MyDatabaseId && shared->stamp)
    {
        shared->stamp = 0;
        io = shared->io_proc;
    }
    SpinLockRelease(&shared->publication);
    wake(io);
    PG_RETURN_POINTER(NULL); /* Statement trigger, not SQL NULL. */
}

Datum
harness_app_v2_identity_sync_commit(PG_FUNCTION_ARGS)
{
    (void) fcinfo;
    ForceSyncCommit();
    PG_RETURN_VOID();
}

bool
harness_identity_db_can_transact(void)
{
    return local_generation && !recovery_failed && !harness_pg_stopping() && !IsTransactionState();
}

void
harness_identity_db_abort(MemoryContext caller)
{
    MemoryContextSwitchTo(caller);
    FlushErrorState();
    PG_TRY();
    {
        AbortCurrentTransaction();
    }
    PG_CATCH();
    {
        MemoryContextSwitchTo(caller);
        FlushErrorState();
        recovery_failed = true;
    }
    PG_END_TRY();
}

static void
copy_key(HeapTuple tuple, TupleDesc desc, int col, uint8_t out[32], bool present)
{
    bool isnull;
    Datum value = SPI_getbinval(tuple, desc, col, &isnull);
    if (isnull == present)
        elog(ERROR, "RELMOOR catalog returned an invalid key presence");
    if (present)
    {
        bytea *key = DatumGetByteaPP(value);
        if (VARSIZE_ANY_EXHDR(key) != 32)
            elog(ERROR, "RELMOOR catalog returned an invalid key size");
        memcpy(out, VARDATA_ANY(key), 32);
    }
}

static void
read_verifier(struct VerifierBank *bank)
{
    bank->occupied = 0;
    if (SPI_execute(
        "SELECT b.registry_slot,b.binding_id,b.binding_version,b.owner,b.workspace,b.role_mask,"
        "       CASE b.visibility_scope WHEN 'workspace' THEN 1 WHEN 'owner' THEN 2 WHEN 'hub' THEN 3 END,"
        "       b.runner_id,b.runner_incarnation,b.observer_id,b.observer_key_version,b.credential_id,"
        "       b.pairing_key,o.public_key "
        "FROM harness.app_v2_binding b LEFT JOIN harness.app_v2_observer o "
        "  ON o.observer_id=b.observer_id AND o.key_version=b.observer_key_version AND NOT o.revoked "
        "WHERE NOT b.revoked AND ((b.role_mask & 2)=0 OR o.public_key IS NOT NULL)",
        true, HARNESS_BINDINGS_MAX + 1) != SPI_OK_SELECT || SPI_processed > HARNESS_BINDINGS_MAX)
        elog(ERROR, "RELMOOR verifier registry overflow or read error");

    for (uint64 i = 0; i < SPI_processed; ++i)
    {
        HeapTuple tuple = SPI_tuptable->vals[i];
        TupleDesc desc = SPI_tuptable->tupdesc;
        int slot = DatumGetInt16(required(tuple, desc, 1));
        struct HarnessBinding *row;
        bool runner;
        if (slot < 1 || slot > HARNESS_BINDINGS_MAX || (bank->occupied & (UINT64_C(1) << (slot - 1))))
            elog(ERROR, "RELMOOR verifier registry slot conflict");
        bank->occupied |= UINT64_C(1) << (slot - 1);
        row = &bank->rows[slot - 1];
        memset(row, 0, sizeof(*row));
        if (!copy_uuid(tuple, desc, 2, row->binding_id) || !copy_uuid(tuple, desc, 4, row->owner) ||
            !copy_uuid(tuple, desc, 5, row->workspace))
            elog(ERROR, "RELMOOR verifier is missing a binding identity");
        row->binding_version = nullable_positive(tuple, desc, 3);
        row->role_mask = DatumGetInt32(required(tuple, desc, 6));
        row->visibility_scope = DatumGetInt32(required(tuple, desc, 7));
        if (!row->binding_version || row->role_mask < 1 || row->role_mask > 3)
            elog(ERROR, "RELMOOR verifier has invalid binding coordinates");
        runner = (row->role_mask & HARNESS_ROLE_RUNNER) != 0;
        row->runner_incarnation = nullable_positive(tuple, desc, 9);
        row->observer_key_version = nullable_positive(tuple, desc, 11);
        if (copy_uuid(tuple, desc, 8, row->runner_id) != runner ||
            copy_uuid(tuple, desc, 10, row->observer_id) != runner ||
            (row->runner_incarnation != 0) != runner || (row->observer_key_version != 0) != runner)
            elog(ERROR, "RELMOOR verifier has incomplete runner coordinates");
        (void) copy_uuid(tuple, desc, 12, row->credential_id);
        copy_key(tuple, desc, 13, row->pairing_key, true);
        copy_key(tuple, desc, 14, row->observer_key, runner);
    }
    SPI_freetuptable(SPI_tuptable);

    if (SPI_execute(
        "SELECT b.registry_slot,p.action,p.version FROM harness.app_v2_binding_primitive p "
        "JOIN harness.app_v2_binding b USING(binding_id) WHERE NOT b.revoked "
        "ORDER BY b.registry_slot,p.action COLLATE \"C\",p.version", true,
        HARNESS_BINDINGS_MAX * HARNESS_BINDING_PRIMITIVES_MAX + 1) != SPI_OK_SELECT ||
        SPI_processed > HARNESS_BINDINGS_MAX * HARNESS_BINDING_PRIMITIVES_MAX)
        elog(ERROR, "RELMOOR verifier primitive overflow or read error");
    for (uint64 i = 0; i < SPI_processed; ++i)
    {
        HeapTuple tuple = SPI_tuptable->vals[i];
        TupleDesc desc = SPI_tuptable->tupdesc;
        int slot = DatumGetInt16(required(tuple, desc, 1));
        struct HarnessBinding *row;
        int32 version;
        text *action;
        int size;
        if (slot < 1 || slot > HARNESS_BINDINGS_MAX)
            elog(ERROR, "RELMOOR verifier primitive slot is invalid");
        if (!(bank->occupied & (UINT64_C(1) << (slot - 1))))
            continue; /* Its observer was revoked. */
        row = &bank->rows[slot - 1];
        version = DatumGetInt32(required(tuple, desc, 3));
        action = DatumGetTextPP(required(tuple, desc, 2));
        size = VARSIZE_ANY_EXHDR(action);
        if (!(row->role_mask & HARNESS_ROLE_RUNNER) || version <= 0 || size <= 0 || size > HARNESS_ACTION_MAX ||
            row->primitive_count == HARNESS_BINDING_PRIMITIVES_MAX)
            elog(ERROR, "RELMOOR verifier primitive is invalid");
        memcpy(row->primitives[row->primitive_count].action, VARDATA_ANY(action), size);
        row->primitives[row->primitive_count++].version = (uint32_t) version;
    }
}

bool
harness_identity_refresh(uint64_t generation)
{
    MemoryContext caller = CurrentMemoryContext;
    volatile bool locked = false, committed = false;
    LOCKTAG tag;
    unsigned next;
    bool clean;
    volatile ProcNumber io = INVALID_PROC_NUMBER;
    if (!shared || !generation || generation != local_generation || recovery_failed ||
        harness_pg_stopping() || IsTransactionState())
        return false;

    SpinLockAcquire(&shared->publication);
    clean = shared->generation == generation && shared->stamp != 0;
    next = shared->bank ^ 1u;
    SpinLockRelease(&shared->publication);
    if (clean)
        return true;

    tag = binding_tag();
    PG_TRY();
    {
        StartTransactionCommand();
        /* Acquire before taking the SQL snapshot and keep it across commit. */
        if (LockAcquire(&tag, ExclusiveLock, true, true) != LOCKACQUIRE_NOT_AVAIL)
        {
            locked = true;
            PushActiveSnapshot(GetTransactionSnapshot());
            spi_connect();
            read_verifier(&shared->banks[next]);
            spi_finish();
            PopActiveSnapshot();
        }
        CommitTransactionCommand();
        committed = locked;
    }
    PG_CATCH();
    {
        harness_identity_db_abort(caller);
    }
    PG_END_TRY();
    MemoryContextSwitchTo(caller);

    if (committed)
    {
        SpinLockAcquire(&shared->publication);
        if (shared->generation == generation && shared->db_proc == MyProcNumber && shared->serial != UINT64_MAX)
        {
            shared->bank = next;
            shared->stamp = ++shared->serial;
            io = shared->io_proc;
            clean = true;
        }
        SpinLockRelease(&shared->publication);
    }
    if (locked)
        LockRelease(&tag, ExclusiveLock, true);
    if (io != MyProcNumber)
        wake(io);
    return clean;
}

/* The shared registry lock covers all three tables until transaction end.
 * Each retained statement selects at most one primary-key entry. */
RETAINED_STATEMENT(ingress, CURSOR_OPT_GENERIC_PLAN,
    "SELECT 1 FROM harness.app_v2_binding b "
    "WHERE b.binding_id=$1 AND b.binding_version=$2 AND b.owner=$3 AND b.workspace=$4 "
    "AND NOT b.revoked AND (b.role_mask & $5)=$5 "
    "AND b.runner_id IS NOT DISTINCT FROM $6 AND b.runner_incarnation IS NOT DISTINCT FROM $7 "
    "AND b.observer_id IS NOT DISTINCT FROM $8 AND b.observer_key_version IS NOT DISTINCT FROM $9 "
    "AND b.visibility_scope=CASE $10 WHEN 1 THEN 'workspace' WHEN 2 THEN 'owner' WHEN 3 THEN 'hub' END "
    "AND b.credential_id IS NOT DISTINCT FROM $11",
    UUIDOID, INT8OID, UUIDOID, UUIDOID, INT4OID, UUIDOID, INT8OID, UUIDOID, INT8OID, INT4OID, UUIDOID);
RETAINED_STATEMENT(observer_active, CURSOR_OPT_GENERIC_PLAN,
    "SELECT 1 FROM harness.app_v2_observer WHERE observer_id=$1 AND key_version=$2 AND NOT revoked",
    UUIDOID, INT8OID);
RETAINED_STATEMENT(binding_primitive, CURSOR_OPT_GENERIC_PLAN,
    "SELECT 1 FROM harness.app_v2_binding_primitive WHERE binding_id=$1 AND action=$2 AND version=$3",
    UUIDOID, TEXTOID, INT4OID);

static bool
registry_match(HarnessStatement *statement, Datum *args, const char *nulls)
{
    statement_run(statement, args, nulls, 1, SPI_OK_SELECT);
    bool found = SPI_processed == 1;
    SPI_freetuptable(SPI_tuptable);
    return found;
}

/* The caller holds the registry lock until transaction end. */
static const struct VerifierBank *
locked_bank(uint64_t *stamp)
{
    const struct VerifierBank *bank = NULL;
    if (stamp)
        *stamp = 0;
    if (!shared || mutation_pending || IsolationUsesXactSnapshot())
        return NULL;
    SpinLockAcquire(&shared->publication);
    if (shared->stamp && shared->db_oid == MyDatabaseId)
    {
        bank = &shared->banks[shared->bank];
        if (stamp)
            *stamp = shared->stamp;
    }
    SpinLockRelease(&shared->publication);
    return bank;
}

static bool
binding_has_primitive(const struct HarnessBinding *row, const char *action, uint32_t version)
{
    for (uint32_t i = 0; i < row->primitive_count; ++i)
        if (row->primitives[i].version == version && strcmp(row->primitives[i].action, action) == 0)
            return true;
    return false;
}

bool
harness_registry_try_share(void)
{
    LOCKTAG tag = binding_tag();
    return LockAcquire(&tag, ShareLock, false, true) != LOCKACQUIRE_NOT_AVAIL;
}

const struct VerifierBank *
harness_registry_scope_view(uint64_t *stamp)
{
    LOCKTAG tag = binding_tag();
    *stamp = 0;
    return LockHeldByMe(&tag, ShareLock, false) ? locked_bank(stamp) : NULL;
}

size_t
harness_registry_scope_rows(const struct VerifierBank *bank, const uint8_t owner[16],
                            const uint8_t workspace[16], const struct HarnessBinding **rows)
{
    size_t count = 0;
    for (uint64_t occupied = bank->occupied; occupied; occupied &= occupied - 1)
    {
        const struct HarnessBinding *row = &bank->rows[pg_rightmost_one_pos64(occupied)];
        if ((row->role_mask & HARNESS_ROLE_RUNNER) && memcmp(row->owner, owner, 16) == 0 &&
            memcmp(row->workspace, workspace, 16) == 0)
            rows[count++] = row;
    }
    return count;
}

/* A published bank excludes revoked bindings and bindings with a revoked
 * observer, including dual-role bindings used by client-only associations. */
static bool
bank_authorizes(const struct VerifierBank *bank, const struct HarnessBinding *expected,
                uint32_t required_roles, const char *action, uint32_t version)
{
    for (uint64_t occupied = bank->occupied; occupied; occupied &= occupied - 1)
    {
        const struct HarnessBinding *row = &bank->rows[pg_rightmost_one_pos64(occupied)];
        if (memcmp(row->binding_id, expected->binding_id, 16) != 0)
            continue;
        if (row->binding_version != expected->binding_version ||
            (row->role_mask & required_roles) != required_roles ||
            row->visibility_scope != expected->visibility_scope ||
            row->runner_incarnation != expected->runner_incarnation ||
            row->observer_key_version != expected->observer_key_version ||
            memcmp(row->owner, expected->owner, 16) != 0 ||
            memcmp(row->workspace, expected->workspace, 16) != 0 ||
            memcmp(row->runner_id, expected->runner_id, 16) != 0 ||
            memcmp(row->observer_id, expected->observer_id, 16) != 0 ||
            memcmp(row->credential_id, expected->credential_id, 16) != 0)
            return false;
        return !action || binding_has_primitive(row, action, version);
    }
    return false;
}

bool
harness_binding_primitive_locked(const struct HarnessBinding *binding, const char *action, uint32_t version)
{
    const struct VerifierBank *bank = locked_bank(NULL);
    pg_uuid_t id;
    if (bank)
        return bank_authorizes(bank, binding, HARNESS_ROLE_RUNNER, action, version);
    memcpy(id.data, binding->binding_id, sizeof(id.data));
    Datum args[] = {UUIDPGetDatum(&id), CStringGetTextDatum(action), Int32GetDatum(version)};
    return registry_match(&binding_primitive, args, NULL);
}

bool
harness_binding_lock(const struct HarnessBinding *expected, uint32_t required_roles,
                      const char *action, uint32_t version)
{
    pg_uuid_t ids[6];
    Datum values[lengthof(ingress_types)];
    char nulls[lengthof(ingress_types)] = {' ', ' ', ' ', ' ', ' ', 'n', 'n', 'n', 'n', ' ', 'n'};
    LOCKTAG tag;
    if (!expected || !uuid_present(expected->binding_id) || !uuid_present(expected->owner) ||
        !uuid_present(expected->workspace) || !expected->binding_version || expected->binding_version > INT64_MAX ||
        !required_roles || (required_roles & ~3u) ||
        expected->visibility_scope < HARNESS_SCOPE_WORKSPACE || expected->visibility_scope > HARNESS_SCOPE_HUB ||
        expected->runner_incarnation > INT64_MAX || expected->observer_key_version > INT64_MAX ||
        (action ? (!(required_roles & HARNESS_ROLE_RUNNER) || !version || version > INT32_MAX ||
                   !*action || strnlen(action, HARNESS_ACTION_MAX + 1) > HARNESS_ACTION_MAX) : version != 0))
        return false;

    tag = binding_tag();
    LockAcquire(&tag, ShareLock, false, false);
    /* Registry triggers require the exclusive counterpart for mutations.
     * The worker must read a fresh READ COMMITTED snapshot under this lock. */
    if (IsolationUsesXactSnapshot())
        return false;
    const struct VerifierBank *bank = locked_bank(NULL);
    if (bank)
        return bank_authorizes(bank, expected, required_roles, action, version);
    memcpy(ids[0].data, expected->binding_id, 16);
    memcpy(ids[1].data, expected->owner, 16);
    memcpy(ids[2].data, expected->workspace, 16);
    memcpy(ids[3].data, expected->runner_id, 16);
    memcpy(ids[4].data, expected->observer_id, 16);
    memcpy(ids[5].data, expected->credential_id, 16);
    values[0] = UUIDPGetDatum(&ids[0]);
    values[1] = Int64GetDatum(expected->binding_version);
    values[2] = UUIDPGetDatum(&ids[1]);
    values[3] = UUIDPGetDatum(&ids[2]);
    values[4] = Int32GetDatum(required_roles);
    values[5] = UUIDPGetDatum(&ids[3]);
    values[6] = Int64GetDatum(expected->runner_incarnation);
    values[7] = UUIDPGetDatum(&ids[4]);
    values[8] = Int64GetDatum(expected->observer_key_version);
    values[9] = Int32GetDatum(expected->visibility_scope);
    values[10] = UUIDPGetDatum(&ids[5]);
    nulls[5] = uuid_present(expected->runner_id) ? ' ' : 'n';
    nulls[6] = expected->runner_incarnation ? ' ' : 'n';
    nulls[7] = uuid_present(expected->observer_id) ? ' ' : 'n';
    nulls[8] = expected->observer_key_version ? ' ' : 'n';
    nulls[10] = uuid_present(expected->credential_id) ? ' ' : 'n';
    if (!registry_match(&ingress, values, nulls))
        return false;
    /* The matched registry row has an observer exactly when its stored roles
     * include RUNNER, even if this association negotiated CLIENT alone. */
    if (nulls[7] != 'n' && !registry_match(&observer_active, &values[7], NULL))
        return false;
    return !action || harness_binding_primitive_locked(expected, action, version);
}
