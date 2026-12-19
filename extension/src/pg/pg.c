#include "postgres.h"
#include "pgstat.h"

#include "access/xact.h"
#include "access/xlog.h"
#include "access/xlogwait.h"
#include "executor/spi.h"
#include "fmgr.h"
#include "libpq/pqsignal.h"
#include "miscadmin.h"
#include "postmaster/bgworker.h"
#include "postmaster/interrupt.h"
#include "storage/ipc.h"
#include "storage/latch.h"
#include "storage/pmsignal.h"
#include "storage/waiteventset.h"
#include "tcop/tcopprot.h"
#include "utils/guc.h"
#include "utils/memutils.h"
#include "utils/wait_event.h"

#include "pg/pg.h"
#include "pg/spi.h"
#include "pg/identity.h"
#include "pg/channel_internal.h"
#include "pg/session.h"
#include "pg/worker.h"

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
static int fixture_stats_flush_generation;

extern void harness_fixture_postmaster_death(bool db_only) __attribute__((weak));
extern void harness_fixture_io_wait(void) __attribute__((weak));
#endif

PGDLLEXPORT void harness_worker_main(Datum);
PGDLLEXPORT void harness_summary_main(Datum);
PGDLLEXPORT void harness_database_main(Datum);
PGDLLEXPORT void harness_wal_main(Datum);

static struct HarnessRuntime *runtime;
static WaitEventSet *waitset;
static bool enabled;
static bool split_workers;
static bool group_commit;
static volatile sig_atomic_t stopping;
static void stop_io(SIGNAL_ARGS);
static uint64 pending_flush_lsn;

static uint64
raise_lsn(pg_atomic_uint64 *target, uint64 lsn)
{
    uint64 seen = pg_atomic_read_u64(target);
    while (lsn > seen && !pg_atomic_compare_exchange_u64(target, &seen, lsn))
        ;
    return Max(lsn, seen);
}

uint64_t
harness_pg_primary_flush_lsn(void)
{
    return GetCurrentLSNForWaitType(WAIT_LSN_TYPE_PRIMARY_FLUSH);
}

bool
harness_pg_flush_lsn(uint64_t lsn)
{
    volatile bool ok = true;
    MemoryContext caller = CurrentMemoryContext;

    PG_TRY();
    {
        if (lsn > harness_pg_primary_flush_lsn())
            XLogFlush((XLogRecPtr) lsn);
    }
    PG_CATCH();
    {
        MemoryContextSwitchTo(caller);
        FlushErrorState();
        ok = false;
    }
    PG_END_TRY();
    return ok;
}

bool
harness_pg_group_commit_enabled(void)
{
    return group_commit;
}

void
harness_pg_commit_worker_transaction(void)
{
    if (!group_commit || !TransactionIdIsValid(GetTopTransactionIdIfAny()))
    {
        CommitTransactionCommand();
        return;
    }

    XLogRecPtr before = XactLastCommitEnd;
    pg_atomic_uint32 *committing = &durability->durable_commits_in_progress;

    /* Override nested SQL commit settings only in the split worker. The
     * count spans the interval between MVCC visibility and LSN publication. */
    set_config_option("synchronous_commit", "off", PGC_USERSET, PGC_S_SESSION,
                      GUC_ACTION_LOCAL, true, 0, false);
    pg_atomic_fetch_add_u32(committing, 1);
    PG_TRY();
    {
        CommitTransactionCommand();
        if (XactLastCommitEnd != before)
        {
            raise_lsn(&durability->max_async_durable_lsn, XactLastCommitEnd);
            pending_flush_lsn = Max(pending_flush_lsn, XactLastCommitEnd);
        }
    }
    PG_FINALLY();
    {
        pg_atomic_fetch_sub_u32(committing, 1);
    }
    PG_END_TRY();
}

uint64_t
harness_pg_delivery_lsn(void)
{
    if (!group_commit)
        return 0;

    /* Read after obtaining the result. A commit already visible to its
     * snapshot has either published its LSN or is still counted here. */
    const uint32 committing = pg_atomic_read_u32(&durability->durable_commits_in_progress);
    pg_read_barrier();
    uint64 lsn = pg_atomic_read_u64(&durability->max_async_durable_lsn);
    if (committing)
        lsn = Max(lsn, GetXLogInsertEndRecPtr());

    return lsn > harness_pg_primary_flush_lsn() ? lsn : 0;
}

uint64_t
harness_pg_take_flush_lsn(void)
{
    uint64_t lsn = pending_flush_lsn;

    pending_flush_lsn = 0;
    return lsn;
}

bool
harness_pg_defer_delivery_wake(uint64_t lsn)
{
    /* Check after publication. A flush that raced with publication must
     * not leave the newly filled slot without a wake. */
    if (!lsn || lsn <= harness_pg_primary_flush_lsn())
        return false;
    pending_flush_lsn = Max(pending_flush_lsn, lsn);
    return true;
}

static void
submit_wal_batch(void)
{
    uint64 lsn = harness_pg_take_flush_lsn();
    if (!lsn)
        return;

    raise_lsn(&durability->flush_requested, lsn);
    uint32 proc = pg_atomic_read_u32(&durability->flush_worker);
    if (proc)
        SetLatch(&GetPGProcByNumber((ProcNumber) (proc - 1))->procLatch);
    else
    {
        /* If worker slots are exhausted, PostgreSQL's WAL writer still
         * flushes the requested position and I/O uses its fallback timer. */
        XLogSetAsyncXactLSN(lsn);
        channel_notify(channels, HARNESS_SPLIT_IO);
    }
}

static void
release_wal_worker(int code, Datum arg)
{
    (void) code;
    (void) arg;
    if (!PostmasterIsAlive())
        return;
    pg_atomic_write_u32(&durability->flush_worker, 0);
    XLogSetAsyncXactLSN(pg_atomic_read_u64(&durability->flush_requested));
    channel_notify(channels, HARNESS_SPLIT_IO);
}

void
harness_wal_main(Datum arg)
{
    uint64 reported = 0;
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
    int flushed_stats_generation = fixture_stats_flush_generation;
#endif
    (void) arg;
    pqsignal(SIGTERM, stop_io);
    pqsignal(SIGHUP, SignalHandlerForConfigReload);
    BackgroundWorkerUnblockSignals();
    before_shmem_exit(release_wal_worker, (Datum) 0);
    pg_atomic_write_u32(&durability->flush_worker, (uint32) MyProcNumber + 1);
    while (!stopping)
    {
        ResetLatch(MyLatch);
        if (stopping)
            break;
        if (ConfigReloadPending)
        {
            ConfigReloadPending = false;
            ProcessConfigFile(PGC_SIGHUP);
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
            if (fixture_stats_flush_generation != flushed_stats_generation)
            {
                pgstat_report_wal(true);
                flushed_stats_generation = fixture_stats_flush_generation;
                elog(LOG, "RELMOOR WAL statistics flushed at generation %d", flushed_stats_generation);
            }
#endif
        }
        uint64 lsn = pg_atomic_read_u64(&durability->flush_requested);
        if (lsn > reported)
        {
            if (!harness_pg_flush_lsn(lsn))
                elog(ERROR, "RELMOOR primary WAL flush failed");
            reported = lsn;
            channel_notify(channels, HARNESS_SPLIT_IO);
            pgstat_report_wal(false);
        }
        /* WALWriteLock can consume the latch while this batch is flushing. */
        if (!stopping && !ConfigReloadPending &&
            lsn == pg_atomic_read_u64(&durability->flush_requested))
            WaitLatch(MyLatch, WL_LATCH_SET | WL_EXIT_ON_PM_DEATH, 0, PG_WAIT_EXTENSION);
    }
    proc_exit(0);
}

bool
harness_pg_wal_worker_online(void)
{
    return durability && pg_atomic_read_u32(&durability->flush_worker) != 0;
}
static char *database;
static char *bind_address;
static char *tls_cert;
static char *tls_key;
static int port;
static int db_workers = 1;
static int quic_idle_timeout_ms = 30000;

bool
harness_pg_stopping(void)
{
    return stopping != 0;
}

static void
stop_worker(SIGNAL_ARGS)
{
    int save_errno = errno;
    stopping = 1;
    StatementCancelHandler(postgres_signal_arg, pg_siginfo);
    errno = save_errno;
}

static void
stop_io(SIGNAL_ARGS)
{
    int save_errno = errno;
    (void) postgres_signal_arg;
    (void) pg_siginfo;
    stopping = 1;
    SetLatch(MyLatch);
    errno = save_errno;
}

static void
release_runtime(int code, Datum arg)
{
    struct HarnessRuntime *old = runtime;
    (void) code;
    (void) arg;
    runtime = NULL;
    if (waitset)
    {
        WaitEventSet *old_set = waitset;
        waitset = NULL;
        FreeWaitEventSet(old_set);
    }
    if (old) {
        char error[256];
        harness_worker_destroy(old, error, sizeof(error));
        if (*error) elog(LOG, "harness worker teardown: %s", error);
    }
}

void
_PG_init(void)
{
    BackgroundWorker worker = {0};

    if (!process_shared_preload_libraries_in_progress)
        return;
    harness_identity_define_gucs();
    harness_identity_shmem_init();
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
    DefineCustomIntVariable("harness.fixture_stats_flush_generation",
                            "Flush worker statistics on a changed generation at config reload.",
                            NULL, &fixture_stats_flush_generation, 0, 0, INT_MAX,
                            PGC_SIGHUP, 0, NULL, NULL, NULL);
#endif
    DefineCustomBoolVariable("harness.enabled", "Run the RELMOOR QUIC application worker.", NULL,
                             &enabled, false, PGC_POSTMASTER, 0, NULL, NULL, NULL);
    DefineCustomBoolVariable("harness.split_workers", "Separate the RELMOOR I/O and leased database workers.", NULL,
                             &split_workers, true, PGC_POSTMASTER, 0, NULL, NULL, NULL);
    DefineCustomIntVariable("harness.db_workers", "Number of concurrent database workers (requires harness.split_workers).", NULL,
                            &db_workers, 1, 1, HARNESS_SPLIT_MAX_WORKERS, PGC_POSTMASTER, 0, NULL, NULL, NULL);
    DefineCustomIntVariable("harness.quic_idle_timeout_ms", "QUIC max_idle_timeout in milliseconds (keepalive at 1/3).", NULL,
                            &quic_idle_timeout_ms, 30000, 1000, 600000, PGC_POSTMASTER, 0, NULL, NULL, NULL);
    DefineCustomIntVariable("harness.port", "QUIC UDP port.", NULL,
                            &port, 55443, 1, 65535, PGC_POSTMASTER, 0, NULL, NULL, NULL);
#define HARNESS_SETTING(name, help, default_value) \
    DefineCustomStringVariable("harness." #name, help, NULL, &name, default_value, \
                               PGC_POSTMASTER, 0, NULL, NULL, NULL)
    HARNESS_SETTING(database, "Database containing the harness extension.", "postgres");
    HARNESS_SETTING(bind_address, "Numeric local QUIC address.", "127.0.0.1");
    HARNESS_SETTING(tls_cert, "PEM server certificate and chain.", "");
    HARNESS_SETTING(tls_key, "PEM server private key.", "");
#undef HARNESS_SETTING
    if (!enabled)
        return;
    harness_split_set_workers(split_workers ? db_workers : 1);
    harness_split_register();
    strlcpy(worker.bgw_name, "harness application", sizeof(worker.bgw_name));
    strlcpy(worker.bgw_type, "harness application", sizeof(worker.bgw_type));
    strlcpy(worker.bgw_library_name, "harness", sizeof(worker.bgw_library_name));
    strlcpy(worker.bgw_function_name, "harness_worker_main", sizeof(worker.bgw_function_name));
    worker.bgw_flags = BGWORKER_SHMEM_ACCESS;
    if (!split_workers)
        worker.bgw_flags |= BGWORKER_BACKEND_DATABASE_CONNECTION;
    worker.bgw_start_time = BgWorkerStart_RecoveryFinished;
    worker.bgw_restart_time = 1;
    worker.bgw_main_arg = Int32GetDatum(0);
    RegisterBackgroundWorker(&worker);
    if (split_workers)
    {
        for (int i = 0; i < db_workers; ++i)
        {
            if (i == 0)
                strlcpy(worker.bgw_name, "harness database", sizeof(worker.bgw_name));
            else
                snprintf(worker.bgw_name, sizeof(worker.bgw_name), "harness database %d", i);
            strlcpy(worker.bgw_type, "harness database", sizeof(worker.bgw_type));
            strlcpy(worker.bgw_function_name, "harness_database_main", sizeof(worker.bgw_function_name));
            worker.bgw_flags |= BGWORKER_BACKEND_DATABASE_CONNECTION;
            worker.bgw_main_arg = Int32GetDatum(i);
            RegisterBackgroundWorker(&worker);
        }
        strlcpy(worker.bgw_name, "harness WAL flush", sizeof(worker.bgw_name));
        strlcpy(worker.bgw_type, "harness WAL flush", sizeof(worker.bgw_type));
        strlcpy(worker.bgw_function_name, "harness_wal_main", sizeof(worker.bgw_function_name));
        worker.bgw_flags = BGWORKER_SHMEM_ACCESS;
        worker.bgw_main_arg = (Datum) 0;
        RegisterBackgroundWorker(&worker);
    }
    /* Register last: a cluster with a small worker budget retains the
     * primary actor's publication path. This backend owns no agent lease. */
    strlcpy(worker.bgw_name, "harness summary publisher", sizeof(worker.bgw_name));
    strlcpy(worker.bgw_type, "harness summary publisher", sizeof(worker.bgw_type));
    strlcpy(worker.bgw_function_name, "harness_summary_main", sizeof(worker.bgw_function_name));
    worker.bgw_flags = BGWORKER_SHMEM_ACCESS | BGWORKER_BACKEND_DATABASE_CONNECTION;
    RegisterBackgroundWorker(&worker);
}

static void
check_idle_interrupts(void)
{
    MemoryContext caller = CurrentMemoryContext;

    if (!InterruptPending)
        return;
    PG_TRY();
    {
        CHECK_FOR_INTERRUPTS();
    }
    PG_CATCH();
    {
        if (geterrcode() != ERRCODE_QUERY_CANCELED)
            PG_RE_THROW();
        // No active command or SPI frame in C dispatch. A cancel here has
        // no transaction to cancel and must not tear down the association.
        MemoryContextSwitchTo(caller);
        FlushErrorState();
    }
    PG_END_TRY();
}

pg_noreturn static void
postmaster_died(bool db_only)
{
    (void) db_only;
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
    if (harness_fixture_postmaster_death)
        harness_fixture_postmaster_death(db_only);
#endif
    /* A dead child may own a shared lock. Do not detach or run exit callbacks. */
    _exit(1);
}

static void
run_worker(bool db_only, int worker_idx)
{
    char diagnostic[384] = "";
    const int n_workers = split_workers ? db_workers : 1;
    const struct HarnessWorkerOptions opts = {bind_address, tls_cert, tls_key, port,
        !db_only, db_only || !split_workers, worker_idx, n_workers, quic_idle_timeout_ms};
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
    int flushed_stats_generation = fixture_stats_flush_generation;
#endif

    group_commit = split_workers && db_only;
    pqsignal(SIGTERM, opts.database ? stop_worker : stop_io);
    pqsignal(SIGINT, opts.database ? StatementCancelHandler : PG_SIG_IGN);
    pqsignal(SIGHUP, SignalHandlerForConfigReload);
    BackgroundWorkerUnblockSignals();
    if (opts.database)
    {
        BackgroundWorkerInitializeConnection(database, NULL, 0);
        /* Registry authorization takes an advisory fence, then reads the
         * committed registry rather than locking its tuples. */
        SetConfigOption("default_transaction_isolation", "read committed", PGC_USERSET, PGC_S_OVERRIDE);
    }
    on_proc_exit(release_runtime, (Datum) 0);
    if (split_workers)
    {
        if (db_only)
        {
            if (!harness_split_open_worker(HARNESS_SPLIT_DB, worker_idx))
            {
                strlcpy(diagnostic, "could not open RELMOOR DB IPC endpoint", sizeof(diagnostic));
                goto finished;
            }
        }
        else
        {
            for (int i = 0; i < n_workers; ++i)
            {
                if (!harness_split_open_worker(HARNESS_SPLIT_IO, i))
                {
                    strlcpy(diagnostic, "could not open RELMOOR I/O IPC endpoint", sizeof(diagnostic));
                    goto finished;
                }
            }
            harness_split_select_worker(0);
        }
    }
    else if (!harness_split_open_pair())
    {
        strlcpy(diagnostic, "could not open RELMOOR IPC endpoint", sizeof(diagnostic));
        goto finished;
    }
    runtime = harness_worker_create(&opts, diagnostic, sizeof(diagnostic));
    if (!runtime)
        goto finished;
    waitset = CreateWaitEventSet(NULL, opts.io ? 3 : 2);
    AddWaitEventToSet(waitset, WL_LATCH_SET, PGINVALID_SOCKET, MyLatch, NULL);
    AddWaitEventToSet(waitset, WL_POSTMASTER_DEATH, PGINVALID_SOCKET, NULL, NULL);
    if (opts.io)
        AddWaitEventToSet(waitset, WL_SOCKET_READABLE, harness_worker_event_fd(runtime), NULL, NULL);

    for (;;)
    {
        bool ready = false;
        uint64 db_change = 0;
        long wait_ms = -1;
        WaitEvent events[3];
        int count;
        int i;

        if (!PostmasterIsAlive())
            postmaster_died(db_only);
        ResetLatch(MyLatch);
        if (stopping)
            break;
        if (opts.database)
            check_idle_interrupts();
        if (ConfigReloadPending)
        {
            ConfigReloadPending = false;
            ProcessConfigFile(PGC_SIGHUP);
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
            /* Explicit profiling boundary only; never report per transaction. */
            if (fixture_stats_flush_generation != flushed_stats_generation)
            {
                struct HarnessWorkerMemory memory;
                harness_worker_memory(runtime, &memory);
                elog(LOG, "RELMOOR memory at generation %d: DB watch retained=%zu, "
                     "DB replay live=%zu peak=%zu, I/O peer retained=%zu provider retained=%zu QUIC retained=%zu",
                     fixture_stats_flush_generation, memory.db_watch_retained,
                     memory.db_replay_live, memory.db_replay_peak, memory.io_peer_retained,
                     memory.io_provider_retained, memory.io_quic_retained);
                if (opts.database)
                {
                    pgstat_report_stat(true);
                    elog(LOG, "RELMOOR fixture statistics flushed at generation %d",
                         fixture_stats_flush_generation);
                }
                flushed_stats_generation = fixture_stats_flush_generation;
            }
#endif
        }
        if (opts.database)
            db_change = harness_split_db_change();
        if (harness_worker_step(runtime, &ready, &wait_ms, diagnostic, sizeof(diagnostic)) != 0)
            break;
        if (group_commit)
            submit_wal_batch();
        if (ready)
            ereport(LOG, errmsg("harness worker listening on UDP %s:%d (ALPN harness)", bind_address, port));
        if (stopping)
            break;
        if (opts.database)
        {
            check_idle_interrupts();
            const long delay = pgstat_report_stat(false);
            if (delay > 0 && (wait_ms < 0 || delay < wait_ms))
                wait_ms = delay;
        }
        /* A PostgreSQL lock wait may have consumed the latch during the
         * controller turn. Compare publications, not queue occupancy: a
         * parked ingress head or exhausted send credit is not a wake. */
        if (opts.database && db_change != harness_split_db_change())
            wait_ms = 0;
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
        if (!opts.database && harness_fixture_io_wait)
            harness_fixture_io_wait();
#endif
        count = WaitEventSetWait(waitset, wait_ms, events, lengthof(events), PG_WAIT_EXTENSION);
        for (i = 0; i < count; ++i)
            if (events[i].events & WL_POSTMASTER_DEATH)
                postmaster_died(db_only);
    }

finished:
    if (!PostmasterIsAlive())
        postmaster_died(db_only);
    release_runtime(0, (Datum) 0);
    harness_split_retire();
    if (diagnostic[0])
        ereport(LOG, errmsg("RELMOOR %s worker: %s", db_only ? "database" : "application", diagnostic));
    proc_exit(1);
}

/* Publish committed outbox rows on a connection that owns no agent lease. */
void
harness_summary_main(Datum arg)
{
    bool recover = true;
    bool draining = false;
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
    int flushed_stats_generation = fixture_stats_flush_generation;
#endif

    (void) arg;
    pqsignal(SIGTERM, stop_worker);
    pqsignal(SIGINT, StatementCancelHandler);
    pqsignal(SIGHUP, SignalHandlerForConfigReload);
    BackgroundWorkerUnblockSignals();
    BackgroundWorkerInitializeConnection(database, NULL, 0);
    group_commit = split_workers;
    harness_summary_register_publisher();
    while (!stopping)
    {
        long wait_ms = -1;
        ResetLatch(MyLatch);
        check_idle_interrupts();
        if (ConfigReloadPending)
        {
            ConfigReloadPending = false;
            ProcessConfigFile(PGC_SIGHUP);
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
            if (fixture_stats_flush_generation != flushed_stats_generation)
            {
                pgstat_report_stat(true);
                flushed_stats_generation = fixture_stats_flush_generation;
                elog(LOG, "RELMOOR publisher statistics flushed at generation %d", flushed_stats_generation);
            }
#endif
        }
        if (!harness_split_identity_gen())
        {
            recover = true;
            wait_ms = 250;
        }
        else if (recover || harness_summary_take_work())
        {
            int consumed = 0;
            /* Keep the notification armed during the coalescing interval;
             * multiple concurrent commits cause at most one latch signal. */
            if (!draining)
                pg_usleep(4000L);
            harness_summary_take_work();
            int status = harness_session_publish_summaries(&consumed);
            if (group_commit)
                submit_wal_batch();
            if (status == HARNESS_PG_UNUSABLE || status == HARNESS_PG_CORRUPT)
                elog(ERROR, "summary publisher could not recover its transaction");
            pgstat_report_stat(false);
            draining = status == HARNESS_PG_COMMITTED && consumed >= 128;
            recover = status != HARNESS_PG_COMMITTED || consumed < 0 || draining;
            wait_ms = recover ? (consumed >= 128 ? 0 : 4) : -1;
        }
        if (!stopping)
            WaitLatch(MyLatch, WL_LATCH_SET | WL_EXIT_ON_PM_DEATH | (wait_ms >= 0 ? WL_TIMEOUT : 0),
                      wait_ms, PG_WAIT_EXTENSION);
    }
    proc_exit(0);
}

void
harness_worker_main(Datum arg)
{
    (void) arg;
    run_worker(false, 0);
}

void
harness_database_main(Datum arg)
{
    run_worker(true, DatumGetInt32(arg));
}

Datum
harness_pg_spi_value(int result)
{
    bool is_null;
    Datum value;
    if (result != SPI_OK_SELECT || SPI_processed != 1 || !SPI_tuptable)
        elog(ERROR, "RELMOOR application expected one SPI row (%d)", result);
    value = SPI_getbinval(SPI_tuptable->vals[0], SPI_tuptable->tupdesc, 1, &is_null);
    if (is_null)
        elog(ERROR, "RELMOOR application expected a non-null SPI result");
    return value;
}


