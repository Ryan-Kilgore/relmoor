#include "pg/channel_internal.h"

/* Sessions installs this hook in every backend via shared preload. */
extern void harness_session_set_invalidator(void (*)(const uint8_t session[16]));

PG_FUNCTION_INFO_V1(harness_app_fence_dispatch);
PG_FUNCTION_INFO_V1(harness_app_v2_wake_tool_scheduler);
PG_FUNCTION_INFO_V1(harness_app_v2_wake_ready_scheduler);

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
extern void harness_fixture_v2_split_attach(bool quiet) __attribute__((weak));
#endif

SplitMemory *channels;
SplitMemory *shared;
SplitHistory *history_writers;
SplitDurability *durability;
int db_worker_count = 1;
static int active_channel;
enum HarnessSplitRole role;
uint64 token, generation, partner;
static bool exit_registered, paired;
static struct EndpointLocal {
    uint64 token, generation, partner;
    bool lane_borrow[HARNESS_SPLIT_LANES];
    ReplayRecord *replay_borrow[HARNESS_SPLIT_ATTACHMENTS];
} local[HARNESS_SPLIT_MAX_WORKERS][2];
bool *lane_borrow = local[0][HARNESS_SPLIT_IO].lane_borrow;
ReplayRecord **replay_borrow = local[0][HARNESS_SPLIT_IO].replay_borrow;

void
harness_split_set_workers(int count)
{
    if (count < 1) count = 1;
    if (count > HARNESS_SPLIT_MAX_WORKERS) count = HARNESS_SPLIT_MAX_WORKERS;
    db_worker_count = count;
}

int
harness_split_worker_count(void)
{
    return db_worker_count;
}

static void
wake_secondaries(void)
{
    for (int i = 1; i < db_worker_count; ++i)
        channel_notify(&channels[i], HARNESS_SPLIT_DB);
}

uint64_t
harness_split_identity_gen(void)
{
    if (!channels) return 0;
    uint64 ready = pg_atomic_read_u64(&channels[0].ready);
    return ready == pg_atomic_read_u64(&channels[0].endpoint[HARNESS_SPLIT_DB]) ? ready : 0;
}

bool
channel_uuid_valid(const unsigned char id[16])
{
    static const unsigned char zero[16];

    return id && memcmp(id, zero, sizeof(zero)) != 0;
}

static bool
role_valid(enum HarnessSplitRole endpoint)
{
    return endpoint == HARNESS_SPLIT_IO || endpoint == HARNESS_SPLIT_DB;
}

static uint64
owner(enum HarnessSplitRole endpoint)
{
    return pg_atomic_read_u64(&shared->endpoint[endpoint]);
}

static PGPROC *
endpoint_proc(uint64 value)
{
    return value ? GetPGProcByNumber((ProcNumber) ((uint32) value - 1)) : NULL;
}

void
channel_notify(SplitMemory *channel, enum HarnessSplitRole endpoint)
{
    PGPROC *proc;

    if (!channel || !role_valid(endpoint))
        return;
    if (endpoint == HARNESS_SPLIT_DB)
        pg_atomic_fetch_add_u64(&channel->db_change, 1);
    proc = endpoint_proc(pg_atomic_read_u64(&channel->endpoint[endpoint]));
    /* The sole effect of a concurrently recycled proc number is a wake. */
    if (proc)
        SetLatch(&proc->procLatch);
}

/* A caller that already mutated channel zero under its writer lock supplies
 * that result and starts at one. No latch operation runs under a spinlock. */
void
channel_visit(int first, unsigned primary_wake, ChannelMutation mutate, const void *arg)
{
    unsigned wake = primary_wake;
    if (primary_wake & WAKE_DB) channel_notify(channels, HARNESS_SPLIT_DB);
    for (int i = first; i < db_worker_count; ++i) {
        SplitMemory *channel = &channels[i];
        SpinLockAcquire(&channel->lock);
        unsigned local = mutate(channel, arg);
        SpinLockRelease(&channel->lock);
        if (local & WAKE_DB) channel_notify(channel, HARNESS_SPLIT_DB);
        wake |= local;
    }
    if (wake & WAKE_IO) channel_notify(channels, HARNESS_SPLIT_IO);
}

void
harness_split_notify(enum HarnessSplitRole endpoint)
{
    channel_notify(shared, endpoint);
}

enum HarnessSplitRole
channel_other_role(void)
{
    return role == HARNESS_SPLIT_IO ? HARNESS_SPLIT_DB : HARNESS_SPLIT_IO;
}

int
harness_split_pid(enum HarnessSplitRole endpoint)
{
    PGPROC *proc = shared && role_valid(endpoint) ? endpoint_proc(owner(endpoint)) : NULL;

    return proc ? proc->pid : 0;
}

size_t
harness_split_shmem_size(void)
{
    return (size_t) db_worker_count * sizeof(SplitMemory);
}

uint64_t
harness_split_db_change(void)
{
    return shared ? pg_atomic_read_u64(&shared->db_change) : 0;
}

uint64_t
harness_split_history_change(void)
{
    return shared ? pg_atomic_read_u64(&shared->history_change) : 0;
}

uint64_t
harness_split_take_history_dirty(void)
{
    if (!channel_is_role(HARNESS_SPLIT_DB) || !pg_atomic_read_u64(&shared->history_dirty))
        return 0;
    return pg_atomic_exchange_u64(&shared->history_dirty, 0);
}

bool tool_wake_pending, ready_wake_pending, summary_queue_pending, summary_publication_pending;

void
harness_split_summary_queued(void)
{
    summary_queue_pending = shared != NULL;
}

PG_FUNCTION_INFO_V1(harness_app_v2_summary_published);
Datum
harness_app_v2_summary_published(PG_FUNCTION_ARGS)
{
    (void) fcinfo;
    summary_publication_pending = shared != NULL;
    PG_RETURN_VOID();
}

bool
harness_summary_has_publisher(void)
{
    return channels && pg_atomic_read_u64(&channels->summary_publisher) != 0;
}

static void
release_summary_publisher(int code, Datum arg)
{
    (void) code;
    (void) arg;
    pg_atomic_write_u64(&channels->summary_publisher, 0);
    channel_notify(channels, HARNESS_SPLIT_DB);
}

void
channel_notify_summary_publisher(void)
{
    PGPROC *proc = endpoint_proc(pg_atomic_read_u64(&channels->summary_publisher));

    if (proc)
        SetLatch(&proc->procLatch);
}

void
harness_summary_register_publisher(void)
{
    before_shmem_exit(release_summary_publisher, (Datum) 0);
    pg_atomic_write_u64(&channels->summary_publisher, (uint32) MyProcNumber + 1);
}

bool
harness_summary_take_work(void)
{
    return pg_atomic_exchange_u32(&channels->summary_pending, 0) != 0;
}

uint64_t
harness_split_summary_queue_change(void)
{
    return shared ? pg_atomic_read_u64(&shared->summary_queue_change) : 0;
}

uint64_t
harness_split_summary_publication_change(void)
{
    return shared ? pg_atomic_read_u64(&shared->summary_publication_change) : 0;
}

uint64_t
harness_split_tool_change(void)
{
    return shared ? pg_atomic_read_u64(&shared->tool_change) : 0;
}

uint64_t
harness_split_ready_change(void)
{
    return shared ? pg_atomic_read_u64(&shared->ready_change) : 0;
}

Datum
harness_app_v2_wake_tool_scheduler(PG_FUNCTION_ARGS)
{
    if (!CALLED_AS_TRIGGER(fcinfo))
        elog(ERROR, "invalid RELMOOR tool wake trigger context");
    if (shared)
        tool_wake_pending = true;
    PG_RETURN_POINTER(NULL);
}

Datum
harness_app_v2_wake_ready_scheduler(PG_FUNCTION_ARGS)
{
    if (!CALLED_AS_TRIGGER(fcinfo))
        elog(ERROR, "invalid RELMOOR ready wake trigger context");
    if (shared)
        ready_wake_pending = true;
    PG_RETURN_POINTER(NULL);
}

static void
request_memory(void *arg)
{
    (void) arg;
    ShmemRequestStruct(.name = "RELMOOR split workers",
                       .size = harness_split_shmem_size(),
                       .ptr = (void **) &channels);
    ShmemRequestStruct(.name = "RELMOOR history writers",
                       .size = sizeof(*history_writers),
                       .ptr = (void **) &history_writers);
    ShmemRequestStruct(.name = "RELMOOR WAL durability",
                       .size = sizeof(*durability),
                       .ptr = (void **) &durability);
}

static void
init_memory(void *arg)
{
    (void) arg;
    pg_atomic_init_u32(&history_writers->writer_keys, 0);
    for (unsigned i = 0; i < SESSION_WRITER_SHARDS; ++i)
    {
        SessionWriterShard *shard = &history_writers->shards[i];

        SpinLockInit(&shard->lock);
        shard->used = 0;
    }
    pg_atomic_init_u32(&durability->durable_commits_in_progress, 0);
    pg_atomic_init_u64(&durability->max_async_durable_lsn, 0);
    pg_atomic_init_u64(&durability->flush_requested, 0);
    pg_atomic_init_u32(&durability->flush_worker, 0);
    for (int i = 0; i < db_worker_count; ++i)
    {
        SplitMemory *ch = &channels[i];
        SpinLockInit(&ch->lock);
        pg_atomic_init_u64(&ch->endpoint[HARNESS_SPLIT_IO], 0);
        pg_atomic_init_u64(&ch->endpoint[HARNESS_SPLIT_DB], 0);
        pg_atomic_init_u64(&ch->serial, 0);
        pg_atomic_init_u64(&ch->ready, 0);
        pg_atomic_init_u64(&ch->ready_for, 0);
        pg_atomic_init_u64(&ch->attached, 0);
        pg_atomic_init_u64(&ch->quiet_for, 0);
        pg_atomic_init_u64(&ch->db_change, 0);
        pg_atomic_init_u64(&ch->history_change, 0);
        pg_atomic_init_u64(&ch->history_dirty, 0);
        for (unsigned j = 0; j < SESSION_WRITER_SHARDS; ++j)
            pg_atomic_init_u64(&ch->history_subscribers[j], 0);
        pg_atomic_init_u64(&ch->tool_change, 0);
        pg_atomic_init_u64(&ch->replay_work_change, 0);
        pg_atomic_init_u64(&ch->ready_change, 0);
        pg_atomic_init_u64(&ch->summary_queue_change, 0);
        pg_atomic_init_u64(&ch->summary_publisher, 0);
        pg_atomic_init_u32(&ch->summary_pending, 0);
        pg_atomic_init_u64(&ch->summary_publication_change, 0);
        pg_atomic_init_u64(&ch->recovered_primary, 0);
        pg_atomic_init_u32(&ch->database, InvalidOid);
        ch->state.credentials_dirty = false;
    }
    active_channel = 0;
    shared = &channels[0];
}


void
harness_split_register(void)
{
    static const ShmemCallbacks callbacks = {.request_fn = request_memory, .init_fn = init_memory};

    RegisterShmemCallbacks(&callbacks);
    RegisterXactCallback(channel_writer_xact, NULL);
    harness_session_set_invalidator(harness_split_frontier_invalidate);
}

static void
forget_local(void)
{
    generation = 0;
    memset(lane_borrow, 0, sizeof(local[0][0].lane_borrow));
    memset(replay_borrow, 0, sizeof(local[0][0].replay_borrow));
}

static void
retire_owner(uint64 expected)
{
    if (pg_atomic_compare_exchange_u64(&shared->endpoint[role], &expected, 0)) {
        harness_split_notify(channel_other_role());
        if (active_channel == 0 && role == HARNESS_SPLIT_DB)
            wake_secondaries();
    }
}

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
/* Exercise the retiring generation's CAS again after a successor owns this endpoint. */
void
harness_fixture_repeat_retirement(uint64_t retired)
{
    retire_owner(retired);
}
#endif

static void
exit_endpoint(int code, Datum arg)
{
    uint64 expected = token;

    (void) code;
    (void) arg;
    if (!expected)
        return;
    /* No shared spinlock, credential copy, SQL nor allocator on exit. A
     * replacement generation scrubs old credential storage after quiescence. */
    forget_local();
    token = partner = 0;
    local[active_channel][role].token = 0;
    local[active_channel][role].generation = 0;
    local[active_channel][role].partner = 0;
    retire_owner(expected);
}

int
harness_split_select_worker(int worker)
{
    int previous = active_channel;
    if (!channels || worker < 0 || worker >= db_worker_count)
        return -1;
    if (worker == active_channel && shared == &channels[worker])
        return previous;
    local[active_channel][role].token = token;
    local[active_channel][role].generation = generation;
    local[active_channel][role].partner = partner;
    active_channel = worker;
    shared = &channels[worker];
    token = local[worker][role].token;
    generation = local[worker][role].generation;
    partner = local[worker][role].partner;
    lane_borrow = local[worker][role].lane_borrow;
    replay_borrow = local[worker][role].replay_borrow;
    return previous;
}

void
harness_split_select(enum HarnessSplitRole next)
{
    if (!paired || next == role)
        return;
    Assert(role_valid(next));
    local[active_channel][role].token = token;
    local[active_channel][role].generation = generation;
    local[active_channel][role].partner = partner;
    role = next;
    token = local[active_channel][next].token;
    generation = local[active_channel][next].generation;
    partner = local[active_channel][next].partner;
    lane_borrow = local[active_channel][next].lane_borrow;
    replay_borrow = local[active_channel][next].replay_borrow;
}

static void
exit_pair(int code, Datum arg)
{
    if (paired)
    {
        harness_split_select(HARNESS_SPLIT_IO);
        exit_endpoint(code, arg);
        harness_split_select(HARNESS_SPLIT_DB);
        exit_endpoint(code, arg);
        return;
    }
    if (role == HARNESS_SPLIT_IO && db_worker_count > 1 && channels)
    {
        for (int ch = 0; ch < db_worker_count; ++ch)
        {
            harness_split_select_worker(ch);
            exit_endpoint(code, arg);
        }
        return;
    }
    exit_endpoint(code, arg);
}

bool
harness_split_open(enum HarnessSplitRole endpoint)
{
    uint64 next, expected = 0;

    if (!shared && channels)
        shared = &channels[active_channel];
    if (!shared || !role_valid(endpoint) || token || !MyProc ||
        (endpoint == HARNESS_SPLIT_DB && !OidIsValid(MyDatabaseId)))
        return false;
    next = pg_atomic_fetch_add_u64(&shared->serial, 1) + 1;
    if (next > UINT32_MAX)
        return false;
    next = (next << 32) | ((uint32) MyProcNumber + 1);
    if (!exit_registered)
    {
        before_shmem_exit(exit_pair, (Datum) 0);
        exit_registered = true;
    }
    if (!pg_atomic_compare_exchange_u64(&shared->endpoint[endpoint], &expected, next))
        return false;
    token = next;
    role = endpoint;
    local[active_channel][endpoint].token = next;
    harness_split_notify(channel_other_role());
    lane_borrow = local[active_channel][endpoint].lane_borrow;
    replay_borrow = local[active_channel][endpoint].replay_borrow;
    return true;
}

bool
harness_split_open_worker(enum HarnessSplitRole endpoint, int worker)
{
    if (!channels || worker < 0 || worker >= db_worker_count || !role_valid(endpoint))
        return false;
    if (!token && active_channel == 0)
        role = endpoint;
    harness_split_select_worker(worker);
    return harness_split_open(endpoint);
}

bool
harness_split_open_pair(void)
{
    if (!harness_split_open(HARNESS_SPLIT_IO))
        return false;
    paired = true;
    harness_split_select(HARNESS_SPLIT_DB);
    if (harness_split_open(HARNESS_SPLIT_DB))
        return true;
    exit_pair(0, (Datum) 0);
    return false;
}

void
harness_split_retire(void)
{
    exit_pair(0, (Datum) 0);
}

static bool
identity_current(SplitMemory *channel)
{
    uint64 identity = pg_atomic_read_u64(&channel->recovered_primary);
    return identity && identity == harness_split_identity_gen();
}

static bool
pair_live(SplitMemory *channel, uint64 gen, uint64 io)
{
    return gen && io && identity_current(channel) && pg_atomic_read_u64(&channel->endpoint[HARNESS_SPLIT_DB]) == gen && pg_atomic_read_u64(&channel->endpoint[HARNESS_SPLIT_IO]) == io &&
        pg_atomic_read_u64(&channel->ready) == gen && pg_atomic_read_u64(&channel->ready_for) == io &&
        pg_atomic_read_u64(&channel->attached) == gen;
}

uint64
channel_active_generation(SplitMemory *channel)
{
    uint64 gen = pg_atomic_read_u64(&channel->ready);
    uint64 io = pg_atomic_read_u64(&channel->ready_for);

    if (!pair_live(channel, gen, io))
        return 0;
    pg_read_barrier();
    return gen;
}

bool
harness_split_live(void)
{
    return token && pair_live(shared, generation, role == HARNESS_SPLIT_IO ? token : partner);
}

bool
harness_split_io_live(unsigned worker, uint64_t expected)
{
    if (!channels || worker >= (unsigned) db_worker_count)
        return false;
    const uint64 io = (int) worker == active_channel && role == HARNESS_SPLIT_IO ?
        token : local[worker][HARNESS_SPLIT_IO].token;
    return pair_live(&channels[worker], expected, io);
}

static void
reset_state(void)
{
    Runtime *state = &shared->state;

    pg_atomic_write_u64(&shared->ready, 0);
    pg_atomic_write_u64(&shared->attached, 0);
    /* Drain the last metadata accessor after disarming the old generation.
     * I/O's quiet acknowledgement excludes in-progress payload copies. */
    SpinLockAcquire(&shared->lock);
    SpinLockRelease(&shared->lock);
    channel_scrub_credentials();
    memset(state, 0, sizeof(*state));
    state->database = MyDatabaseId;
    pg_atomic_write_u32(&shared->database, MyDatabaseId);
    pg_atomic_write_u64(&shared->history_dirty, 0);
    for (unsigned i = 0; i < SESSION_WRITER_SHARDS; ++i)
        pg_atomic_write_u64(&shared->history_subscribers[i], 0);
    for (unsigned i = 0; i < REPLAY_BLOCKS; ++i)
        state->free_blocks[i] = (uint16) i;
    state->free_count = REPLAY_BLOCKS;
}

static bool
io_handshake(uint64 db)
{
    return db && identity_current(shared) && owner(HARNESS_SPLIT_DB) == db && owner(HARNESS_SPLIT_IO) == token &&
        pg_atomic_read_u64(&shared->ready) == db && pg_atomic_read_u64(&shared->ready_for) == token;
}

static void
io_quiet(void)
{
    uint64 old = generation;
    uint64 db;

    forget_local();
    db = owner(HARNESS_SPLIT_DB);
    if (old)
    {
        if (old != db)
            channel_scrub_credentials();
        (void) pg_atomic_compare_exchange_u64(&shared->attached, &old, 0);
    }
    if (db != pg_atomic_read_u64(&shared->quiet_for))
    {
        /* The DB may reinitialize as soon as it observes this publication. */
        pg_write_barrier();
        pg_atomic_write_u64(&shared->quiet_for, db);
        harness_split_notify(HARNESS_SPLIT_DB);
    }
}

int
harness_split_sync(uint64_t *out, bool *counterpart_attached)
{
    *out = 0;
    *counterpart_attached = false;
    if (!token)
        return HARNESS_SPLIT_ERROR;
    if (role == HARNESS_SPLIT_DB)
    {
        uint64 io = owner(HARNESS_SPLIT_IO);

        if (partner && io != partner)
        {
            if (generation)
                channel_scrub_credentials();
            return HARNESS_SPLIT_GONE;
        }
        if (!io || (!partner && pg_atomic_read_u64(&shared->quiet_for) != token))
            return HARNESS_SPLIT_WAIT;
        if (!partner)
        {
            pg_read_barrier();
            partner = io;
            reset_state();
            if (owner(HARNESS_SPLIT_IO) != partner)
                return HARNESS_SPLIT_GONE;
            generation = token;
        }
    }
    else
    {
        uint64 db = owner(HARNESS_SPLIT_DB);

        if (generation && !harness_split_live())
            io_quiet();
        if (!generation)
        {
            if (!io_handshake(db))
            {
                io_quiet();
                return HARNESS_SPLIT_WAIT;
            }
            generation = db;
            pg_atomic_write_u64(&shared->attached, db);
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
            if (harness_fixture_v2_split_attach)
                harness_fixture_v2_split_attach(false);
#endif
            if (!io_handshake(db))
            {
                /* A failed recheck must not leave either a generation or an
                 * attachment acknowledgement behind. */
                io_quiet();
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
                if (harness_fixture_v2_split_attach)
                    harness_fixture_v2_split_attach(true);
#endif
                return HARNESS_SPLIT_WAIT;
            }
            pg_read_barrier();
            harness_split_notify(HARNESS_SPLIT_DB);
        }
    }
    *out = generation;
    *counterpart_attached = harness_split_live();
    return HARNESS_SPLIT_OK;
}

bool
harness_split_ready(uint64_t identity)
{
    if (!token || role != HARNESS_SPLIT_DB || generation != token || owner(HARNESS_SPLIT_IO) != partner)
        return false;
    if (owner(HARNESS_SPLIT_DB) != token || !identity ||
        identity != (active_channel ? harness_split_identity_gen() : token))
        return false;
    pg_atomic_write_u64(&shared->recovered_primary, identity);
    pg_atomic_write_u64(&shared->ready_for, partner);
    pg_write_barrier();
    pg_atomic_write_u64(&shared->ready, generation);
    if (owner(HARNESS_SPLIT_DB) != token || owner(HARNESS_SPLIT_IO) != partner || !identity_current(shared))
    {
        uint64 expected = generation;
        pg_atomic_compare_exchange_u64(&shared->ready, &expected, 0);
        return false;
    }
    if (!active_channel) wake_secondaries();
    harness_split_notify(HARNESS_SPLIT_IO);
    return true;
}
