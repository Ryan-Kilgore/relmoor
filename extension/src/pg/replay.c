#include "pg/channel_internal.h"
#include "pg/spi.h"

#include "common/hashfn.h"
#include "port/pg_bitutils.h"

static unsigned
writer_shard(Oid database, const unsigned char session[16])
{
    return hash_combine(database, hash_bytes(session, 16)) & (SESSION_WRITER_SHARDS - 1);
}

static uint64
slot_bit(unsigned slot)
{
    return UINT64CONST(1) << (slot - 1);
}

uint64_t
harness_split_replay_work_change(void)
{
    return pg_atomic_read_u64(&shared->replay_work_change);
}

static void
clear_replay_wait(SplitMemory *channel, Attachment *a)
{
    if (a->wait_blocks)
    {
        Assert(channel->state.replay_waiters);
        --channel->state.replay_waiters;
        a->wait_blocks = 0;
        ++channel->state.replay_credit;
    }
}

void
channel_retire_attachment(SplitMemory *channel, Attachment *a)
{
    if (!a->retiring)
    {
        if (channel_uuid_valid(a->session))
        {
            const unsigned shard = writer_shard(channel->state.database, a->session);
            const uint64 bit = slot_bit(a->route.slot);

            pg_atomic_fetch_and_u64(&channel->history_subscribers[shard], ~bit);
            if (pg_atomic_read_u64(&channel->history_dirty) & bit)
                pg_atomic_fetch_and_u64(&channel->history_dirty, ~bit);
        }
        pg_atomic_fetch_add_u64(&channel->replay_work_change, 1);
    }
    a->retiring = true;
    a->frontier.execution = 0;
    clear_replay_wait(channel, a);
}

static struct WriterKey
{
    unsigned char session[16];
    unsigned shard;
} writer_keys[SESSION_WRITERS];
static unsigned writer_count;
int
harness_split_attachment_reserve(const HarnessSplitRoute *association,
                                  const unsigned char id[16], HarnessSplitRoute *out)
{
    int result = HARNESS_SPLIT_GONE;

    if (!channel_is_role(HARNESS_SPLIT_IO) || !association || association->slot || !channel_uuid_valid(id) || !out)
        return HARNESS_SPLIT_ERROR;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(association, HARNESS_SPLIT_CLIENT))
    {
        Attachment *available = NULL;
        unsigned slot = 0;

        result = HARNESS_SPLIT_WAIT;
        for (unsigned i = 0; i < HARNESS_SPLIT_ATTACHMENTS; ++i)
        {
            Attachment *a = &shared->state.attachments[i];

            if (a->route.slot && memcmp(a->route.attachment, id, 16) == 0)
            {
                available = NULL;
                result = HARNESS_SPLIT_ERROR;
                break;
            }
            if (!a->route.slot && !available)
            {
                available = a;
                slot = i + 1;
            }
        }
        if (available && shared->state.attachment_high != UINT64_MAX)
        {
            available->route = *association;
            available->route.slot = slot;
            available->route.slot_generation = ++shared->state.attachment_high;
            memcpy(available->route.attachment, id, 16);
            available->frontier.version = 1;
            *out = available->route;
            result = HARNESS_SPLIT_OK;
        }
    }
    SpinLockRelease(&shared->lock);
    return result;
}

bool
harness_split_attachment_session(const HarnessSplitRoute *route, const unsigned char session[16])
{
    bool ok = false;

    if (!channel_is_role(HARNESS_SPLIT_DB) || !route || !route->slot || !channel_uuid_valid(session))
        return false;
    const unsigned shard = writer_shard(MyDatabaseId, session);
    SessionWriterShard *writers = &history_writers->shards[shard];

    /* Register under the writer shard too: either completion sees the
     * attachment or its initial replay starts after completion. */
    SpinLockAcquire(&writers->lock);
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(route, HARNESS_SPLIT_CLIENT))
    {
        Attachment *a = channel_find_attachment(route);

        if (!channel_uuid_valid(a->session))
        {
            memcpy(a->session, session, 16);
            pg_atomic_fetch_or_u64(&shared->history_subscribers[shard], slot_bit(route->slot));
        }
        ok = memcmp(a->session, session, 16) == 0;
    }
    SpinLockRelease(&shared->lock);
    SpinLockRelease(&writers->lock);
    return ok;
}

bool
harness_split_attachment_get(unsigned slot, HarnessSplitRoute *out, bool *retiring)
{
    const Attachment *a;
    bool found = false;

    if (!token || !slot || slot > HARNESS_SPLIT_ATTACHMENTS || !out || !retiring)
        return false;
    a = &shared->state.attachments[slot - 1];
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && a->route.slot)
    {
        *out = a->route;
        *retiring = a->retiring;
        found = true;
    }
    SpinLockRelease(&shared->lock);
    return found;
}

void
harness_split_attachment_retire(const HarnessSplitRoute *route)
{
    Attachment *a = NULL;

    if (!token || !route)
        return;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && (a = channel_find_attachment(route)))
        channel_retire_attachment(shared, a);
    SpinLockRelease(&shared->lock);
    if (a)
        harness_split_notify(channel_other_role());
}

static void
free_replay(const ReplayRecord *record)
{
    Runtime *state = &shared->state;
    unsigned count = BLOCK_COUNT(record->size);

    Assert(state->free_count + count <= REPLAY_BLOCKS);
    memcpy(state->free_blocks + state->free_count, record->blocks, count * sizeof(record->blocks[0]));
    state->free_count += count;
    ++state->replay_credit;
}

static void
drop_preview(Attachment *a)
{
    free_replay(&a->preview);
    a->has_preview = false;
}

void
harness_split_attachment_ack(const HarnessSplitRoute *route)
{
    Attachment *a;
    bool notify = false;

    if (!token || !route)
        return;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && (a = channel_find_attachment(route)) && a->retiring)
    {
        if (role == HARNESS_SPLIT_IO && !(a->acks & IO_ACK))
        {
            /* A DB copy not yet published owns its reserved blocks separately;
             * after seeing retirement it returns those blocks itself. */
            replay_borrow[route->slot - 1] = NULL;
            if (a->has_preview)
                drop_preview(a);
            while (a->count)
            {
                free_replay(&a->records[a->head]);
                a->head = (a->head + 1) % HARNESS_SPLIT_REPLAY_RECORDS;
                --a->count;
            }
            a->acks |= IO_ACK;
            notify = true;
        }
        else if (role == HARNESS_SPLIT_DB && !(a->acks & DB_ACK))
        {
            a->acks |= DB_ACK;
            notify = true;
        }
        if (a->acks == (DB_ACK | IO_ACK))
        {
            /* Descriptors are owned by the inactive slot until overwritten. */
            memset(a, 0, offsetof(Attachment, records));
        }
    }
    SpinLockRelease(&shared->lock);
    if (notify)
        harness_split_notify(channel_other_role());
}

static bool
same_frontier(const HarnessSplitFrontier *a, const HarnessSplitFrontier *b)
{
    return a->version == b->version && a->latest == b->latest &&
        a->execution == b->execution && a->epoch == b->epoch;
}

static void
invalidate_frontier(Attachment *a)
{
    if (a->frontier.version != UINT64_MAX)
        ++a->frontier.version;
    a->frontier.execution = 0;
}

/* The writer shard is held across the preview fence. Only channels with a
 * candidate subscriber need their IPC lock; a hash collision is not a wake. */
static bool
invalidate_session(unsigned shard, const unsigned char session[16], bool completed)
{
    bool changed = false;

    for (int i = 0; i < db_worker_count; ++i)
    {
        SplitMemory *channel = &channels[i];
        pg_atomic_uint64 *subscribers = &channel->history_subscribers[shard];
        uint64 dirty = 0;

        if (pg_atomic_read_u32(&channel->database) != MyDatabaseId || !pg_atomic_read_u64(subscribers))
            continue;
        SpinLockAcquire(&channel->lock);
        if (channel_active_generation(channel) && channel->state.database == MyDatabaseId)
        {
            uint64 candidates = pg_atomic_read_u64(subscribers);

            while (candidates)
            {
                const unsigned slot = pg_rightmost_one_pos64(candidates);
                Attachment *a = &channel->state.attachments[slot];

                candidates &= candidates - 1;
                if (memcmp(a->session, session, 16) == 0)
                {
                    invalidate_frontier(a);
                    dirty |= slot_bit(slot + 1);
                }
            }
            if (completed && dirty)
                pg_atomic_fetch_or_u64(&channel->history_dirty, dirty);
        }
        SpinLockRelease(&channel->lock);
        changed |= dirty != 0;
    }
    return changed;
}

static SessionWriter *
find_writer(SessionWriterShard *shard, const unsigned char session[16])
{
    for (unsigned i = 0; i < shard->used; ++i)
    {
        SessionWriter *w = &shard->writers[i];

        if (w->database == MyDatabaseId && memcmp(w->session, session, 16) == 0)
            return w;
    }
    return NULL;
}

static bool
reserve_writer_key(void)
{
    pg_atomic_uint32 *keys = &history_writers->writer_keys;
    uint32 used = pg_atomic_read_u32(keys);

    while (used < SESSION_WRITERS)
        if (pg_atomic_compare_exchange_u32(keys, &used, used + 1))
            return true;
    return false;
}

void
harness_split_frontier_invalidate(const unsigned char session[16])
{
    SessionWriterShard *shard;
    SessionWriter *w;
    unsigned index;
    bool changed;

    if (!channels || !OidIsValid(MyDatabaseId) || !channel_uuid_valid(session))
        return;
    for (unsigned i = 0; i < writer_count; ++i)
        if (memcmp(writer_keys[i].session, session, 16) == 0)
            return;

    /* Mark even without a subscriber: Open/Attach can begin while the
     * mutation is private. Marks outlive IPC generation resets. */
    index = writer_shard(MyDatabaseId, session);
    shard = &history_writers->shards[index];
    SpinLockAcquire(&shard->lock);
    w = find_writer(shard, session);
    if (!w)
    {
        if (!reserve_writer_key())
        {
            SpinLockRelease(&shard->lock);
            ereport(ERROR, (errcode(ERRCODE_PROGRAM_LIMIT_EXCEEDED),
                            errmsg("too many concurrent RELMOOR history writers")));
        }
        w = &shard->writers[shard->used++];
        w->database = MyDatabaseId;
        memcpy(w->session, session, 16);
        w->count = 0;
    }
    Assert(writer_count < SESSION_WRITERS);
    memcpy(writer_keys[writer_count].session, session, 16);
    writer_keys[writer_count++].shard = index;
    ++w->count;
    changed = invalidate_session(index, session, false);
    SpinLockRelease(&shard->lock);
    if (changed)
        channel_notify(channels, HARNESS_SPLIT_IO);
}

static void
wake_after_xact(bool commit, bool history_changed, bool wake_io)
{
    for (int i = 0; i < db_worker_count; ++i)
    {
        SplitMemory *channel = &channels[i];
        bool wake_db = history_changed;

        if (pg_atomic_read_u32(&channel->database) != MyDatabaseId)
            continue;
        if (history_changed)
            pg_atomic_fetch_add_u64(&channel->history_change, 1);
        if (commit && i == 0 && summary_queue_pending)
        {
            pg_atomic_fetch_add_u64(&channel->summary_queue_change, 1);
            if (!harness_summary_has_publisher())
                wake_db = true;
            else if (pg_atomic_exchange_u32(&channel->summary_pending, 1) == 0)
                channel_notify_summary_publisher();
        }
        if (commit && summary_publication_pending)
        {
            pg_atomic_fetch_add_u64(&channel->summary_publication_change, 1);
            wake_db = true;
        }
        if (commit && tool_wake_pending)
        {
            pg_atomic_fetch_add_u64(&channel->tool_change, 1);
            wake_db = true;
        }
        if (commit && ready_wake_pending)
        {
            pg_atomic_fetch_add_u64(&channel->ready_change, 1);
            wake_db = true;
        }
        if (wake_db)
            channel_notify(channel, HARNESS_SPLIT_DB);
    }
    if (wake_io)
        channel_notify(channels, HARNESS_SPLIT_IO);
}

void
channel_writer_xact(XactEvent event, void *arg)
{
    bool commit = event == XACT_EVENT_COMMIT || event == XACT_EVENT_PARALLEL_COMMIT;
    bool abort = event == XACT_EVENT_ABORT || event == XACT_EVENT_PARALLEL_ABORT;
    (void) arg;
    if (!channels) return;
    if (event == XACT_EVENT_PRE_PREPARE && (tool_wake_pending || ready_wake_pending || summary_queue_pending || summary_publication_pending || writer_count))
        ereport(ERROR, (errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
                        errmsg("RELMOOR scheduler and history changes cannot be prepared for two-phase commit")));
    if (!commit && !abort) return;
    const bool history_changed = writer_count != 0;
    bool wake_io = false;

    if (abort && writer_count && IsUnderPostmaster && !PostmasterIsAlive())
    {
        writer_count = 0;
        tool_wake_pending = ready_wake_pending = summary_queue_pending = summary_publication_pending = false;
        return;
    }
    /* A subtransaction abort conservatively retains the mark until the outer
     * transaction ends. Fence the old snapshot before dropping each mark,
     * so a publishing attachment cannot slip between these two operations. */
    while (writer_count)
    {
        const struct WriterKey *key = &writer_keys[--writer_count];
        SessionWriterShard *shard = &history_writers->shards[key->shard];
        SessionWriter *w;

        SpinLockAcquire(&shard->lock);
        w = find_writer(shard, key->session);
        Assert(w && w->count);
        wake_io |= invalidate_session(key->shard, key->session, true);
        if (--w->count == 0)
        {
            *w = shard->writers[--shard->used];
            pg_atomic_fetch_sub_u32(&history_writers->writer_keys, 1);
        }
        SpinLockRelease(&shard->lock);
    }
    if (history_changed || (commit && (tool_wake_pending || ready_wake_pending ||
                                      summary_queue_pending || summary_publication_pending)))
        wake_after_xact(commit, history_changed, wake_io);
    tool_wake_pending = ready_wake_pending = summary_queue_pending = summary_publication_pending = false;
}

uint64_t
harness_split_frontier_sample(const HarnessSplitRoute *route)
{
    uint64 version = 0;

    if (!channel_is_role(HARNESS_SPLIT_DB) || !route || !route->slot)
        return 0;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(route, HARNESS_SPLIT_CLIENT))
    {
        const Attachment *a = channel_find_attachment(route);

        if (a->frontier.version != UINT64_MAX && channel_uuid_valid(a->session))
            version = a->frontier.version;
    }
    SpinLockRelease(&shared->lock);
    return version;
}

bool
harness_split_frontier_publish(const HarnessSplitRoute *route, const HarnessSplitFrontier *frontier)
{
    SessionWriterShard *shard = NULL;
    bool ok = false;

    if (!channel_is_role(HARNESS_SPLIT_DB) || !route || !route->slot || !frontier ||
        !frontier->version || frontier->version == UINT64_MAX ||
        (!!frontier->execution != !!frontier->epoch))
        return false;
    /* Copy the shard number before taking shard -> channel in that order.
     * The complete route and frontier must still match on reacquire. */
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(route, HARNESS_SPLIT_CLIENT))
    {
        const Attachment *a = channel_find_attachment(route);

        if (a->frontier.version == frontier->version && channel_uuid_valid(a->session))
            shard = &history_writers->shards[writer_shard(MyDatabaseId, a->session)];
    }
    SpinLockRelease(&shared->lock);
    if (!shard)
        return false;

    SpinLockAcquire(&shard->lock);
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(route, HARNESS_SPLIT_CLIENT))
    {
        Attachment *a = channel_find_attachment(route);

        if (a->frontier.version == frontier->version && !find_writer(shard, a->session))
        {
            a->frontier = *frontier;
            ok = true;
        }
    }
    SpinLockRelease(&shared->lock);
    SpinLockRelease(&shard->lock);
    return ok;
}

static bool
durable_room(const Attachment *a, unsigned blocks)
{
    return a->count + a->has_preview < HARNESS_SPLIT_REPLAY_RECORDS &&
        (blocks <= BLOCK_COUNT(HARNESS_SPLIT_SMALL_MAX) || !a->large);
}

static const Attachment *
fair_head(void)
{
    const Attachment *oldest = NULL;

    if (!shared->state.replay_waiters)
        return NULL;
    for (unsigned i = 0; i < HARNESS_SPLIT_ATTACHMENTS; ++i)
    {
        const Attachment *a = &shared->state.attachments[i];

        if (a->wait_blocks && durable_room(a, a->wait_blocks) &&
            (!oldest || a->wait_order < oldest->wait_order))
            oldest = a;
    }
    return oldest;
}

static void
wait_replay(Attachment *a, unsigned blocks, uint64 sequence)
{
    if (!a->wait_blocks && blocks > BLOCK_COUNT(HARNESS_SPLIT_SMALL_MAX))
    {
        a->wait_sequence = sequence;
        a->wait_blocks = blocks;
        a->wait_order = ++shared->state.fair_order;
        ++shared->state.replay_waiters;
    }
}

static void
copy_blocks(const ReplayRecord *record, const HarnessSplitPart *parts, unsigned count)
{
    unsigned block = 0, offset = 0;

    for (unsigned i = 0; i < count; ++i)
    {
        const char *source = parts[i].data;
        size_t length = parts[i].size;

        while (length)
        {
            size_t step = Min(length, HARNESS_SPLIT_REPLAY_BLOCK - offset);

            memcpy(shared->arena[record->blocks[block]] + offset, source, step);
            source += step;
            length -= step;
            offset += step;
            if (offset == HARNESS_SPLIT_REPLAY_BLOCK)
            {
                ++block;
                offset = 0;
            }
        }
    }
}

static bool
preview_current(const Attachment *a, const HarnessSplitFrontier *frontier)
{
    return !a->count && a->frontier.execution && same_frontier(&a->frontier, frontier);
}

bool
harness_split_frontier_active(const HarnessSplitRoute *route, uint64 execution, unsigned epoch,
                              HarnessSplitFrontier *out)
{
    bool ready = false;
    if (!channel_is_role(HARNESS_SPLIT_IO) || !route || !route->slot || !execution || !epoch || !out)
        return false;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(route, HARNESS_SPLIT_CLIENT))
    {
        const Attachment *a = channel_find_attachment(route);
        if (!a->wait_blocks && !a->count && a->frontier.execution == execution && a->frontier.epoch == epoch)
        {
            *out = a->frontier;
            ready = true;
        }
    }
    SpinLockRelease(&shared->lock);
    return ready;
}

static int
send_replay(const HarnessSplitRoute *route, const HarnessSplitFrontier *frontier,
            const HarnessSplitPart *parts, unsigned count)
{
    Runtime *state;
    Attachment *a;
    const Attachment *oldest;
    ReplayRecord *record;
    size_t size;
    unsigned blocks;
    bool preview = frontier != NULL;

    if ((!channel_is_role(HARNESS_SPLIT_DB) && !(preview && channel_is_role(HARNESS_SPLIT_IO))) ||
        !route || !route->slot || !route->sequence ||
        !channel_parts_size(parts, count, preview ? HARNESS_SPLIT_PREVIEW_MAX : HARNESS_SPLIT_FRAME_MAX, &size) || !size)
        return HARNESS_SPLIT_ERROR;
    blocks = BLOCK_COUNT(size);
    state = &shared->state;
    SpinLockAcquire(&shared->lock);
    if (!harness_split_live() || !channel_route_current(route, HARNESS_SPLIT_CLIENT))
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_GONE;
    }
    a = channel_find_attachment(route);
    if (!channel_uuid_valid(a->session) || (preview && !preview_current(a, frontier)))
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_GONE;
    }
    if (!preview && a->wait_blocks &&
        (a->wait_sequence != route->sequence || a->wait_blocks != blocks))
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_ERROR;
    }
    if ((preview && (a->has_preview || a->preview_writing || a->wait_blocks)) ||
        (!preview && !durable_room(a, blocks)))
    {
        if (!preview)
            wait_replay(a, blocks, route->sequence);
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_WAIT;
    }
    if (preview && state->preview_serial == UINT64_MAX)
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_ERROR;
    }
    oldest = fair_head();
    /* Unreserved surplus stays usable by other streams. As I/O retires
     * blocks the oldest eligible large head owns them before small records. */
    if (blocks > state->free_count || (oldest && oldest != a && blocks + oldest->wait_blocks > state->free_count))
    {
        if (!preview)
            wait_replay(a, blocks, route->sequence);
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_WAIT;
    }
    if (!preview)
        clear_replay_wait(shared, a);
    else
        a->preview_writing = true;
    record = preview ? &a->preview : &a->records[a->tail];
    record->sequence = route->sequence;
    record->permit = preview ? ++state->preview_serial : 0;
    record->frontier = preview ? *frontier : (HarnessSplitFrontier) {0};
    record->size = size;
    record->claimed = false;
    state->free_count -= blocks;
    memcpy(record->blocks, state->free_blocks + state->free_count, blocks * sizeof(record->blocks[0]));
    SpinLockRelease(&shared->lock);

    const uint64 commit_lsn = preview ? 0 : harness_pg_delivery_lsn();
    record->commit_lsn = commit_lsn;
    copy_blocks(record, parts, count);

    SpinLockAcquire(&shared->lock);
    if (preview)
        a->preview_writing = false;
    if (!harness_split_live() || !channel_route_current(route, HARNESS_SPLIT_CLIENT) ||
        (preview && (!preview_current(a, frontier) || a->wait_blocks)))
    {
        free_replay(record);
        SpinLockRelease(&shared->lock);
        if (preview)
            harness_split_notify(HARNESS_SPLIT_DB);
        return HARNESS_SPLIT_GONE;
    }
    if (preview)
        a->has_preview = true;
    else
    {
        a->tail = (a->tail + 1) % HARNESS_SPLIT_REPLAY_RECORDS;
        ++a->count;
        a->large |= size > HARNESS_SPLIT_SMALL_MAX;
    }
    pg_atomic_fetch_add_u64(&shared->replay_work_change, 1);
    SpinLockRelease(&shared->lock);
    if (!harness_pg_defer_delivery_wake(commit_lsn))
        harness_split_notify(HARNESS_SPLIT_IO);
    return HARNESS_SPLIT_OK;
}

int
harness_split_replay_send(const HarnessSplitRoute *route, const HarnessSplitPart *parts, unsigned count)
{
    return send_replay(route, NULL, parts, count);
}

int
harness_split_preview_send(const HarnessSplitRoute *route, const HarnessSplitFrontier *frontier,
                           const HarnessSplitPart *parts, unsigned count)
{
    return frontier ? send_replay(route, frontier, parts, count) : HARNESS_SPLIT_ERROR;
}

void
harness_split_replay_cancel(const HarnessSplitRoute *route)
{
    Attachment *a;

    if (!channel_is_role(HARNESS_SPLIT_DB) || !route)
        return;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && (a = channel_find_attachment(route)) && a->wait_blocks &&
        a->wait_sequence == route->sequence)
        clear_replay_wait(shared, a);
    SpinLockRelease(&shared->lock);
}

int
harness_split_replay_peek(const HarnessSplitRoute *route, HarnessSplitReplayView *view)
{
    int result = HARNESS_SPLIT_GONE;
    bool retired = false;

    if (!channel_is_role(HARNESS_SPLIT_IO) || !route || !route->slot || !view)
        return HARNESS_SPLIT_ERROR;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(route, HARNESS_SPLIT_CLIENT))
    {
        Attachment *a = channel_find_attachment(route);
        ReplayRecord **borrow = &replay_borrow[route->slot - 1];

        if (!*borrow)
        {
            if (a->has_preview && (!preview_current(a, &a->preview.frontier) || a->wait_blocks))
            {
                drop_preview(a);
                retired = true;
            }
            if (a->count)
                *borrow = &a->records[a->head];
            else if (a->has_preview)
                *borrow = &a->preview;
        }
        result = HARNESS_SPLIT_WAIT;
        if (*borrow)
        {
            const ReplayRecord *d = *borrow;

            *view = (HarnessSplitReplayView) {.route = a->route, .frontier = d->frontier,
                                            .commit_lsn = d->commit_lsn, .size = d->size,
                                            .blocks = BLOCK_COUNT(d->size), .permit = d->permit,
                                            .more = a->count + a->has_preview > 1};
            view->route.sequence = d->sequence;
            result = HARNESS_SPLIT_OK;
        }
    }
    SpinLockRelease(&shared->lock);
    if (retired)
        harness_split_notify(HARNESS_SPLIT_DB);
    return result;
}

HarnessSplitPart
harness_split_replay_block(const HarnessSplitRoute *route, unsigned block)
{
    const Attachment *a;
    const ReplayRecord *d;
    size_t offset;

    if (!channel_is_role(HARNESS_SPLIT_IO) || !route || !route->slot || route->slot > HARNESS_SPLIT_ATTACHMENTS ||
        route->generation != generation)
        return (HarnessSplitPart) {0};
    a = &shared->state.attachments[route->slot - 1];
    d = replay_borrow[route->slot - 1];
    /* No field read here is changed by DB while I/O owns the borrow. */
    if (!d || !channel_same_scope(&a->route, route) || d->sequence != route->sequence || block >= BLOCK_COUNT(d->size))
        return (HarnessSplitPart) {0};
    offset = (size_t) block * HARNESS_SPLIT_REPLAY_BLOCK;
    return (HarnessSplitPart) {shared->arena[d->blocks[block]],
                              Min(d->size - offset, HARNESS_SPLIT_REPLAY_BLOCK)};
}

void
harness_split_replay_consume(const HarnessSplitRoute *route)
{
    Attachment *a;
    bool retired = false;

    if (!channel_is_role(HARNESS_SPLIT_IO) || !route)
        return;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && (a = channel_find_attachment(route)))
    {
        ReplayRecord **borrow = &replay_borrow[route->slot - 1];
        ReplayRecord *d = *borrow;

        if (d && d->sequence == route->sequence)
        {
            if (d == &a->preview)
                drop_preview(a);
            else
            {
                Assert(a->count && d == &a->records[a->head]);
                free_replay(d);
                if (d->size > HARNESS_SPLIT_SMALL_MAX)
                    a->large = false;
                a->head = (a->head + 1) % HARNESS_SPLIT_REPLAY_RECORDS;
                --a->count;
            }
            *borrow = NULL;
            retired = true;
        }
    }
    SpinLockRelease(&shared->lock);
    if (retired)
        harness_split_notify(HARNESS_SPLIT_DB);
}

uint64_t
harness_split_replay_credit(void)
{
    uint64 credit = 0;

    if (!token)
        return 0;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live())
        credit = shared->state.replay_credit;
    SpinLockRelease(&shared->lock);
    return credit;
}

bool
harness_split_preview_claim(const HarnessSplitReplayView *view, uint64_t sent)
{
    bool claimed = false;

    if (!channel_is_role(HARNESS_SPLIT_IO) || !view || !view->route.slot || sent != view->frontier.latest)
        return false;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(&view->route, HARNESS_SPLIT_CLIENT))
    {
        Attachment *a = channel_find_attachment(&view->route);
        ReplayRecord *d = &a->preview;

        if (a->has_preview && replay_borrow[view->route.slot - 1] == d && !d->claimed &&
            d->sequence == view->route.sequence && d->permit == view->permit && d->size == view->size &&
            same_frontier(&d->frontier, &view->frontier) && preview_current(a, &view->frontier) &&
            !a->wait_blocks)
        {
            d->claimed = true;
            claimed = true;
        }
    }
    SpinLockRelease(&shared->lock);
    return claimed;
}
