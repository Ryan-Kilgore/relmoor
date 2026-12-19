#include "pg/channel_internal.h"
#include "pg/spi.h"

typedef struct LaneSpec
{
    size_t bytes_offset, records_offset;
    unsigned bytes, records, reserve, reserved_records;
    enum HarnessSplitRole producer;
} LaneSpec;
#define SPEC(name, role, bytes, records, reserve, reserved_records) \
    {offsetof(SplitMemory, name##_bytes), offsetof(Runtime, name##_records), bytes, records, reserve, reserved_records, role},
static const LaneSpec specs[] = {LANES(SPEC)};
#undef SPEC
#undef LANES

static bool
lane_role(enum HarnessSplitLane lane, bool sending)
{
    return token && (unsigned) lane < HARNESS_SPLIT_LANES &&
        ((specs[lane].producer == role) == sending);
}

static LaneRecord *
lane_record(const LaneSpec *spec, unsigned index)
{
    return (LaneRecord *) ((char *) &shared->state + spec->records_offset) + index;
}

static unsigned
lane_roles(enum HarnessSplitLane lane)
{
    return lane == HARNESS_SPLIT_DISPATCH ? HARNESS_SPLIT_RUNNER : 0;
}

static bool
lane_route(enum HarnessSplitLane lane, const HarnessSplitRoute *route)
{
    if (!route || !route->sequence)
        return false;
    if ((lane <= HARNESS_SPLIT_DISPATCH) != (route->association != 0))
        return false;
    if (lane == HARNESS_SPLIT_DISPATCH && route->slot)
        return false;
    return channel_route_current(route, lane_roles(lane));
}

static bool
place(const LaneSpec *spec, uint64 read, uint64 write, unsigned count, size_t bytes, bool priority, uint64 *pos)
{
    unsigned capacity = spec->bytes - (priority ? 0 : spec->reserve);
    unsigned limit = spec->records - (priority ? 0 : spec->reserved_records);
    unsigned offset = write % spec->bytes;
    uint64 start = write;

    if (count >= limit || bytes > capacity)
        return false;
    if (bytes > spec->bytes - offset)
        start += spec->bytes - offset;
    if (count && start - read + bytes > capacity)
        return false;
    *pos = start;
    return true;
}

static bool
lane_room(enum HarnessSplitLane lane, size_t bytes, bool priority, bool mailbox, uint64 *pos)
{
    const LaneState *s = &shared->state.lanes[lane];
    return !(mailbox && s->mailbox) &&
        place(&specs[lane], s->read, s->write, s->count, bytes, priority, pos);
}

bool
harness_split_dispatch_begin(HarnessDispatchBatch *batch)
{
    if (!lane_role(HARNESS_SPLIT_DISPATCH, true))
        return false;
    SpinLockAcquire(&shared->lock);
    const LaneState *lane = &shared->state.lanes[HARNESS_SPLIT_DISPATCH];
    *batch = (HarnessDispatchBatch){lane->read, lane->write, lane->count, 0};
    bool live = harness_split_live();
    SpinLockRelease(&shared->lock);
    return live;
}

bool
harness_split_dispatch_stage(HarnessDispatchBatch *batch, size_t bytes, HarnessDispatchRecord *record)
{
    const LaneSpec *spec = &specs[HARNESS_SPLIT_DISPATCH];
    uint64 pos;
    if (!place(spec, batch->read, batch->write, batch->count, bytes, false, &pos)) {
        batch->refused = bytes;
        return false;
    }
    if (!batch->count)
        batch->read = pos;
    batch->write = pos + bytes;
    ++batch->count;
    *record = (HarnessDispatchRecord){pos, shared->dispatch_bytes + pos % spec->bytes, bytes};
    return true;
}

bool
harness_split_room(enum HarnessSplitLane lane, size_t bytes, bool priority)
{
    bool available;
    uint64 ignored;

    if (!lane_role(lane, true))
        return false;
    SpinLockAcquire(&shared->lock);
    available = harness_split_live() && lane_room(lane, bytes, priority, false, &ignored);
    SpinLockRelease(&shared->lock);
    return available;
}

bool
channel_parts_size(const HarnessSplitPart *parts, unsigned count, size_t max, size_t *size)
{
    size_t bytes = 0;

    if (count && !parts)
        return false;
    for (unsigned i = 0; i < count; ++i)
    {
        if (parts[i].size > max - bytes || (parts[i].size && !parts[i].data))
            return false;
        bytes += parts[i].size;
    }
    *size = bytes;
    return true;
}

static void
copy_parts(char *destination, const HarnessSplitPart *parts, unsigned count)
{
    for (unsigned i = 0; i < count; ++i)
        if (parts[i].size)
        {
            memcpy(destination, parts[i].data, parts[i].size);
            destination += parts[i].size;
        }
}

static int
publish_lane(enum HarnessSplitLane lane, const HarnessSplitRoute *route, uint64 pos, size_t bytes,
             bool mailbox, uint32 output, uint32 display)
{
    const LaneSpec *spec = &specs[lane];
    LaneState *s = &shared->state.lanes[lane];
    const uint64 commit_lsn = spec->producer == HARNESS_SPLIT_DB ? harness_pg_delivery_lsn() : 0;
    SpinLockAcquire(&shared->lock);
    if (!harness_split_live() || !lane_route(lane, route))
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_GONE;
    }
    LaneRecord *d = lane_record(spec, (s->head + s->count) % spec->records);
    *d = (LaneRecord) {.route = *route, .end = pos + (mailbox ? 0 : bytes),
                       .offset = pos % spec->bytes, .bytes = bytes, .output = output,
                       .display = display, .commit_lsn = commit_lsn, .mailbox = mailbox};
    if (!s->count)
        s->read = pos;
    s->write = d->end;
    ++s->count;
    s->mailbox |= mailbox;
    SpinLockRelease(&shared->lock);
    if (!harness_pg_defer_delivery_wake(commit_lsn))
        harness_split_notify(channel_other_role());
    return HARNESS_SPLIT_OK;
}

int
harness_split_dispatch_commit(const HarnessDispatchRecord *record, const HarnessSplitRoute *route)
{
    return publish_lane(HARNESS_SPLIT_DISPATCH, route, record->position, record->bytes, false, 0, 0);
}

static int
send_lane(enum HarnessSplitLane lane, const HarnessSplitRoute *route,
          const HarnessSplitPart *parts, unsigned count, size_t bytes, bool priority,
          bool mailbox, uint32 output, uint32 display)
{
    const LaneSpec *spec = &specs[lane];
    uint64 pos;
    char *destination;

    SpinLockAcquire(&shared->lock);
    if (!harness_split_live() || !lane_route(lane, route))
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_GONE;
    }
    if (!lane_room(lane, mailbox ? 0 : bytes, priority, mailbox, &pos))
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_WAIT;
    }
    SpinLockRelease(&shared->lock);

    /* Only this producer can use the unadvertised tail and the free mailbox.
     * The consumer can retire entries but cannot move the producer's tail. */
    destination = mailbox ? (lane == HARNESS_SPLIT_START ? shared->start_mailbox : shared->result_mailbox) :
        (char *) shared + spec->bytes_offset + pos % spec->bytes;
    copy_parts(destination, parts, count);

    return publish_lane(lane, route, pos, bytes, mailbox, output, display);
}

int
harness_split_send(enum HarnessSplitLane lane, const HarnessSplitRoute *route,
                    const HarnessSplitPart *parts, unsigned count, bool priority)
{
    size_t bytes, limit;

    if (!lane_role(lane, true))
        return HARNESS_SPLIT_ERROR;
    limit = specs[lane].bytes - (priority ? 0 : specs[lane].reserve);
    if (!channel_parts_size(parts, count, limit, &bytes))
        return HARNESS_SPLIT_ERROR;
    return send_lane(lane, route, parts, count, bytes, priority, false, 0, 0);
}

int
harness_split_start_send(const HarnessSplitRoute *route, const HarnessSplitPart *parts, unsigned count)
{
    size_t bytes;

    if (!channel_is_role(HARNESS_SPLIT_DB) || !channel_parts_size(parts, count, HARNESS_SPLIT_START_MAX, &bytes) || !bytes)
        return HARNESS_SPLIT_ERROR;
    return send_lane(HARNESS_SPLIT_START, route, parts, count, bytes, false, true, 0, 0);
}

int
harness_split_result_send(const HarnessSplitRoute *route, HarnessSplitPart output,
                          HarnessSplitPart display, HarnessSplitPart metadata)
{
    HarnessSplitPart parts[] = {output, display, metadata};
    size_t bytes;

    if (!channel_is_role(HARNESS_SPLIT_IO) || output.size > HARNESS_SPLIT_OUTPUT_MAX ||
        display.size > HARNESS_SPLIT_DISPLAY_MAX || metadata.size > HARNESS_SPLIT_RESULT_META_MAX ||
        !channel_parts_size(parts, lengthof(parts), RESULT_BYTES, &bytes) || !bytes)
        return HARNESS_SPLIT_ERROR;
    return send_lane(HARNESS_SPLIT_RESULT, route, parts, lengthof(parts), bytes, false, true,
                     output.size, display.size);
}

static void
consume_lane(enum HarnessSplitLane lane)
{
    const LaneSpec *spec = &specs[lane];
    LaneState *s = &shared->state.lanes[lane];
    const LaneRecord *d = lane_record(spec, s->head);

    Assert(s->count);
    if (d->mailbox)
        s->mailbox = false;
    s->head = (s->head + 1) % spec->records;
    --s->count;
    s->read = s->count ? lane_record(spec, s->head)->end -
        (lane_record(spec, s->head)->mailbox ? 0 : lane_record(spec, s->head)->bytes) : s->write;
    ++s->credit;
    lane_borrow[lane] = false;
}

int
harness_split_peek(enum HarnessSplitLane lane, HarnessSplitView *view)
{
    const LaneSpec *spec;
    const LaneState *s;
    bool retired = false;
    int result = HARNESS_SPLIT_WAIT;

    if (!lane_role(lane, false) || !view)
        return HARNESS_SPLIT_ERROR;
    spec = &specs[lane];
    s = &shared->state.lanes[lane];
    SpinLockAcquire(&shared->lock);
    if (!harness_split_live())
        result = HARNESS_SPLIT_GONE;
    else
        while (s->count)
        {
            const LaneRecord *d = lane_record(spec, s->head);
            const char *data;

            if (!lane_borrow[lane] && !lane_route(lane, &d->route))
            {
                consume_lane(lane);
                retired = true;
                continue;
            }
            *view = (HarnessSplitView) {.route = d->route, .commit_lsn = d->commit_lsn, .queued = s->count, .mailbox = d->mailbox};
            if (d->mailbox && lane == HARNESS_SPLIT_RESULT)
            {
                data = shared->result_mailbox;
                view->output = (HarnessSplitPart) {data, d->output};
                data += d->output;
                view->display = (HarnessSplitPart) {data, d->display};
                view->data = (HarnessSplitPart) {data + d->display, d->bytes - d->output - d->display};
            }
            else
            {
                data = d->mailbox ? shared->start_mailbox : (char *) shared + spec->bytes_offset + d->offset;
                view->data = (HarnessSplitPart) {data, d->bytes};
            }
            if (lane == HARNESS_SPLIT_INGRESS && s->count > 1)
            {
                const LaneRecord *tail = lane_record(spec, (s->head + s->count - 1) % spec->records);
                if (d->route.association == tail->route.association && d->route.generation == tail->route.generation)
                    view->ingress_tail = (HarnessSplitPart) {(char *) shared + spec->bytes_offset + tail->offset, tail->bytes};
            }
            lane_borrow[lane] = true;
            result = HARNESS_SPLIT_OK;
            break;
        }
    SpinLockRelease(&shared->lock);
    if (retired)
        harness_split_notify(channel_other_role());
    return result;
}

void
harness_split_consume(enum HarnessSplitLane lane)
{
    bool retired = false;

    if (!lane_role(lane, false) || !lane_borrow[lane])
        return;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live())
    {
        consume_lane(lane);
        retired = true;
    }
    else
        lane_borrow[lane] = false;
    SpinLockRelease(&shared->lock);
    if (retired)
        harness_split_notify(channel_other_role());
}

uint64_t
harness_split_credit(enum HarnessSplitLane lane)
{
    uint64 credit = 0;

    if (!token || (unsigned) lane >= HARNESS_SPLIT_LANES)
        return 0;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live())
        credit = shared->state.lanes[lane].credit;
    SpinLockRelease(&shared->lock);
    return credit;
}

static bool
mailbox_room(enum HarnessSplitLane lane)
{
    bool available;
    uint64 ignored;

    if (!lane_role(lane, true))
        return false;
    SpinLockAcquire(&shared->lock);
    available = harness_split_live() && lane_room(lane, 0, false, true, &ignored);
    SpinLockRelease(&shared->lock);
    return available;
}

bool
harness_split_start_room(void)
{
    return mailbox_room(HARNESS_SPLIT_START);
}

bool
harness_split_result_room(void)
{
    return mailbox_room(HARNESS_SPLIT_RESULT);
}

int
harness_split_result_pending(uint64_t expected)
{
    if (!channel_is_role(HARNESS_SPLIT_IO))
        return HARNESS_SPLIT_ERROR;
    SpinLockAcquire(&shared->lock);
    int status = HARNESS_SPLIT_GONE;
    if (generation == expected && harness_split_live())
        status = shared->state.lanes[HARNESS_SPLIT_RESULT].mailbox ? HARNESS_SPLIT_OK : HARNESS_SPLIT_WAIT;
    SpinLockRelease(&shared->lock);
    return status;
}
