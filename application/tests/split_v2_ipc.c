/* Load this module alongside harness in a disposable PG 19 cluster with
 * harness.enabled=off and at least two worker slots. Link against the built
 * harness.so and use the same server headers. Success is the server LOG
 * marker "RELMOOR split IPC discriminators passed"; any failed cut is FATAL.
 *
 * To additionally interpose the failed-recheck cut, build harness with
 * RELMOOR_PROVIDER_TEST_FIXTURE, LD_PRELOAD this module when starting PostgreSQL,
 * and set HARNESS_IPC_RECHECK=1. The first DB worker then exits after I/O
 * publishes its provisional attachment, and a real replacement starts.
 */
#include "postgres.h"

#include "access/xact.h"
#include "commands/trigger.h"
#include "storage/latch.h"
#include "fmgr.h"
#include "libpq/pqsignal.h"
#include "miscadmin.h"
#include "port/atomics.h"
#include "postmaster/bgworker.h"
#include "storage/ipc.h"
#include "storage/shmem.h"
#include "tcop/tcopprot.h"
#include "utils/timestamp.h"

#include "pg/channel.h"

PG_MODULE_MAGIC;

#define CHECK(condition) do { if (!(condition)) elog(FATAL, "RELMOOR split IPC cut failed: %s", #condition); } while (0)
#define OK(expr) CHECK((expr) == HARNESS_SPLIT_OK)
#define WAIT(expr) CHECK((expr) == HARNESS_SPLIT_WAIT)
#define GONE(expr) CHECK((expr) == HARNESS_SPLIT_GONE)
#define ATTACHMENTS 10

enum Stage
{
    COLD, RECHECK_ARMED, RECHECK_DB_RETIRED, RECHECK_QUIET, ASSOCIATIONS,
    FILLED, RETIRED, REFILLED, PREVIEW_BORROWED, WRITER_ACTIVE, WRITER_OBSERVED,
    WRITER_ABORTED, CREDENTIALS_BORROWED, CREDENTIAL_CANCELED, CREDENTIAL_REPLIES,
    ATTACHMENT_RETIRING, DB_ATTACHMENT_QUIET, CHECK_SCHEDULER, SCHEDULER_DONE,
    CHECK_HISTORY, HISTORY_FIRST_WRITER, HISTORY_OVERLAP, HISTORY_COMMITTED, HISTORY_FIRST_OBSERVED,
    HISTORY_ABORTED, HISTORY_OBSERVED, CHECK_BINDING, BINDING_DONE, IO_FINISHED, DB_FINISHED
};

typedef struct TestMemory
{
    pg_atomic_uint32 stage;
    uint64 retired;
    HarnessSplitRoute routes[ATTACHMENTS + 1];
} TestMemory;

static TestMemory *test;
static const unsigned char binding[16] = {7}, runner_binding[16] = {8};
static unsigned char data[HARNESS_SPLIT_START_MAX];
static bool test_recheck, test_routing;

extern void harness_fixture_repeat_retirement(uint64_t retired);
PGDLLEXPORT void split_v2_ipc_io_main(Datum);
PGDLLEXPORT void split_v2_ipc_db_main(Datum);
PGDLLEXPORT void harness_fixture_v2_split_attach(bool);

static void
advance(enum Stage stage)
{
    pg_atomic_write_u32(&test->stage, stage);
}

static void
wait_step(TimestampTz since)
{
    CHECK_FOR_INTERRUPTS();
    CHECK(!TimestampDifferenceExceeds(since, GetCurrentTimestamp(), 4000));
    pg_usleep(1000);
}

static void
wait_stage(enum Stage stage)
{
    TimestampTz since = GetCurrentTimestamp();

    while (pg_atomic_read_u32(&test->stage) < stage)
        wait_step(since);
}

void
harness_fixture_v2_split_attach(bool quiet)
{
    TimestampTz since;
    int pid;

    if (!test || !test_recheck)
        return;
    if (quiet)
    {
        CHECK(pg_atomic_read_u32(&test->stage) == RECHECK_DB_RETIRED);
        CHECK(!harness_split_live());
        advance(RECHECK_QUIET);
        return;
    }
    if (pg_atomic_read_u32(&test->stage) != COLD)
        return;
    pid = harness_split_pid(HARNESS_SPLIT_DB);
    CHECK(pid != 0);
    advance(RECHECK_ARMED);
    wait_stage(RECHECK_DB_RETIRED);
    since = GetCurrentTimestamp();
    while (harness_split_pid(HARNESS_SPLIT_DB) == pid)
        wait_step(since);
}

static uint64
sync_worker(enum HarnessSplitRole role, unsigned worker)
{
    TimestampTz since = GetCurrentTimestamp();
    uint64 generation;
    bool attached;

    for (;;)
    {
        int status = harness_split_sync(&generation, &attached);

        CHECK(status == HARNESS_SPLIT_WAIT || status == HARNESS_SPLIT_OK);
        if (status == HARNESS_SPLIT_OK)
            break;
        CHECK(generation == 0 && !attached);
        wait_step(since);
    }
    if (role == HARNESS_SPLIT_DB)
    {
        while (worker && !harness_split_identity_gen())
            wait_step(since);
        CHECK(harness_split_ready(worker ? harness_split_identity_gen() : generation));
    }
    else
        CHECK(attached);
    return generation;
}

/* Both associations deliberately have the same local ID. The endpoint and
 * generation must identify which pending work survives DB1's restart. */
static HarnessSplitRoute
routing_association(uint64 generation)
{
    CHECK(harness_split_association_add(generation, 1, binding, 13, HARNESS_SPLIT_CLIENT | HARNESS_SPLIT_RUNNER));
    return (HarnessSplitRoute) {.generation = generation, .association = 1, .binding_epoch = 13, .sequence = 1};
}

static void
send_byte(enum HarnessSplitLane lane, HarnessSplitRoute route, unsigned char byte)
{
    const HarnessSplitPart body = {&byte, 1};
    OK(harness_split_send(lane, &route, &body, 1, false));
}

static HarnessSplitRoute
receive_byte(enum HarnessSplitLane lane, unsigned char expected)
{
    TimestampTz since = GetCurrentTimestamp();
    HarnessSplitView view;
    int status;
    while ((status = harness_split_peek(lane, &view)) == HARNESS_SPLIT_WAIT)
        wait_step(since);
    OK(status);
    CHECK(view.data.size == 1 && *(const unsigned char *) view.data.data == expected);
    HarnessSplitRoute route = view.route;
    harness_split_consume(lane);
    return route;
}

static HarnessSplitDispatch
routing_permit(HarnessSplitRoute route, unsigned index)
{
    route.association = index + 1;
    route.sequence = 10 + index;
    return (HarnessSplitDispatch){.route = route, .operation = index + 1, .slot = index,
                                 .operation_generation = 1, .token = 9};
}

static void
routing_io(void)
{
    HarnessSplitRoute workers[2];
    TimestampTz since;
    for (unsigned i = 0; i < 2; ++i)
    {
        CHECK(harness_split_open_worker(HARNESS_SPLIT_IO, i));
        workers[i] = routing_association(sync_worker(HARNESS_SPLIT_IO, 0));
        send_byte(HARNESS_SPLIT_INGRESS, workers[i], i);
    }
    advance(FILLED);
    since = GetCurrentTimestamp();
    while (harness_split_io_live(1, workers[1].generation))
        wait_step(since);
    harness_split_select_worker(0);
    CHECK(!harness_split_io_live(1, workers[1].generation));
    CHECK(harness_split_io_live(0, workers[0].generation));
    receive_byte(HARNESS_SPLIT_CONTROL, 0);
    ++workers[0].sequence;
    send_byte(HARNESS_SPLIT_INGRESS, workers[0], 2);
    receive_byte(HARNESS_SPLIT_CONTROL, 2);

    harness_split_select_worker(1);
    uint64 next = sync_worker(HARNESS_SPLIT_IO, 0);
    CHECK(next != workers[1].generation);
    HarnessSplitRoute fresh = routing_association(next);
    const HarnessSplitPart stale = {"x", 1};
    GONE(harness_split_send(HARNESS_SPLIT_INGRESS, &workers[1], &stale, 1, false));
    send_byte(HARNESS_SPLIT_INGRESS, fresh, 3);
    receive_byte(HARNESS_SPLIT_CONTROL, 3);
    CHECK(harness_split_io_live(0, workers[0].generation));
    workers[1] = fresh;
    HarnessSplitRoute attachments[2][2];
    for (unsigned w = 0; w < 2; ++w)
    {
        harness_split_select_worker(w);
        CHECK(harness_split_association_add(workers[w].generation, 2, runner_binding, 13,
                                            HARNESS_SPLIT_CLIENT | HARNESS_SPLIT_RUNNER));
        for (unsigned i = 0; i < 2; ++i)
        {
            unsigned char id[16] = {1 + i};
            HarnessSplitDispatch permit = routing_permit(workers[w], i);
            OK(harness_split_attachment_reserve(&permit.route, id, &attachments[w][i]));
        }
        send_byte(HARNESS_SPLIT_INGRESS, workers[w], 4);
        receive_byte(HARNESS_SPLIT_CONTROL, 4);
    }
    uint64 changes[2], tools[2];
    for (unsigned w = 0; w < 2; ++w) {
        harness_split_select_worker(w);
        changes[w] = harness_split_db_change();
        tools[w] = harness_split_tool_change();
    }
    ResetLatch(MyLatch);
    advance(CHECK_SCHEDULER);
    wait_stage(SCHEDULER_DONE);
    CHECK(!MyLatch->is_set);
    for (unsigned w = 0; w < 2; ++w) {
        harness_split_select_worker(w);
        CHECK(harness_split_db_change() == changes[w] + 1);
        CHECK(harness_split_tool_change() == tools[w] + 1);
    }
    advance(CHECK_HISTORY);
    wait_stage(HISTORY_OBSERVED);
    for (unsigned w = 0; w < 2; ++w)
    {
        harness_split_select_worker(w);
        CHECK(harness_split_db_change() == changes[w] + 3);
    }
    advance(CHECK_BINDING);
    wait_stage(BINDING_DONE);
    CHECK(MyLatch->is_set);
    for (unsigned w = 0; w < 2; ++w)
    {
        harness_split_select_worker(w);
        CHECK(harness_split_db_change() == changes[w] + 4);
        for (unsigned i = 0; i < 2; ++i)
        {
            HarnessSplitRoute attachment;
            bool retiring;
            HarnessSplitDispatch permit = routing_permit(workers[w], i);
            CHECK(harness_split_route_live(&permit.route, HARNESS_SPLIT_RUNNER) == (i == 0));
            CHECK(harness_split_attachment_get(attachments[w][i].slot, &attachment, &retiring));
            CHECK(retiring == (i == 1));
            CHECK(harness_split_dispatch_claim(&permit) == (i == 0));
        }
    }
    advance(IO_FINISHED);
    elog(LOG, "RELMOOR split routing survived pending generation retirement");
    proc_exit(0);
}

static void
routing_db(unsigned worker)
{
    CHECK(harness_split_open_worker(HARNESS_SPLIT_DB, worker));
    sync_worker(HARNESS_SPLIT_DB, worker);
    TimestampTz since = GetCurrentTimestamp();
    while (!harness_split_live())
        wait_step(since);
    if (worker == 0)
    {
        HarnessSplitRoute route = receive_byte(HARNESS_SPLIT_INGRESS, 0);
        send_byte(HARNESS_SPLIT_CONTROL, route, 0);
        route = receive_byte(HARNESS_SPLIT_INGRESS, 2);
        send_byte(HARNESS_SPLIT_CONTROL, route, 2);
    }
    else if (pg_atomic_read_u32(&test->stage) < RETIRED)
    {
        HarnessSplitView pending;
        wait_stage(FILLED);
        OK(harness_split_peek(HARNESS_SPLIT_INGRESS, &pending));
        CHECK(pending.data.size == 1 && *(const unsigned char *) pending.data.data == 1);
        advance(RETIRED);
        proc_exit(1); /* Exit with the ingress record still borrowed. */
    }
    else
    {
        HarnessSplitRoute route = receive_byte(HARNESS_SPLIT_INGRESS, 3);
        send_byte(HARNESS_SPLIT_CONTROL, route, 3);
    }
    HarnessSplitRoute live = receive_byte(HARNESS_SPLIT_INGRESS, 4);
    HarnessSplitRoute target, sibling;
    const unsigned char target_session[16] = {43}, sibling_session[16] = {44};
    bool retiring;
    CHECK(harness_split_attachment_get(1, &target, &retiring) && !retiring);
    CHECK(harness_split_attachment_get(2, &sibling, &retiring) && !retiring);
    CHECK(harness_split_attachment_session(&target, target_session));
    CHECK(harness_split_attachment_session(&sibling, sibling_session));
    const uint64 target_version = harness_split_frontier_sample(&target);
    const uint64 sibling_version = harness_split_frontier_sample(&sibling);
    const uint64 history_version = harness_split_history_change();
    for (unsigned i = 0; i < 2; ++i)
    {
        HarnessSplitDispatch permit = routing_permit(live, i);
        CHECK(harness_split_dispatch_prepare(&permit) && harness_split_dispatch_publish(&permit));
    }
    send_byte(HARNESS_SPLIT_CONTROL, live, 4);
    if (worker == 0)
    {
        extern Datum harness_app_v2_wake_tool_scheduler(PG_FUNCTION_ARGS);
        TriggerData trigger = {.type = T_TriggerData};
        LOCAL_FCINFO(fcinfo, 0);
        InitFunctionCallInfoData(*fcinfo, NULL, 0, InvalidOid, (Node *) &trigger, NULL);
        wait_stage(CHECK_SCHEDULER);
        StartTransactionCommand();
        harness_app_v2_wake_tool_scheduler(fcinfo);
        CommitTransactionCommand();
        advance(SCHEDULER_DONE);
    }
    wait_stage(CHECK_HISTORY);
    if (worker == 0)
    {
        StartTransactionCommand();
        harness_split_frontier_invalidate(target_session);
        CHECK(!harness_split_take_history_dirty());
        advance(HISTORY_FIRST_WRITER);
        wait_stage(HISTORY_OVERLAP);
        CommitTransactionCommand();
        advance(HISTORY_COMMITTED);
    }
    else
    {
        wait_stage(HISTORY_FIRST_WRITER);
        StartTransactionCommand();
        harness_split_frontier_invalidate(target_session);
        advance(HISTORY_OVERLAP);
    }
    wait_stage(HISTORY_COMMITTED);
    /* Both workers attach to the changed session, yet each sibling remains
     * untouched. A broadcast would discard its retained rows on pressure. */
    CHECK(harness_split_take_history_dirty() == (UINT64CONST(1) << (target.slot - 1)));
    HarnessSplitFrontier frontier = {.version = harness_split_frontier_sample(&target), .execution = 3, .epoch = 1};
    CHECK(frontier.version != target_version);
    CHECK(harness_split_frontier_sample(&sibling) == sibling_version);
    CHECK(harness_split_history_change() == history_version + 1);
    if (worker == 0)
    {
        /* Committing one writer must not admit a preview while a second
         * transaction on the same session still holds a private mark. */
        CHECK(!harness_split_frontier_publish(&target, &frontier));
        advance(HISTORY_FIRST_OBSERVED);
    }
    else
    {
        wait_stage(HISTORY_FIRST_OBSERVED);
        AbortCurrentTransaction();
        advance(HISTORY_ABORTED);
    }
    wait_stage(HISTORY_ABORTED);
    CHECK(harness_split_take_history_dirty() == (UINT64CONST(1) << (target.slot - 1)));
    CHECK(harness_split_frontier_sample(&sibling) == sibling_version);
    const uint64 prior_frontier = frontier.version;
    frontier.version = harness_split_frontier_sample(&target);
    CHECK(frontier.version != prior_frontier && harness_split_frontier_publish(&target, &frontier));
    CHECK(harness_split_history_change() == history_version + 2);
    if (worker == 1)
        advance(HISTORY_OBSERVED);
    if (worker == 0)
    {
        wait_stage(CHECK_BINDING);
        harness_split_binding_invalidate(runner_binding);
        advance(BINDING_DONE);
    }
    wait_stage(IO_FINISHED);
    proc_exit(0);
}

static HarnessSplitRoute
route(unsigned slot, uint64 sequence)
{
    HarnessSplitRoute r = test->routes[slot];

    r.sequence = sequence;
    return r;
}

static void
send_row(unsigned slot, uint64 sequence, size_t bytes, int expected)
{
    HarnessSplitRoute r = route(slot, sequence);
    const HarnessSplitPart parts[] = {{data, 17}, {data + 17, bytes - 17}};

    CHECK(harness_split_replay_send(&r, parts, lengthof(parts)) == expected);
}

static void
read_row(unsigned slot, uint64 sequence, size_t bytes)
{
    HarnessSplitReplayView view;
    HarnessSplitPart first, last;
    HarnessSplitRoute r = route(slot, 0);

    OK(harness_split_replay_peek(&r, &view));
    CHECK(!view.frontier.version && view.route.sequence == sequence && view.size == bytes);
    first = harness_split_replay_block(&view.route, 0);
    last = harness_split_replay_block(&view.route, view.blocks - 1);
    CHECK(first.size == Min(bytes, HARNESS_SPLIT_REPLAY_BLOCK));
    CHECK(last.size == bytes - (view.blocks - 1) * HARNESS_SPLIT_REPLAY_BLOCK);
    CHECK(((const unsigned char *) first.data)[16] == 23);
    if (bytes == HARNESS_SPLIT_FRAME_MAX)
        CHECK(((const unsigned char *) last.data)[last.size - 1] == 71);
    harness_split_replay_consume(&view.route);
}

static HarnessSplitCredential
credential(uint64 generation, unsigned n)
{
    return (HarnessSplitCredential) {.generation = generation, .version = 3, .token = n,
                                    .owner = {n}, .credential = {63}};
}

void
split_v2_ipc_io_main(Datum arg)
{
    uint64 gen;
    HarnessSplitReplayView stale, current;
    HarnessSplitView view;
    HarnessSplitRoute client, runner, provider, replacement;
    HarnessSplitDispatch permit;
    HarnessSplitCredential key;
    HarnessSplitPart part;
    const HarnessSplitPart small = {"cancel", 6};
    const unsigned char replacement_id[16] = {42};

    (void) arg;
    pqsignal(SIGTERM, die);
    BackgroundWorkerUnblockSignals();
    if (test_routing)
        routing_io();
    CHECK(harness_split_open(HARNESS_SPLIT_IO));
    gen = sync_worker(HARNESS_SPLIT_IO, 0);
    CHECK(!test_recheck || pg_atomic_read_u32(&test->stage) == RECHECK_QUIET);
    client = (HarnessSplitRoute) {.generation = gen, .association = 1, .binding_epoch = 13, .sequence = 1};
    runner = (HarnessSplitRoute) {.generation = gen, .association = 2, .binding_epoch = 13, .sequence = 1};
    provider = (HarnessSplitRoute) {.generation = gen, .sequence = 1};
    CHECK(harness_split_association_add(gen, 1, binding, 13, HARNESS_SPLIT_CLIENT));
    CHECK(harness_split_association_add(gen, 2, runner_binding, 13, HARNESS_SPLIT_RUNNER));
    CHECK(!harness_split_route_live(&client, HARNESS_SPLIT_RUNNER));
    for (unsigned i = 1; i <= ATTACHMENTS; ++i)
    {
        unsigned char id[16] = {i};

        OK(harness_split_attachment_reserve(&client, id, &test->routes[i]));
    }
    test->routes[0] = runner;
    advance(ASSOCIATIONS);
    wait_stage(FILLED);

    OK(harness_split_peek(HARNESS_SPLIT_CONTROL, &view));
    CHECK(view.route.association == 2 && view.data.size == 6);
    harness_split_consume(HARNESS_SPLIT_CONTROL);
    OK(harness_split_peek(HARNESS_SPLIT_DISPATCH, &view));
    CHECK(view.route.sequence == 2 && view.data.size == 6 && !memcmp(view.data.data, "second", 6));
    harness_split_consume(HARNESS_SPLIT_DISPATCH);
    permit = (HarnessSplitDispatch) {.route = view.route, .operation = 2, .operation_generation = 2, .token = 1, .slot = 1};
    CHECK(!harness_split_dispatch_claim(&permit));
    permit.operation_generation = 1;
    CHECK(harness_split_dispatch_claim(&permit));
    CHECK(!harness_split_dispatch_claim(&permit));
    OK(harness_split_peek(HARNESS_SPLIT_START, &view));
    CHECK(view.mailbox && view.data.size == HARNESS_SPLIT_START_MAX);
    harness_split_consume(HARNESS_SPLIT_START);
    OK(harness_split_peek(HARNESS_SPLIT_START, &view));
    CHECK(!view.mailbox && view.data.size == 6);
    harness_split_consume(HARNESS_SPLIT_START);
    OK(harness_split_result_send(&provider,
        (HarnessSplitPart) {data, HARNESS_SPLIT_OUTPUT_MAX},
        (HarnessSplitPart) {data, HARNESS_SPLIT_DISPLAY_MAX},
        (HarnessSplitPart) {data, HARNESS_SPLIT_RESULT_META_MAX}));
    CHECK(!harness_split_result_room());
    for (unsigned i = 1; i <= HARNESS_SPLIT_CREDENTIALS; ++i)
    {
        key = credential(gen, i);
        OK(harness_split_credential_send(&key, small));
        WAIT(harness_split_credential_send(&key, small));
    }
    key = credential(gen, HARNESS_SPLIT_CREDENTIALS + 1);
    WAIT(harness_split_credential_send(&key, small));
    read_row(1, 1, HARNESS_SPLIT_FRAME_MAX);
    advance(RETIRED);
    wait_stage(REFILLED);
    read_row(1, 2, 32);
    read_row(1, 3, 32);
    read_row(1, 4, 32);
    read_row(8, 1, HARNESS_SPLIT_FRAME_MAX);
    OK(harness_split_replay_peek(&test->routes[9], &stale));
    advance(PREVIEW_BORROWED);
    wait_stage(WRITER_ACTIVE);
    CHECK(!harness_split_preview_claim(&stale, 7));
    harness_split_replay_consume(&stale.route);
    HarnessSplitFrontier marker;
    HarnessSplitRoute preview = route(10, 10);
    CHECK(harness_split_frontier_active(&preview, 3, 1, &marker));
    OK(harness_split_preview_send(&preview, &marker, &small, 1));
    WAIT(harness_split_preview_send(&preview, &marker, &small, 1));
    OK(harness_split_replay_peek(&test->routes[10], &current));
    CHECK(!harness_split_preview_claim(&current, 6));
    CHECK(harness_split_preview_claim(&current, 7));
    CHECK(!harness_split_preview_claim(&current, 7));
    harness_split_replay_consume(&current.route);
    advance(WRITER_OBSERVED);
    wait_stage(CREDENTIALS_BORROWED);
    key = credential(gen, 1);
    harness_split_credential_cancel(&key);
    WAIT(harness_split_credential_send(&key, small));
    advance(CREDENTIAL_CANCELED);
    wait_stage(CREDENTIAL_REPLIES);
    for (unsigned i = 2; i <= HARNESS_SPLIT_CREDENTIALS; ++i)
    {
        OK(harness_split_credential_peek(&key, &part));
        CHECK(key.owner[0] == i && part.size == 2 && memcmp(part.data, "ok", 2) == 0);
        harness_split_credential_consume(&key);
    }
    WAIT(harness_split_credential_peek(&key, &part));
    harness_split_attachment_retire(&test->routes[9]);
    advance(ATTACHMENT_RETIRING);
    wait_stage(DB_ATTACHMENT_QUIET);
    CHECK(harness_split_route_live(&client, HARNESS_SPLIT_CLIENT));
    CHECK(!harness_split_route_live(&runner, HARNESS_SPLIT_RUNNER));
    CHECK(!harness_split_route_live(&test->routes[9], HARNESS_SPLIT_CLIENT));
    /* Represent the native terminal callback, after DB has stopped. A stale
     * ack from the old slot must not act on the replacement. */
    harness_split_attachment_ack(&test->routes[9]);
    OK(harness_split_attachment_reserve(&client, replacement_id, &replacement));
    CHECK(replacement.slot == test->routes[9].slot &&
          replacement.slot_generation != test->routes[9].slot_generation);
    harness_split_attachment_ack(&test->routes[9]);
    CHECK(harness_split_route_live(&replacement, HARNESS_SPLIT_CLIENT));
    advance(IO_FINISHED);
    wait_stage(DB_FINISHED);
    harness_split_retire();
    elog(LOG, "RELMOOR split IPC discriminators passed");
    proc_exit(0);
}

void
split_v2_ipc_db_main(Datum arg)
{
    uint64 gen, version;
    HarnessSplitView view;
    HarnessSplitRoute provider, preview;
    bool retiring;
    HarnessSplitDispatch a, b;
    HarnessSplitCredential keys[HARNESS_SPLIT_CREDENTIALS];
    HarnessSplitPart part;
    const HarnessSplitPart small = {"cancel", 6};
    const HarnessSplitPart full = {data, sizeof(data)};
    unsigned char session[16] = {9};
    HarnessSplitFrontier marker = {.latest = 7, .execution = 3, .epoch = 1};

    (void) arg;
    pqsignal(SIGTERM, die);
    BackgroundWorkerUnblockSignals();
    BackgroundWorkerInitializeConnection("postgres", NULL, 0);
    if (test_routing)
        routing_db(DatumGetUInt32(arg));
    CHECK(harness_split_open(HARNESS_SPLIT_DB));
    gen = sync_worker(HARNESS_SPLIT_DB, 0);
    if (test_recheck && pg_atomic_read_u32(&test->stage) < RECHECK_DB_RETIRED)
    {
        wait_stage(RECHECK_ARMED);
        test->retired = gen;
        advance(RECHECK_DB_RETIRED);
        proc_exit(1);
    }
    wait_stage(ASSOCIATIONS);
    if (test_recheck) {
        CHECK(test->retired && test->retired != gen);
        harness_fixture_repeat_retirement(test->retired);
        CHECK(harness_split_identity_gen() == gen && harness_split_live());
    }
    for (unsigned i = 1; i <= ATTACHMENTS; ++i)
    {
        unsigned char id[16] = {i};

        CHECK(harness_split_attachment_session(&test->routes[i], id));
    }
    {
        HarnessDispatchBatch budget;
        HarnessDispatchRecord record;
        const size_t kib = 1024;
        CHECK(harness_split_dispatch_begin(&budget) && budget.count == 0);
        for (unsigned i = 0; i < 30; ++i)
            CHECK(harness_split_dispatch_stage(&budget, 64, &record));
        CHECK(!harness_split_dispatch_stage(&budget, 1, &record));
        /* A slow consumer still owns 450 KiB at the end of the arena.
         * Wrapping a 40-KiB record would also consume 12 KiB of padding. */
        budget = (HarnessDispatchBatch){.read = 50 * kib, .write = 500 * kib, .count = 3};
        CHECK(!harness_split_dispatch_stage(&budget, 40 * kib, &record));
        CHECK(harness_split_dispatch_stage(&budget, 8 * kib, &record));
        CHECK(harness_split_dispatch_stage(&budget, 34 * kib, &record));
        CHECK(!harness_split_dispatch_stage(&budget, 1, &record));
        budget = (HarnessDispatchBatch){.read = 500 * kib, .write = 500 * kib};
        CHECK(harness_split_dispatch_stage(&budget, 16 * kib, &record));
        CHECK(record.position == 512 * kib);
        CHECK(harness_split_dispatch_stage(&budget, 480 * kib, &record));
        CHECK(!harness_split_dispatch_stage(&budget, 1, &record) && budget.refused == 1);
    }
    a = (HarnessSplitDispatch) {.route = route(0, 1), .operation = 1, .operation_generation = 1, .token = 1};
    b = (HarnessSplitDispatch) {.route = route(0, 2), .operation = 2, .operation_generation = 1, .token = 1, .slot = 1};
    HarnessDispatchBatch batch;
    HarnessDispatchRecord first, sibling;
    CHECK(harness_split_dispatch_begin(&batch));
    CHECK(harness_split_dispatch_stage(&batch, 709, &first));
    CHECK(harness_split_dispatch_stage(&batch, 6, &sibling));
    memset(first.data, 0x81, first.bytes);
    memcpy(sibling.data, "second", sibling.bytes);
    CHECK(harness_split_dispatch_prepare(&a) && harness_split_dispatch_prepare(&b));
    harness_split_dispatch_invalidate(1, 1);
    CHECK(!harness_split_dispatch_publish(&a) && harness_split_dispatch_publish(&b));
    OK(harness_split_dispatch_commit(&sibling, &b.route));
    CHECK(!harness_split_dispatch_prepare(&a));
    data[16] = 23;
    data[HARNESS_SPLIT_FRAME_MAX - 1] = 71;
    for (unsigned i = 1; i <= 7; ++i)
        send_row(i, 1, HARNESS_SPLIT_FRAME_MAX, HARNESS_SPLIT_OK);
    for (unsigned i = 2; i <= 4; ++i)
        send_row(1, i, 32, HARNESS_SPLIT_OK);
    send_row(1, 5, 32, HARNESS_SPLIT_WAIT);
    send_row(8, 1, HARNESS_SPLIT_FRAME_MAX, HARNESS_SPLIT_WAIT);
    send_row(10, 1, 32, HARNESS_SPLIT_WAIT);
    provider = (HarnessSplitRoute) {.generation = gen, .sequence = 1};
    CHECK(harness_split_start_room());
    OK(harness_split_start_send(&provider, &full, 1));
    WAIT(harness_split_start_send(&provider, &full, 1));
    ++provider.sequence;
    OK(harness_split_send(HARNESS_SPLIT_START, &provider, &small, 1, true));
    OK(harness_split_send(HARNESS_SPLIT_CONTROL, &b.route, &small, 1, false));
    advance(FILLED);
    wait_stage(RETIRED);
    send_row(8, 1, HARNESS_SPLIT_FRAME_MAX, HARNESS_SPLIT_OK);
    OK(harness_split_peek(HARNESS_SPLIT_RESULT, &view));
    CHECK(view.mailbox && view.output.size == HARNESS_SPLIT_OUTPUT_MAX &&
          view.display.size == HARNESS_SPLIT_DISPLAY_MAX && view.data.size == HARNESS_SPLIT_RESULT_META_MAX);
    harness_split_consume(HARNESS_SPLIT_RESULT);
    for (unsigned i = 9; i <= 10; ++i)
    {
        preview = route(i, i);
        marker.version = harness_split_frontier_sample(&preview);
        CHECK(harness_split_frontier_publish(&preview, &marker));
        if (i == 9)
            OK(harness_split_preview_send(&preview, &marker, &small, 1));
    }
    advance(REFILLED);
    wait_stage(PREVIEW_BORROWED);
    preview = route(9, 9);
    version = harness_split_frontier_sample(&preview);
    StartTransactionCommand();
    harness_split_frontier_invalidate(session);
    marker.version = harness_split_frontier_sample(&preview);
    CHECK(marker.version != version && !harness_split_frontier_publish(&preview, &marker));
    CHECK(!harness_split_take_history_dirty());
    advance(WRITER_ACTIVE);
    wait_stage(WRITER_OBSERVED);
    AbortCurrentTransaction();
    version = marker.version;
    marker.version = harness_split_frontier_sample(&preview);
    CHECK(marker.version != version && harness_split_frontier_publish(&preview, &marker));
    CHECK(harness_split_take_history_dirty() == (UINT64CONST(1) << (preview.slot - 1)));
    advance(WRITER_ABORTED);
    for (unsigned i = 0; i < HARNESS_SPLIT_CREDENTIALS; ++i)
    {
        OK(harness_split_credential_peek(&keys[i], &part));
        CHECK(keys[i].owner[0] == i + 1 && part.size == small.size && memcmp(part.data, small.data, small.size) == 0);
    }
    advance(CREDENTIALS_BORROWED);
    wait_stage(CREDENTIAL_CANCELED);
    GONE(harness_split_credential_reply(&keys[0], small));
    {
        HarnessSplitCredential stale = keys[1];

        ++stale.version;
        GONE(harness_split_credential_reply(&stale, small));
    }
    for (unsigned i = 1; i < HARNESS_SPLIT_CREDENTIALS; ++i)
        OK(harness_split_credential_reply(&keys[i], (HarnessSplitPart) {"ok", 2}));
    advance(CREDENTIAL_REPLIES);
    wait_stage(ATTACHMENT_RETIRING);
    CHECK(harness_split_attachment_get(test->routes[9].slot, &preview, &retiring));
    CHECK(retiring && preview.slot_generation == test->routes[9].slot_generation);
    harness_split_attachment_ack(&preview);
    harness_split_binding_invalidate(runner_binding);
    advance(DB_ATTACHMENT_QUIET);
    wait_stage(IO_FINISHED);
    harness_split_retire();
    advance(DB_FINISHED);
    proc_exit(0);
}

static void
request_test_memory(void *arg)
{
    (void) arg;
    ShmemRequestStruct(.name = "RELMOOR IPC test", .size = sizeof(TestMemory), .ptr = (void **) &test);
}

static void
init_test_memory(void *arg)
{
    (void) arg;
    pg_atomic_init_u32(&test->stage, COLD);
}

void
_PG_init(void)
{
    static const ShmemCallbacks callbacks = {.request_fn = request_test_memory, .init_fn = init_test_memory};
    BackgroundWorker worker = {0};

    if (!process_shared_preload_libraries_in_progress)
        return;
    test_recheck = getenv("HARNESS_IPC_RECHECK") != NULL;
    test_routing = getenv("HARNESS_IPC_ROUTING") != NULL;
    if (test_routing)
        harness_split_set_workers(2);
    harness_split_register();
    RegisterShmemCallbacks(&callbacks);
    worker.bgw_flags = BGWORKER_SHMEM_ACCESS;
    worker.bgw_start_time = BgWorkerStart_RecoveryFinished;
    worker.bgw_restart_time = BGW_NEVER_RESTART;
    strlcpy(worker.bgw_library_name, "split_v2_ipc", sizeof(worker.bgw_library_name));
    strlcpy(worker.bgw_type, "RELMOOR IPC test", sizeof(worker.bgw_type));
    strlcpy(worker.bgw_name, "RELMOOR IPC test I/O", sizeof(worker.bgw_name));
    strlcpy(worker.bgw_function_name, "split_v2_ipc_io_main", sizeof(worker.bgw_function_name));
    RegisterBackgroundWorker(&worker);
    worker.bgw_flags |= BGWORKER_BACKEND_DATABASE_CONNECTION;
    worker.bgw_restart_time = test_recheck ? 1 : BGW_NEVER_RESTART;
    strlcpy(worker.bgw_name, "RELMOOR IPC test DB", sizeof(worker.bgw_name));
    strlcpy(worker.bgw_function_name, "split_v2_ipc_db_main", sizeof(worker.bgw_function_name));
    RegisterBackgroundWorker(&worker);
    if (test_routing)
    {
        worker.bgw_restart_time = 1;
        worker.bgw_main_arg = UInt32GetDatum(1);
        strlcpy(worker.bgw_name, "RELMOOR IPC replacement DB", sizeof(worker.bgw_name));
        RegisterBackgroundWorker(&worker);
    }
}
