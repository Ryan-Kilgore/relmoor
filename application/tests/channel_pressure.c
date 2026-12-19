/* The packaged server's dispatch consumer and producer-local staging operation, interposed only
 * inside the disposable pressure fixture. A marker file controls consumption. */
/* Actor mailbox layout (headers are private native ABI, no BE32 frame length):
 * command: Job, opcode, request ID[16], selected ControlRequest child;
 * runner:  Job, 1 (receipt) | 2, BE32 sequence, channel, bytes |
 *          3, ToolCompletion child;
 * grant:   Job, HarnessSplitDispatch, ToolDispatch child;
 * replay:  DurableEvent child; preview: form, BE16 call/action lengths,
 *          call ID, action, raw UTF-8 (execution and epoch in the frontier).
 * Completion cuts interpose after decoding, not by guessing a protobuf tag. */
#define _GNU_SOURCE
#include "pg/channel.h"
#include "pg/session.h"
#include "pg/tool.h"
#include "pg/worker.h"
#include <dlfcn.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

extern void proc_exit(int code) __attribute__((noreturn));

static void *original(const char *name)
{
    void *symbol = dlsym(RTLD_NEXT, name);
    if (!symbol) abort();
    return symbol;
}

static void mark(const char *path)
{
    int fd = open(path, O_WRONLY | O_CREAT | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd >= 0) close(fd);
}


static bool runner_fence_path(char path[4096], const char *marker)
{
    const char *directory = getenv("HARNESS_TEST_RUNNER_FENCE");
    if (!directory) return false;
    if (snprintf(path, 4096, "%s/%s", directory, marker) >= 4096) abort();
    return true;
}

int harness_split_send(enum HarnessSplitLane lane, const HarnessSplitRoute *route,
                       const HarnessSplitPart *parts, unsigned count, bool priority)
{
    static __typeof__(&harness_split_send) send;
    if (!send) send = original("harness_split_send");
    int status = send(lane, route, parts, count, priority);
    char path[4096];
    /* The terminal runner shape is Job, one-byte subtype, encoded completion.
     * Ordinary commands have a 17-byte opcode/request-ID prefix. */
    if (lane == HARNESS_SPLIT_INGRESS && status == HARNESS_SPLIT_OK && count == 3 &&
        parts[1].size == 1 && *(const unsigned char *)parts[1].data == 3 &&
        runner_fence_path(path, "hold") && !access(path, F_OK)) {
        runner_fence_path(path, "queued");
        mark(path);
    }
    return status;
}
/* The observer arms the flush hold between Open and Prompt, with walwriter
 * stopped and the independent summary publisher fenced. */
static uint64_t lane_lsn[HARNESS_SPLIT_LANES];
static uint64_t replay_lsn[HARNESS_SPLIT_ATTACHMENTS];

static uint64_t primary_flush(void)
{
    static __typeof__(&harness_pg_primary_flush_lsn) flush;
    if (!flush) flush = original("harness_pg_primary_flush_lsn");
    return flush();
}

static bool observe_lsn(const char *kind, uint64_t lsn)
{
    const char *directory = getenv("HARNESS_TEST_FLUSH_CUT");
    if (!directory || lsn <= primary_flush()) return false;
    char path[4096];
    if (snprintf(path, sizeof(path), "%s/%s", directory, kind) >= sizeof(path)) abort();
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
    if (fd < 0) return false;
    if (dprintf(fd, "%" PRIx64 "\n", lsn) < 0 || close(fd)) abort();
    return true;
}

/* These older cuts model loss after a durable commit, before the actor
 * publishes the result. In split mode SQL commit can precede that boundary. */
static void flush_committed_cut(void)
{
    __typeof__(&harness_pg_take_flush_lsn) take = original("harness_pg_take_flush_lsn");
    __typeof__(&harness_pg_flush_lsn) flush = original("harness_pg_flush_lsn");
    uint64_t target = take();
    if (!target || !flush(target) || primary_flush() < target) abort();
}

bool harness_pg_flush_lsn(uint64_t lsn)
{
    static __typeof__(&harness_pg_flush_lsn) flush;
    if (!flush) flush = original("harness_pg_flush_lsn");
    const char *directory = getenv("HARNESS_TEST_FLUSH_CUT");
    if (directory) {
        char hold[4096];
        if (snprintf(hold, sizeof(hold), "%s/hold", directory) >= sizeof(hold)) abort();
        if (!access(hold, F_OK) && observe_lsn("batch", lsn))
            while (!access(hold, F_OK)) usleep(1000);
    }
    return flush(lsn);
}

int harness_split_replay_peek(const HarnessSplitRoute *route, HarnessSplitReplayView *view)
{
    static __typeof__(&harness_split_replay_peek) peek;
    if (!peek) peek = original("harness_split_replay_peek");
    int status = peek(route, view);
    if (getenv("HARNESS_TEST_FLUSH_CUT") && status == HARNESS_SPLIT_OK) {
        replay_lsn[route->slot - 1] = view->commit_lsn;
        observe_lsn("replay", view->commit_lsn);
    }
    return status;
}

void harness_split_replay_consume(const HarnessSplitRoute *route)
{
    static __typeof__(&harness_split_replay_consume) consume;
    if (!consume) consume = original("harness_split_replay_consume");
    if (getenv("HARNESS_TEST_FLUSH_CUT") && replay_lsn[route->slot - 1] > primary_flush()) {
        observe_lsn("premature", replay_lsn[route->slot - 1]);
        abort();
    }
    consume(route);
}

int harness_split_result_send(const HarnessSplitRoute *route, HarnessSplitPart output,
                              HarnessSplitPart display, HarnessSplitPart metadata)
{
    static __typeof__(&harness_split_result_send) send;
    if (!send) send = original("harness_split_result_send");
    const char *loss = getenv("HARNESS_TEST_LOSE_UNCOMMITTED_RESULT");
    if (!loss) loss = getenv("HARNESS_TEST_LOSE_COMMITTED_RESULT");
    if (loss && !access(loss, F_OK)) {
        /* Backpressure the origin only during the crash cut so the real
         * forwarded mailbox, not the preferred local path, is exercised. */
        int worker = harness_split_select_worker(0);
        if (worker < 0 || harness_split_select_worker(worker) < 0) abort();
        if (worker == 0) return HARNESS_SPLIT_WAIT;
    }
    return send(route, output, display, metadata);
}

int harness_split_peek(enum HarnessSplitLane lane, HarnessSplitView *view)
{
    static __typeof__(&harness_split_peek) peek;
    if (!peek) peek = original("harness_split_peek");
    char path[4096];
    if (lane == HARNESS_SPLIT_INGRESS && runner_fence_path(path, "hold") && !access(path, F_OK))
        return HARNESS_SPLIT_WAIT;
    const char *hold = getenv("HARNESS_TEST_HOLD_DISPATCH");
    if (lane == HARNESS_SPLIT_DISPATCH && hold && !access(hold, F_OK))
        return HARNESS_SPLIT_WAIT;
    const char *control = getenv("HARNESS_TEST_HOLD_CONTROL");
    if (lane == HARNESS_SPLIT_CONTROL && control && !access(control, F_OK))
        return HARNESS_SPLIT_WAIT;
    int status = peek(lane, view);
    if (getenv("HARNESS_TEST_FLUSH_CUT") && status == HARNESS_SPLIT_OK &&
        (lane == HARNESS_SPLIT_START || lane == HARNESS_SPLIT_CONTROL)) {
        lane_lsn[lane] = view->commit_lsn;
        if (lane == HARNESS_SPLIT_START) observe_lsn("start", view->commit_lsn);
        /* Either lane can be peeked first. Do not require a second reactor wake. */
        if (lane_lsn[HARNESS_SPLIT_START] && lane_lsn[HARNESS_SPLIT_CONTROL] >= lane_lsn[HARNESS_SPLIT_START])
            observe_lsn("control", lane_lsn[HARNESS_SPLIT_CONTROL]);
    }
    const char *loss = getenv("HARNESS_TEST_LOSE_UNCOMMITTED_RESULT");
    if (lane == HARNESS_SPLIT_RESULT && status == HARNESS_SPLIT_OK && view->mailbox &&
        loss && unlink(loss) == 0)
        proc_exit(1);
    return status;
}

void harness_split_consume(enum HarnessSplitLane lane)
{
    __typeof__(&harness_split_consume) consume = original("harness_split_consume");
    const char *loss = getenv("HARNESS_TEST_LOSE_COMMITTED_RESULT");
    if (lane == HARNESS_SPLIT_RESULT && loss && unlink(loss) == 0) {
        flush_committed_cut();
        proc_exit(1);
    }
    if (getenv("HARNESS_TEST_FLUSH_CUT") && lane_lsn[lane] > primary_flush()) {
        observe_lsn("premature", lane_lsn[lane]);
        abort();
    }
    consume(lane);
}

bool harness_split_dispatch_stage(HarnessDispatchBatch *batch, size_t bytes, HarnessDispatchRecord *record)
{
    static __typeof__(&harness_split_dispatch_stage) charge;
    if (!charge) charge = original("harness_split_dispatch_stage");
    if (charge(batch, bytes, record)) return true;
    const char *path = getenv("HARNESS_TEST_FULL_DISPATCH");
    if (path) mark(path);
    return false;
}

static bool fail_restore, failed_selection;

bool harness_split_room(enum HarnessSplitLane lane, size_t bytes, bool priority)
{
    static __typeof__(&harness_split_room) room;
    if (!room) room = original("harness_split_room");
    const char *fail = getenv("HARNESS_TEST_FAIL_ENDPOINT");
    if (lane == HARNESS_SPLIT_INGRESS && !priority && fail && unlink(fail) == 0)
        fail_restore = true; /* Inside the noexcept I/O admission callback. */
    return room(lane, bytes, priority);
}

int harness_split_select_worker(int worker)
{
    static __typeof__(&harness_split_select_worker) select_worker;
    if (!select_worker) select_worker = original("harness_split_select_worker");
    if (fail_restore) {
        fail_restore = false;
        failed_selection = true;
        return -1;
    }
    return select_worker(worker);
}

int harness_split_replay_send(const HarnessSplitRoute *route, const HarnessSplitPart *parts, unsigned count)
{
    static __typeof__(&harness_split_replay_send) send;
    if (!send) send = original("harness_split_replay_send");
    const char *blocked = getenv("HARNESS_TEST_BUFFERED_ROW");
    if (route->slot == 2 && blocked) {
        int fd = open(blocked, O_WRONLY | O_CREAT | O_CLOEXEC | O_NOFOLLOW, 0600);
        if (fd >= 0) close(fd);
        return HARNESS_SPLIT_WAIT;
    }
    return send(route, parts, count);
}

bool harness_split_dispatch_publish(const HarnessSplitDispatch *permit)
{
    static __typeof__(&harness_split_dispatch_publish) publish;
    if (!publish) publish = original("harness_split_dispatch_publish");
    const char *loss = getenv("HARNESS_TEST_LOSE_COMMITTED_OFFER");
    if (loss && unlink(loss) == 0) {
        flush_committed_cut();
        abort(); /* Crash after durable commit and before permit publication. */
    }
    return publish(permit);
}

void harness_worker_destroy(struct HarnessRuntime *runtime, char *error, size_t size)
{
    __typeof__(&harness_worker_destroy) destroy = original("harness_worker_destroy");
    destroy(runtime, error, size);
    const char *recreated = getenv("HARNESS_TEST_RECREATED");
    if (failed_selection && recreated && size && !error[0]) {
        __typeof__(&harness_worker_create) create = original("harness_worker_create");
        __typeof__(&harness_worker_step) step = original("harness_worker_step");
        struct HarnessWorkerOptions idle = {0};
        bool listening;
        long wait;
        runtime = create(&idle, error, size);
        if (runtime) {
            bool clean = !error[0] && step(runtime, &listening, &wait, error, size) == 0;
            destroy(runtime, error, size);
            if (clean && !error[0]) mark(recreated);
        }
    }
}

int harness_recover_inference(int worker, uint64_t generation)
{
    __typeof__(&harness_recover_inference) recover = original("harness_recover_inference");
    int result = recover(worker, generation);
    const char *hold = getenv("HARNESS_TEST_HOLD_RECOVERY");
    if (worker && hold && !access(hold, F_OK)) {
        mark(getenv("HARNESS_TEST_RECOVERING"));
        while (!access(hold, F_OK)) usleep(1000);
    }
    return result;
}

enum HarnessToolResult harness_tool_ingest(const struct HarnessBinding *binding, const struct HarnessToolRef *ref,
    bool receipt, const struct HarnessToolChunk *chunks, size_t count,
    const struct HarnessToolCompletion *completion, struct HarnessBeginBuffer *begin)
{
    __typeof__(&harness_tool_ingest) ingest = original("harness_tool_ingest");
    enum HarnessToolResult result = ingest(binding, ref, receipt, chunks, count, completion, begin);
    const char *cut = getenv("HARNESS_TEST_REPLAY_COMPLETION");
    if (completion && result == HARNESS_TOOL_SETTLED && cut && unlink(cut) == 0) {
        /* The same authenticated bytes now encounter an already committed settlement. */
        result = ingest(binding, ref, receipt, chunks, count, completion, NULL);
        if (result == HARNESS_TOOL_SETTLED_REPLAY) mark(getenv("HARNESS_TEST_REPLAYED"));
    }
    return result;
}
