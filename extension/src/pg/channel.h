#pragma once

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    HARNESS_SPLIT_ASSOCIATIONS = 64,
    HARNESS_SPLIT_ATTACHMENTS = 64,
    HARNESS_SPLIT_DISPATCHES = 32,
    HARNESS_SPLIT_CREDENTIALS = 8,
    HARNESS_SPLIT_CREDENTIAL_MAX = 256 * 1024,
    HARNESS_SPLIT_START_MAX = 18 * 1024 * 1024,
    HARNESS_SPLIT_OUTPUT_MAX = 8 * 1024 * 1024,
    HARNESS_SPLIT_DISPLAY_MAX = 1047552,
    HARNESS_SPLIT_RESULT_META_MAX = 16 * 1024,
    HARNESS_SPLIT_REPLAY_BYTES = 8 * 1024 * 1024,
    HARNESS_SPLIT_REPLAY_BLOCK = 2048,
    HARNESS_SPLIT_REPLAY_RECORDS = 4,
    HARNESS_SPLIT_FRAME_MAX = 1048580,
    HARNESS_SPLIT_SMALL_MAX = 16 * 1024,
    HARNESS_SPLIT_PREVIEW_MAX = 4096,
    HARNESS_SPLIT_CLIENT = 1,
    HARNESS_SPLIT_RUNNER = 2,
    HARNESS_SPLIT_MAX_WORKERS = 8,
};

enum HarnessSplitRole { HARNESS_SPLIT_IO, HARNESS_SPLIT_DB };
enum HarnessSplitResult {
    HARNESS_SPLIT_ERROR = -1, HARNESS_SPLIT_WAIT, HARNESS_SPLIT_OK, HARNESS_SPLIT_GONE
};
enum HarnessSplitLane {
    HARNESS_SPLIT_INGRESS, HARNESS_SPLIT_CONTROL, HARNESS_SPLIT_DISPATCH,
    HARNESS_SPLIT_START, HARNESS_SPLIT_RESULT, HARNESS_SPLIT_LANES
};

typedef struct HarnessSplitRoute {
    uint64_t generation, association, binding_epoch, sequence;
    uint64_t slot_generation;
    uint32_t slot;                   /* 1-based attachment; zero means no attachment */
    unsigned char attachment[16];
} HarnessSplitRoute;
typedef struct HarnessSplitPart { const void *data; size_t size; } HarnessSplitPart;
typedef struct HarnessSplitView {
    HarnessSplitRoute route;
    uint64_t commit_lsn;
    HarnessSplitPart data, output, display; /* output/display only on a full RESULT */
    HarnessSplitPart ingress_tail;        /* Borrowed with the ingress head, scheduling hint only */
    unsigned queued;                      /* Lane depth, including this borrowed head */
    bool mailbox;                         /* START data is raw mailbox bytes if true */
} HarnessSplitView;

/* Lifecycle calls from C, no PG transaction open. DB calls ready only after
 * acquiring the lease and completing recovery/schema checks. A lost I/O
 * partner returns GONE to DB (exit/release the lease); I/O may sync to a new DB.
 * Notifications are advisory; sample db_change around WaitLatch/SPI waits. */
void harness_split_set_workers(int count);
int harness_split_worker_count(void);
void harness_split_register(void);
bool harness_split_open(enum HarnessSplitRole);
bool harness_split_open_worker(enum HarnessSplitRole, int worker);
/* A single worker runs the same two actors in sequence. Switch only between
 * turns, with no outstanding borrow that the opposite actor could consume. */
bool harness_split_open_pair(void);
void harness_split_select(enum HarnessSplitRole);
int harness_split_select_worker(int worker); /* Returns the previous index, or -1 on error. */
uint64_t harness_split_identity_gen(void);
int harness_split_sync(uint64_t *generation, bool *counterpart_attached);
bool harness_split_ready(uint64_t identity);
void harness_split_retire(void);
bool harness_split_live(void);
bool harness_split_io_live(unsigned worker, uint64_t generation);
uint64_t harness_split_db_change(void);
/* Cancel checks also cover headless sessions, independently of replay. */
uint64_t harness_split_history_change(void);
/* DB consumes coalesced notifications for its matching attachment slots.
 * Bit zero is slot one; retirement clears the bit before reuse. */
uint64_t harness_split_take_history_dirty(void);
uint64_t harness_split_tool_change(void);
uint64_t harness_split_ready_change(void);
void harness_split_summary_queued(void);
uint64_t harness_split_summary_queue_change(void);
bool harness_summary_has_publisher(void);
void harness_summary_register_publisher(void);
bool harness_summary_take_work(void);
uint64_t harness_split_summary_publication_change(void);
int harness_split_pid(enum HarnessSplitRole);
void harness_split_notify(enum HarnessSplitRole);
size_t harness_split_shmem_size(void);
uint64_t harness_pg_primary_flush_lsn(void);
bool harness_pg_flush_lsn(uint64_t lsn);
uint64_t harness_pg_take_flush_lsn(void);
bool harness_pg_wal_worker_online(void);

/* I/O publishes only after verified pairing. IDs are strictly increasing for
 * successful registrations within one DB generation. Recheck the verifier
 * snapshot after registration and at use; this routing registry isn't a
 * verifier. A revoked association stays allocated until explicitly retired. */
bool harness_split_association_add(uint64_t generation, uint64_t association,
    const unsigned char binding[16], uint64_t binding_epoch, unsigned roles);
void harness_split_association_retire(uint64_t generation, uint64_t association);
bool harness_split_route_live(const HarnessSplitRoute *, unsigned required_roles);
bool harness_split_association_matches(const HarnessSplitRoute *, const unsigned char binding[16], unsigned roles);
void harness_split_binding_invalidate(const unsigned char binding[16]);

/* Escrow an attachment after reserving native stream credit, before SQL work.
 * DB sets the session after committed Open/Attach. Either endpoint may request
 * retirement. Both stop using the slot and ack it; I/O acks only after the
 * terminal transport callback (or after returning unused native escrow). */
int harness_split_attachment_reserve(const HarnessSplitRoute *association,
    const unsigned char attachment[16], HarnessSplitRoute *out);
bool harness_split_attachment_session(const HarnessSplitRoute *, const unsigned char session[16]);
bool harness_split_attachment_get(unsigned slot, HarnessSplitRoute *, bool *retiring);
void harness_split_attachment_retire(const HarnessSplitRoute *);
void harness_split_attachment_ack(const HarnessSplitRoute *);

/* Descriptor-based pressure. Priority can use each lane's reserved capacity.
 * One borrowed head per inbound lane; consume exactly once, after retaining
 * anything needed by the caller. Peek filters stale routes (including pending
 * records after detach); consumers still recheck authority at the use boundary.
 * Retire the I/O FIFO head promptly into bounded association-local TX, or
 * retire the offending association. Leave unflushed records in SHM pending
 * primary flush. Never retain them awaiting peer credit.
 * A synchronous SPI consumer may borrow the head while it owns the descriptor. */
/* Private producer snapshot. Only this DB worker advances the dispatch tail. */
typedef struct HarnessDispatchBatch {
    uint64_t read, write;
    unsigned count;
    size_t refused;
} HarnessDispatchBatch;

typedef struct HarnessDispatchRecord {
    uint64_t position;
    char *data;
    size_t bytes;
} HarnessDispatchRecord;

bool harness_split_dispatch_begin(HarnessDispatchBatch *);
bool harness_split_dispatch_stage(HarnessDispatchBatch *, size_t bytes, HarnessDispatchRecord *);
int harness_split_dispatch_commit(const HarnessDispatchRecord *, const HarnessSplitRoute *);

bool harness_split_room(enum HarnessSplitLane, size_t, bool priority);
int harness_split_send(enum HarnessSplitLane, const HarnessSplitRoute *,
    const HarnessSplitPart *, unsigned, bool priority);
int harness_split_peek(enum HarnessSplitLane, HarnessSplitView *);
void harness_split_consume(enum HarnessSplitLane);
uint64_t harness_split_credit(enum HarnessSplitLane);
bool harness_split_start_room(void);
bool harness_split_result_room(void);
int harness_split_result_pending(uint64_t generation);
int harness_split_start_send(const HarnessSplitRoute *, const HarnessSplitPart *, unsigned);
int harness_split_result_send(const HarnessSplitRoute *, HarnessSplitPart output,
    HarnessSplitPart display, HarnessSplitPart metadata);

/* DB send is SPSC. Retry WAIT once credit changes with the same oldest
 * descriptor, or cancel the head explicitly. I/O chooses attachments fairly
 * and passes the returned view.route to block/consume. Blocks stay borrowed
 * until consume or I/O retirement ack. All input routes need a stable sequence. */
typedef struct HarnessSplitFrontier {
    uint64_t version, latest, execution;
    unsigned epoch;
} HarnessSplitFrontier;
typedef struct HarnessSplitReplayView {
    HarnessSplitRoute route;
    HarnessSplitFrontier frontier;   /* Nonzero version for a preview */
    size_t size;
    unsigned blocks;
    uint64_t commit_lsn;
    uint64_t permit;                 /* Unique candidate nonce within the generation */
    bool more;                       /* Another row was queued at peek time */
} HarnessSplitReplayView;
int harness_split_replay_send(const HarnessSplitRoute *, const HarnessSplitPart *, unsigned);
void harness_split_replay_cancel(const HarnessSplitRoute *);
int harness_split_replay_peek(const HarnessSplitRoute *, HarnessSplitReplayView *);
HarnessSplitPart harness_split_replay_block(const HarnessSplitRoute *, unsigned block);
void harness_split_replay_consume(const HarnessSplitRoute *);
uint64_t harness_split_replay_credit(void);
uint64_t harness_split_replay_work_change(void);

/* Sample before opening the committed read snapshot; publish after commit.
 * Only call the invalidator from C in an active PostgreSQL transaction,
 * before a history mutation. I/O claims AFTER its ACK/TX/flow checks and just
 * before appending offsets. On refusal or pressure, drop with replay_consume. */
uint64_t harness_split_frontier_sample(const HarnessSplitRoute *);
bool harness_split_frontier_publish(const HarnessSplitRoute *, const HarnessSplitFrontier *);
void harness_split_frontier_invalidate(const unsigned char session[16]);
/* Stage one body in the replay lane against a DB-published frontier. Only
 * the exact marker and epoch can admit it; I/O need not wait on PostgreSQL. */
int harness_split_preview_send(const HarnessSplitRoute *, const HarnessSplitFrontier *,
    const HarnessSplitPart *, unsigned);
bool harness_split_preview_claim(const HarnessSplitReplayView *, uint64_t sent);
/* Snapshot an eligible DB frontier for a provider delta already on I/O. */
bool harness_split_frontier_active(const HarnessSplitRoute *, uint64_t execution, unsigned epoch,
                                  HarnessSplitFrontier *);

/* Prepare before the row-locking SQL guard; publish only after its commit.
 * The BEFORE transition fence removes matching candidates and permits.
 * I/O claims the complete identity just before delivery. Tokens must strictly
 * increase for each permit slot within the DB generation. */
typedef struct HarnessSplitDispatch {
    HarnessSplitRoute route;
    uint64_t operation, operation_generation, token;
    unsigned slot;                   /* 0-based tool exchange permit slot, not an attachment */
} HarnessSplitDispatch;
bool harness_split_dispatch_prepare(const HarnessSplitDispatch *);
bool harness_split_dispatch_publish(const HarnessSplitDispatch *);
bool harness_split_dispatch_claim(const HarnessSplitDispatch *);
void harness_split_dispatch_withdraw(const HarnessSplitDispatch *);
void harness_split_dispatch_invalidate(uint64_t operation, uint64_t operation_generation);

/* One slot remains reserved per owner from I/O request until I/O consumes the
 * DB reply. Every handoff matches the complete original key, including its
 * requested version; a new version goes in the reply data. Do not reuse an
 * operation token within the generation. Reply buffers are caller-owned
 * (not aliases of the borrow). Cleanse all private secret copies separately.
 * I/O cancellation never erases storage currently borrowed by DB. */
typedef struct HarnessSplitCredential {
    uint64_t generation, version, token;
    unsigned char owner[16], credential[16];
} HarnessSplitCredential;
int harness_split_credential_send(const HarnessSplitCredential *, HarnessSplitPart);
int harness_split_credential_peek(HarnessSplitCredential *, HarnessSplitPart *);
int harness_split_credential_reply(const HarnessSplitCredential *, HarnessSplitPart);
void harness_split_credential_consume(const HarnessSplitCredential *);
void harness_split_credential_cancel(const HarnessSplitCredential *);

#ifdef __cplusplus
}
#endif
