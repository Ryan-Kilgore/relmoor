#pragma once

#include "postgres.h"

#include <openssl/crypto.h>

#include "access/xact.h"
#include "catalog/pg_type_d.h"
#include "utils/rel.h"
#include "commands/trigger.h"
#include "fmgr.h"
#include "miscadmin.h"
#include "port/atomics.h"
#include "storage/ipc.h"
#include "storage/latch.h"
#include "storage/pmsignal.h"
#include "storage/proc.h"
#include "storage/shmem.h"
#include "storage/spin.h"
#include "utils/errcodes.h"

#include "pg/channel.h"

#define KIB 1024
#define MIB (1024 * KIB)
#define REPLAY_BLOCKS (HARNESS_SPLIT_REPLAY_BYTES / HARNESS_SPLIT_REPLAY_BLOCK)
#define BLOCK_COUNT(n) (((n) + HARNESS_SPLIT_REPLAY_BLOCK - 1) / HARNESS_SPLIT_REPLAY_BLOCK)
#define FRAME_BLOCKS BLOCK_COUNT(HARNESS_SPLIT_FRAME_MAX)
#define RESULT_BYTES (HARNESS_SPLIT_OUTPUT_MAX + HARNESS_SPLIT_DISPLAY_MAX + HARNESS_SPLIT_RESULT_META_MAX)
#define SESSION_WRITERS 128
#define SESSION_WRITER_SHARDS 16
#define DB_ACK 1u
#define IO_ACK 2u

/* The last two lanes carry small inline records or one descriptor for the
 * direction's dedicated mailbox. Priority capacity is not usable by a full
 * mailbox; cancellations can follow the mailbox descriptor in the FIFO. */
#define LANES(X) \
    X(ingress, HARNESS_SPLIT_IO, 2 * MIB, 64, 32 * KIB, 8) \
    X(control, HARNESS_SPLIT_DB, 512 * KIB, 64, 64 * KIB, 8) \
    X(dispatch, HARNESS_SPLIT_DB, 512 * KIB, 32, 16 * KIB, 2) \
    X(start, HARNESS_SPLIT_DB, 8 * KIB, 32, 2 * KIB, 16) \
    X(result, HARNESS_SPLIT_IO, 8 * KIB, 32, 2 * KIB, 16)

typedef struct LaneRecord
{
    HarnessSplitRoute route;
    uint64 end, commit_lsn;
    uint32 offset, bytes, output, display;
    bool mailbox;
} LaneRecord;

typedef struct LaneState
{
    uint64 read, write, credit;
    unsigned head, count;
    bool mailbox;
} LaneState;

typedef struct Association
{
    uint64 id, binding_epoch;
    unsigned char binding[16];
    unsigned roles;
    bool revoked;
} Association;

typedef struct ReplayRecord
{
    uint64 sequence, permit, commit_lsn;
    HarnessSplitFrontier frontier;
    uint32 size;
    uint16 blocks[FRAME_BLOCKS];
    bool claimed;
} ReplayRecord;

typedef struct Attachment
{
    HarnessSplitRoute route;
    HarnessSplitFrontier frontier;
    unsigned char session[16];
    uint64 wait_sequence, wait_order;
    unsigned wait_blocks, acks, head, tail, count;
    bool retiring, large, has_preview, preview_writing;
    ReplayRecord records[HARNESS_SPLIT_REPLAY_RECORDS];
    ReplayRecord preview;
} Attachment;

typedef struct DispatchPermit
{
    HarnessSplitDispatch key;
    uint64 last_token;
    bool published;
} DispatchPermit;

enum CredentialPhase {
    C_FREE, C_IO_WRITING, C_REQUEST, C_DB_BORROWED, C_DB_WRITING,
    C_REPLY, C_IO_BORROWED, C_CLEARING
};
typedef struct CredentialState
{
    HarnessSplitCredential key;
    uint64 order;
    size_t size;
    enum CredentialPhase phase;
    bool canceled;
} CredentialState;

typedef struct SessionWriter
{
    Oid database;
    unsigned char session[16];
    unsigned count;
} SessionWriter;

typedef struct SessionWriterShard
{
    alignas(PG_CACHE_LINE_SIZE) slock_t lock;
    unsigned used;
    SessionWriter writers[SESSION_WRITERS];
} SessionWriterShard;

typedef struct SplitHistory
{
    /* One global capacity, even if every UUID hashes to the same shard. */
    alignas(PG_CACHE_LINE_SIZE) pg_atomic_uint32 writer_keys;
    SessionWriterShard shards[SESSION_WRITER_SHARDS];
} SplitHistory;

typedef struct SplitDurability
{
    alignas(PG_CACHE_LINE_SIZE) pg_atomic_uint64 max_async_durable_lsn;
    pg_atomic_uint32 durable_commits_in_progress;
    alignas(PG_CACHE_LINE_SIZE) pg_atomic_uint64 flush_requested;
    pg_atomic_uint32 flush_worker;
} SplitDurability;

typedef struct Runtime
{
    Oid database;
    uint64 association_high, attachment_high, fair_order, credential_order, replay_credit, preview_serial;
    unsigned replay_waiters;
    bool credentials_dirty;
    Association associations[HARNESS_SPLIT_ASSOCIATIONS];
    Attachment attachments[HARNESS_SPLIT_ATTACHMENTS];
    DispatchPermit dispatches[HARNESS_SPLIT_DISPATCHES];
    CredentialState credentials[HARNESS_SPLIT_CREDENTIALS];
    LaneState lanes[HARNESS_SPLIT_LANES];
#define RECORDS(name, role, bytes, records, reserve, reserved_records) LaneRecord name##_records[records];
    LANES(RECORDS)
#undef RECORDS
    unsigned free_count;
    uint16 free_blocks[REPLAY_BLOCKS];
} Runtime;

typedef struct SplitMemory
{
    /* Ownership/handshake is atomic so before_shmem_exit never takes a lock.
     * The low 32 bits of every owner token hold ProcNumber + 1. */
    pg_atomic_uint64 endpoint[2], serial, ready, ready_for, attached, quiet_for, db_change, history_change;
    pg_atomic_uint64 tool_change, ready_change, recovered_primary, replay_work_change;
    pg_atomic_uint64 summary_queue_change, summary_publication_change, summary_publisher;
    pg_atomic_uint32 summary_pending, database;
    pg_atomic_uint64 history_dirty;
    /* One bit per attached slot. Shards are a candidate filter only;
     * the exact session is rechecked under the channel lock. */
    alignas(PG_CACHE_LINE_SIZE) pg_atomic_uint64 history_subscribers[SESSION_WRITER_SHARDS];
    alignas(PG_CACHE_LINE_SIZE) slock_t lock;
    Runtime state;
#define PAYLOAD(name, role, bytes, records, reserve, reserved_records) char name##_bytes[bytes];
    LANES(PAYLOAD)
#undef PAYLOAD
    char start_mailbox[HARNESS_SPLIT_START_MAX];
    char result_mailbox[RESULT_BYTES];
    char arena[REPLAY_BLOCKS][HARNESS_SPLIT_REPLAY_BLOCK];
    char credential_bytes[HARNESS_SPLIT_CREDENTIALS][HARNESS_SPLIT_CREDENTIAL_MAX];
} SplitMemory;

StaticAssertDecl(HARNESS_SPLIT_LANES == 5, "lane specs and ABI must match");
StaticAssertDecl(REPLAY_BLOCKS <= UINT16_MAX, "arena block index overflow");
StaticAssertDecl(HARNESS_SPLIT_ATTACHMENTS == 64, "history slot bitmap must match attachment capacity");
StaticAssertDecl((SESSION_WRITER_SHARDS & (SESSION_WRITER_SHARDS - 1)) == 0,
                 "session writer shard count must be a power of two");
StaticAssertDecl(sizeof(((SplitMemory *) 0)->arena) == HARNESS_SPLIT_REPLAY_BYTES, "arena size mismatch");
/* Start + result + replay = 36,715,520 bytes (35 MiB + 15 KiB).
 * The independent credential/control lanes and descriptor metadata are
 * separately budgeted; none multiply the large mailboxes by owner/slot. */
StaticAssertDecl(HARNESS_SPLIT_START_MAX + RESULT_BYTES + HARNESS_SPLIT_REPLAY_BYTES < 36 * MIB,
                 "split payload exceeds the v2 budget");
StaticAssertDecl(sizeof(((SplitMemory *) 0)->credential_bytes) == 2 * MIB, "credential lane budget changed");
StaticAssertDecl(sizeof(Runtime) < MIB / 2, "split descriptor metadata exceeds budget");
StaticAssertDecl(sizeof(SplitMemory) < 42 * MIB, "unexpected split metadata or lane growth");


#pragma GCC visibility push(hidden)
extern SplitMemory *channels;
extern SplitMemory *shared;
extern SplitHistory *history_writers;
extern SplitDurability *durability;
extern int db_worker_count;
extern enum HarnessSplitRole role;
extern uint64 token, generation, partner;
extern bool *lane_borrow;
extern ReplayRecord **replay_borrow;
extern bool tool_wake_pending, ready_wake_pending, summary_queue_pending, summary_publication_pending;
void channel_writer_xact(XactEvent event, void *arg);
bool channel_uuid_valid(const unsigned char id[16]);
enum HarnessSplitRole channel_other_role(void);
enum ChannelWake { WAKE_NONE = 0, WAKE_DB = 1, WAKE_IO = 2, WAKE_BOTH = WAKE_DB | WAKE_IO };
typedef unsigned (*ChannelMutation)(SplitMemory *, const void *);
void channel_visit(int first, unsigned primary_wake, ChannelMutation, const void *);
void channel_notify(SplitMemory *channel, enum HarnessSplitRole endpoint);
void channel_notify_summary_publisher(void);
uint64 channel_active_generation(SplitMemory *channel);
bool channel_same_scope(const HarnessSplitRoute *a, const HarnessSplitRoute *b);
Attachment * channel_find_attachment(const HarnessSplitRoute *route);
bool channel_route_current(const HarnessSplitRoute *route, unsigned required);
bool channel_is_role(enum HarnessSplitRole needed);
void channel_retire_attachment(SplitMemory *channel, Attachment *a);
bool channel_parts_size(const HarnessSplitPart *parts, unsigned count, size_t max, size_t *size);
void channel_scrub_credentials(void);

#pragma GCC visibility pop
