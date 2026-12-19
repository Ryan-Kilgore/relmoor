#pragma once

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct HarnessBinding;
struct HarnessSplitDispatch;
struct HarnessDispatchBatch;
struct HarnessDispatchRecord;
struct HarnessBeginBuffer;

enum {
    HARNESS_TOOL_ARGUMENTS_MAX = 262144,
    HARNESS_TOOL_OUTPUT_MAX = 131072,
    HARNESS_TOOL_DETAIL_MAX = 4096,
    HARNESS_TOOL_CHUNK_LIMIT = 2048,
    HARNESS_TOOL_BATCH_MAX = 64,
    HARNESS_TOOL_OFFER_MAX = 16,
    HARNESS_TOOL_CANDIDATE_MAX = 64
};

enum HarnessToolResult {
    HARNESS_TOOL_OK,                 /* Read or newly committed observation. */
    HARNESS_TOOL_DUPLICATE,          /* Already committed identical receipt/chunks. */
    HARNESS_TOOL_DISPATCH,           /* Only the committing offer may deliver arguments. */
    HARNESS_TOOL_RECONCILE,          /* Original challenge only; never another dispatch. */
    HARNESS_TOOL_SETTLED,            /* New settlement; acknowledge completion.request_id. */
    HARNESS_TOOL_SETTLED_REPLAY,     /* Exact verified settlement retry; no writes. */
    HARNESS_TOOL_AMBIGUOUS,          /* An unsigned observation; no settlement ACK. */
    HARNESS_TOOL_AMBIGUOUS_REPLAY,   /* Exact unsigned retry; no writes or ACK. */
    HARNESS_TOOL_EMPTY,
    HARNESS_TOOL_BLOCKED,
    HARNESS_TOOL_FORBIDDEN,
    HARNESS_TOOL_STALE,
    HARNESS_TOOL_CONFLICT,
    HARNESS_TOOL_INVALID,
    HARNESS_TOOL_ABORTED,
    HARNESS_TOOL_UNUSABLE,
    HARNESS_TOOL_PRESSURE
};

struct HarnessToolPrimitive {
    char action[65];
    uint32_t version;
};

struct HarnessToolRef {
    uint8_t session[16], nonce[16];
    uint64_t execution, operation, attempt, generation;
};

struct HarnessToolCandidate {
    struct HarnessToolRef ref;         /* operation == 0 before the first grant. */
    struct HarnessToolPrimitive primitive;
    int32_t epoch, ordinal;
    bool cancel_requested;
};

struct HarnessToolGrant {
    struct HarnessToolRef ref;
    struct HarnessToolPrimitive primitive;
    uint8_t owner[16], workspace[16], binding_id[16], runner_id[16], observer_id[16];
    uint64_t binding_version, runner_incarnation, observer_key_version;
    uint8_t arguments_sha256[32], snapshot_sha256[32];
    bool has_snapshot, cancel_requested;
    size_t arguments_size;
    uint8_t arguments[HARNESS_TOOL_ARGUMENTS_MAX];
};

/* Borrowed by the DB actor until the containing final transaction returns.
 * The staged record and permit cannot be published until commit succeeds. */
struct HarnessFinalOffer {
    const struct HarnessBinding *binding;
    const struct HarnessToolPrimitive *primitives;
    size_t primitive_count;
    struct HarnessToolGrant *grant;
    struct HarnessSplitDispatch *permit;
    struct HarnessDispatchRecord *record;
    struct HarnessFinalOffer *next;
    bool attempted, issued;
};

struct HarnessToolChunk {
    uint32_t sequence, channel;
    const uint8_t *data;
    size_t size;
};

struct HarnessToolCompletion {
    uint8_t request_id[16];
    uint8_t chunk_sha256[32], signature[64];
    uint32_t outcome, final_sequence, signal;
    int32_t exit_code;
    bool has_exit_code, has_signal, truncated, signed_proof; /* Digest and signature both present. */
    const char *detail;
    size_t detail_size;
};

bool harness_tool_verify(const struct HarnessBinding *, const struct HarnessToolRef *,
    const struct HarnessToolPrimitive *, const uint8_t (*)[32], const uint8_t (*)[32],
    const struct HarnessToolCompletion *);

/* Caller is the leased DB worker. Calls own their C transaction and never return
 * PostgreSQL storage. Binding must carry the actual negotiated RUNNER role;
 * primitives is the negotiated Hello intersection, needed for fresh dispatch
 * only. Use bounded keyset pages and reset after_execution after a sweep.
 * Reserve transport capacity before calling offer. There is no reoffer after
 * an unknown delivery outcome: retry an offered candidate as reconcile only.
 * Read grant/candidates only when the corresponding success result is returned.
 * A chunk batch is an all-or-none consecutive batch (exact retry prefix allowed). */
enum HarnessToolResult harness_tool_candidates(const struct HarnessBinding *,
    const struct HarnessToolPrimitive *, size_t primitive_count, uint64_t after_execution, uint32_t after_ordinal,
    struct HarnessToolCandidate *, size_t capacity, size_t *count);
enum HarnessToolResult harness_tool_offer_batch(const struct HarnessBinding *,
    const struct HarnessToolPrimitive *, size_t primitive_count,
    const struct HarnessToolCandidate *, struct HarnessToolGrant *grants,
    struct HarnessSplitDispatch *permits, size_t capacity, struct HarnessDispatchBatch *, struct HarnessDispatchRecord *, size_t *count);
/* The codec catches C++ exceptions before returning to the owning C transaction. */
int harness_tool_stage(struct HarnessDispatchBatch *, struct HarnessDispatchRecord *, const struct HarnessToolGrant *);
void harness_tool_stage_headers(const struct HarnessDispatchRecord *, const struct HarnessToolGrant *, const struct HarnessSplitDispatch *);
enum HarnessToolResult harness_tool_reconcile(const struct HarnessBinding *,
    const struct HarnessToolRef *, struct HarnessToolGrant *);
enum HarnessToolResult harness_tool_ingest(const struct HarnessBinding *,
    const struct HarnessToolRef *, bool receipt,
    const struct HarnessToolChunk *chunks, size_t chunk_count,
    const struct HarnessToolCompletion *completion, struct HarnessBeginBuffer *begin);

#ifdef __cplusplus
}
#endif
