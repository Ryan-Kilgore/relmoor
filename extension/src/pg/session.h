#pragma once

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct HarnessBinding;
struct HarnessBeginBuffer;

enum {
    HARNESS_SESSION_ID_BYTES = 16,
    HARNESS_SESSION_HASH_BYTES = 32,
    HARNESS_MODEL_BYTES = 128,
    HARNESS_PROMPT_BYTES = 32768,
    HARNESS_LABEL_JSON_BYTES = 32768,
    HARNESS_SUMMARY_ROWS = 32,
    HARNESS_REPLAY_ROWS = 32,
    HARNESS_DISPLAY_BYTES = 1047552,
    HARNESS_OUTPUT_BYTES = 8 * 1024 * 1024,
    HARNESS_CONTEXT_BYTES = 9 * 1024 * 1024,
    HARNESS_MEMORY_BYTES = 192 * 1024,
    HARNESS_BEGIN_METADATA_BYTES = 128 * 1024,
    HARNESS_EVENT_DETAIL_BYTES = 4096,
    HARNESS_EVENT_ARGUMENT_BYTES = 262144,
};

/* Functions return HarnessPgResult. These are committed application outcomes;
 * wire failure values match proto/harness.proto (BUFFER and STALE are internal). */
enum HarnessSessionOutcome {
    HARNESS_SESSION_OK = 0,
    HARNESS_SESSION_INVALID = 1,
    HARNESS_SESSION_UNAUTHENTICATED = 2,
    HARNESS_SESSION_FORBIDDEN = 3,
    HARNESS_SESSION_CONFLICT = 4,
    HARNESS_SESSION_UNAVAILABLE = 5,
    HARNESS_SESSION_CURSOR_EXPIRED = 9,
    HARNESS_SESSION_BUFFER = 12,
    HARNESS_SESSION_STALE = 13,
};

enum HarnessSessionCommandKind {
    HARNESS_SESSION_OPEN = 1, HARNESS_SESSION_ATTACH = 2,
    HARNESS_SESSION_PROMPT = 3, HARNESS_SESSION_INTERRUPT = 4,
};

struct HarnessSessionBytes { const char *data; size_t size; };
struct HarnessSessionSlice { uint32_t offset, size; };

struct HarnessSessionCommand {
    enum HarnessSessionCommandKind kind;
    uint8_t request_id[16], semantic_sha256[32]; /* Mandatory except Attach. */
    uint8_t session[16], credential_id[16], trace_id[16];
    bool has_trace_id; /* An all-zero trace ID is distinct from absence. */
    bool attach; /* Open semantic parameter; attachment escrow belongs to I/O. */
    uint64_t execution, after_sequence;
    struct HarnessSessionBytes model, prompt, labels_json; /* Optional JSON object, not NUL-terminated. */
};

struct HarnessSessionReply {
    enum HarnessSessionOutcome outcome;
    uint8_t session[16], workspace[16], parent_session[16];
    uint64_t execution, after_sequence, latest_sequence, min_retained_sequence;
    bool replayed, archived, event_appended, cancel_provider, cancel_runner;
    char model[HARNESS_MODEL_BYTES + 1];
};

/* Pass the full authenticated verifier row, not the Welcome intersection.
 * Binding authorization is rechecked before any durable row lock; no PG object
 * survives these calls. Exact Open retries have replayed=true; I/O owns same-
 * association tombstones and must not attach a recovered Open on a new peer. */
int harness_session_command(const struct HarnessBinding *, const struct HarnessSessionCommand *,
                            struct HarnessSessionReply *, struct HarnessBeginBuffer *);

/* I/O first validates attachment generation, active state, monotonicity and
 * contiguous sent frontier. The leased DB worker passes the coalesced maximum
 * only while that attachment is still current. The SQL update is async. */
int harness_session_ack(const struct HarnessBinding *, const uint8_t session[16],
                        uint64_t sequence, uint64_t sent, enum HarnessSessionOutcome *);

struct HarnessSessionFilter {
    uint8_t workspace[16], after_session[16]; /* Zero = no filter/keyset. */
    uint32_t phase_mask; /* Zero = all; bit N selects ExecutionStatus.Phase N. */
    struct HarnessSessionBytes labels_json;
    uint64_t after_revision; /* Watch only: exclusive committed scan position. */
};

struct HarnessSessionSummary {
    uint8_t session[16], workspace[16], parent_session[16];
    uint64_t revision, latest_sequence, min_retained_sequence;
    uint64_t created_at_unix_ns, updated_at_unix_ns;
    uint64_t total_input_tokens, total_output_tokens, total_tool_calls;
    uint32_t phase;
    bool needs_input, matches; /* Watch: false is a removal iff previously visible. */
    struct HarnessSessionSlice model, labels_json, first_prompt_summary;
};

struct HarnessSessionPage {
    enum HarnessSessionOutcome outcome;
    size_t count, used, required; /* required: payload bytes needed for first withheld row. */
    bool more;
    uint64_t next_revision; /* Watch only; no value is exposed on wire. */
};

/* List uses the last returned session UUID as the next exclusive keyset.
 * Watch starts at revision zero; after emission use next_revision, preserving
 * membership to emit removals and coalescing repeated snapshots per session.
 * Wake on committed `harness_app_v2_sessions` NOTIFY; catch up by revision.
 * Use limit headers and one caller-owned slab. Output headers/slab are scratch
 * until committed; page metadata is authoritative only on commit. */
int harness_session_publish_summaries(int *consumed);
int harness_session_summaries(const struct HarnessBinding *, const struct HarnessSessionFilter *,
                              bool watch, size_t limit, struct HarnessSessionSummary *,
                              char *payload, size_t capacity, struct HarnessSessionPage *);

enum HarnessExecutionPhase {
    HARNESS_PHASE_UNSPECIFIED = 0,
    HARNESS_PHASE_ACCEPTED = 1,
    HARNESS_PHASE_INFERENCING = 2,
    HARNESS_PHASE_AWAITING_RUNNER = 3,
    HARNESS_PHASE_DISPATCHED = 4,
    HARNESS_PHASE_RECONCILING = 5,
    HARNESS_PHASE_COMPLETED = 6,
    HARNESS_PHASE_FAILED = 7,
    HARNESS_PHASE_CANCELED = 8,
    HARNESS_PHASE_CANCEL_REQUESTED = 9,
    HARNESS_PHASE_AMBIGUOUS = 10,
};

enum HarnessEventKind {
    HARNESS_EVENT_USER = 1, HARNESS_EVENT_ASSISTANT, HARNESS_EVENT_STATUS,
    HARNESS_EVENT_USAGE, HARNESS_EVENT_TOOL_OFFERED, HARNESS_EVENT_TOOL_OUTPUT,
    HARNESS_EVENT_TOOL_OBSERVATION, HARNESS_EVENT_LEGACY_MODEL,
    HARNESS_EVENT_LEGACY_TOOL, HARNESS_EVENT_LEGACY_OUTPUT,
    HARNESS_EVENT_LEGACY_OBSERVATION,
};

struct HarnessUsage {
    uint64_t input_tokens, output_tokens, cached_input_tokens, reasoning_tokens, duration_ms;
};

struct HarnessEventRow {
    enum HarnessEventKind kind;
    uint64_t sequence, execution, created_at_unix_ns;
    uint64_t operation, attempt, generation;
    uint32_t epoch, phase, primitive_version, chunk_sequence, channel, outcome, signal;
    int32_t exit_code;
    bool has_signal, has_exit_code, truncated;
    struct HarnessUsage usage;
    /* text: user/display/model delta, status, target or disposition detail.
     * action: primitive name; data: exact arguments or tool output.
     * For legacy tools only: text=path or command; extra1=needle/content/old
     * content, extra2=new content; arg1/arg2=read offset/limit or arg1=timeout.
     * Legacy owner/workspace are original text, only for public v1 projection.
     * Legacy tool types must be encoded as observation-only unframed v1 Event;
     * no nonce, evidence or application JSON body crosses this API. */
    uint32_t arg1, arg2;
    struct HarnessSessionSlice text, action, data, usage_model, extra1, extra2, legacy_owner, legacy_workspace;
};

struct HarnessReplayPage {
    struct HarnessSessionPage page;
    uint64_t latest_sequence, min_retained_sequence;
    uint64_t execution; /* Active v2 inferring execution in this snapshot, or 0. */
    uint32_t epoch;
    bool archived;
};

int harness_session_replay(const struct HarnessBinding *, const uint8_t session[16], uint64_t after_sequence,
                           size_t limit, struct HarnessEventRow *, char *payload, size_t capacity,
                           struct HarnessReplayPage *);

enum HarnessBeginDisposition {
    HARNESS_BEGIN_EMPTY = 0, HARNESS_BEGIN_BLOCKED, HARNESS_BEGIN_PROGRESS, HARNESS_BEGIN_INTENT,
};

struct HarnessBeginIntent {
    enum HarnessBeginDisposition disposition;
    uint64_t execution;
    uint32_t epoch;
    uint8_t session[16], owner[16], workspace[16], credential_id[16], trace_id[16];
    bool has_trace_id;
    struct HarnessSessionSlice model, instructions, tools;
    size_t input_size; /* Normalized ordered JSON array; no NUL terminator. */
};

struct HarnessBeginBuffer {
    struct HarnessBeginIntent intent;
    char *metadata;
    char *input;
};

#ifndef __cplusplus
/* The caller owns a live SPI transaction and both minimum-sized buffers. */
#endif

/* Reserve both buffers before calling. No intent starts without enough space
 * for its context and pinned metadata; empty/blocked never starts an epoch. */
int harness_session_begin(struct HarnessBeginIntent *, char *metadata, size_t metadata_capacity,
                          char *input, size_t input_capacity);
int harness_fail_inference(uint64_t execution, uint32_t epoch, struct HarnessSessionBytes detail,
                          enum HarnessSessionOutcome *);
/* Startup only, under the leased worker's recovery barrier. */
struct HarnessCancelCheck {
    uint64_t execution;
    uint32_t epoch;
    bool canceled;
};
int harness_session_cancellations(struct HarnessCancelCheck *, size_t count);
int harness_recover_inference(int worker, uint64_t generation);
/* Admission barrier for the exact generated package layout. Recheck after
 * acquiring the operator's session-level lease; retain it until process exit. */
int harness_session_lease(bool *acquired);
int harness_session_verify_worker(bool *ready);

/* Register the shared-memory invalidator through preload in split mode.
 * Publishers call it synchronously before any durable frontier change. */
void harness_session_set_invalidator(void (*invalidate)(const uint8_t session[16]));

struct HarnessFinalResult {
    uint64_t execution;
    uint32_t epoch;
    struct HarnessSessionBytes output_json, display, model;
    struct HarnessUsage usage;
    bool openai_compatible;
    bool has_calls; /* Parsed canonical output contains serial tool candidates. */
};


/* Success with optional serial tool admission (or explicit failure for invalid
 * output), substrate transition and replay in one synchronous transaction. */
struct HarnessFinalOffer;
int harness_commit_final(const struct HarnessFinalResult *, enum HarnessSessionOutcome *, struct HarnessFinalOffer *);


#ifdef __cplusplus
}
#endif
