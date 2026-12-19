#pragma once

#include "postgres.h"

#include "access/detoast.h"
#include "access/xact.h"
#include "catalog/pg_type_d.h"
#include "executor/spi.h"
#include "fmgr.h"
#include "mb/pg_wchar.h"
#include "utils/array.h"
#include "utils/builtins.h"
#include "utils/guc.h"
#include "utils/memutils.h"
#include "utils/resowner.h"
#include "utils/snapmgr.h"
#include "utils/uuid.h"

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
#include "access/htup_details.h"
#include "funcapi.h"
#include "miscadmin.h"
#endif

#include <openssl/evp.h>

#include "pg/principal.h"
#include "pg/identity.h"
#include "pg/session.h"
#include "pg/channel.h"
#include "pg/tool.h"
#include "pg/spi.h"

/* Positional typed values shared by all binding-scoped queries. The binding's
 * credential/visibility fields never stand in for the exact recipient tuple. */
#define RECIPIENT_TYPES UUIDOID,UUIDOID,UUIDOID,INT8OID,UUIDOID,INT8OID,UUIDOID,INT8OID
#define RECIPIENT_MATCH "(g.owner,g.workspace,g.binding_id,g.binding_version,g.runner_id," \
                        "g.runner_incarnation,g.observer_id,g.observer_key_version) = ($1,$2,$3,$4,$5,$6,$7,$8)"

struct Work {
    const struct HarnessBinding *binding;
    const struct HarnessToolPrimitive *primitives;
    size_t primitive_count;
    const struct HarnessToolCandidate *candidate;
    const struct HarnessToolRef *ref;
    const struct HarnessToolCompletion *completion;
    const struct HarnessToolChunk *chunks;
    struct HarnessToolCandidate *page;
    struct HarnessToolGrant *grant;
    struct HarnessSplitDispatch *permit;
    struct HarnessBeginBuffer *begin;
    struct HarnessDispatchBatch *batch;
    struct HarnessDispatchRecord *records;
    size_t rows, capacity, chunk_count;
    uint64_t after;
    uint32_t after_ordinal;
    bool receipt;
    bool fixture_direct;
};

struct LockedGrant {
    struct HarnessToolPrimitive primitive;
    uint8_t digest[32], snapshot[32];
    bool has_snapshot, received, settled, cancel, reconciling;
    int32_t last_chunk, output_bytes;
};

struct HarnessRenderSpan;

struct ToolReport {
    Datum completion, proof, digest, call, output[2];
    struct HarnessRenderSpan *spans;
    size_t span_count;
};

#pragma GCC visibility push(hidden)
void run_plan(SPIPlanPtr *saved, const char *sql, unsigned n, Oid *types,
              Datum *args, const char *nulls, long rows, int expected);
void select_plan(SPIPlanPtr *saved, const char *sql, unsigned n, Oid *types,
                 Datum *args, const char *nulls, long rows);
void write_one(SPIPlanPtr *saved, const char *sql, unsigned n, Oid *types,
               Datum *args, const char *nulls, int expected);
Datum field(HeapTuple row, TupleDesc desc, unsigned column);
HeapTuple one_row(void);
size_t copy_value(Datum value, void *out, size_t minimum, size_t capacity);
void read_primitive(HeapTuple row, TupleDesc desc, unsigned first, struct HarnessToolPrimitive *out);
Datum bind_uuid(pg_uuid_t *uuid, const uint8_t bytes[16]);
Datum bind_bytes(const void *bytes, size_t size);
void chunk_arrays(const struct Work *w, Datum args[2], size_t *added_bytes);
void append_tool_status(Datum session, Datum execution, enum HarnessExecutionPhase phase, Datum detail);
void recipient(const struct HarnessBinding *binding, pg_uuid_t uuid[5], Datum *args);
void copy_recipient(struct HarnessToolGrant *out, const struct HarnessBinding *binding);
void lock_workspace_domain(Datum workspace);
bool primitive_allowed(const struct HarnessToolPrimitive *primitives, size_t count,
                  const struct HarnessToolPrimitive *wanted);
enum HarnessToolResult execute_offer_batch(struct Work *);
enum HarnessToolResult finish_tool(const struct HarnessToolRef *ref, const struct LockedGrant *locked,
                                   const struct ToolReport *report, struct HarnessBeginBuffer *begin,
                                   const struct Work *fused);
#pragma GCC visibility pop
