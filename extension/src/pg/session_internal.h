#pragma once

#include "postgres.h"

#include "access/detoast.h"
#include "access/htup_details.h"
#include "access/xact.h"
#include "catalog/pg_type_d.h"
#include "executor/spi.h"
#include "executor/tuptable.h"
#include "fmgr.h"
#include "funcapi.h"
#include "mb/pg_wchar.h"
#include "nodes/miscnodes.h"
#include "utils/array.h"
#include "utils/builtins.h"
#include "utils/guc.h"
#include "utils/json.h"
#include "utils/jsonb.h"
#include "utils/memutils.h"
#include "utils/snapmgr.h"
#include "utils/resowner.h"
#include "utils/uuid.h"

#include <openssl/evp.h>

#include "pg/identity.h"
#include "pg/session.h"
#include "pg/channel.h"
#include "pg/tool.h"
#include "pg/pg.h"
#include "pg/spi.h"

#pragma GCC visibility push(hidden)
void session_invalidate(const uint8_t session[16]);
struct Row { TupleDesc desc; HeapTuple tuple; };
struct Value { Datum datum; size_t length; };
struct HarnessResumeContext { int32 count, bytes; };
void harness_managed_step(Datum, const char *, int32, const struct HarnessResumeContext *, bool);
void session_stage_tool_context(int64 operation, int64 execution, const char digest[64], const char *bytes, size_t size);
bool session_try_resume(uint64_t, struct HarnessBeginBuffer *, const struct HarnessResumeContext *, bool defer_events);
bool session_try_begin_prompt(uint64_t, struct HarnessBeginBuffer *, Datum);
int session_tx(void (*execute)(void *), void *scratch);
pg_noreturn void session_bad_row(const char *detail);
void session_prepare(SPIPlanPtr *slot, const char *sql, int n, Oid *types);
void session_select_plan(SPIPlanPtr *slot, const char *sql, int n, Oid *types, Datum *args,
            const char *nulls, bool read_only, long count, int columns);
struct Row session_row(size_t i);
Datum session_get(struct Row r, int i, bool *is_null);
Datum session_required(struct Row r, int i);
uint64_t session_nonnegative(Datum d);
uint64_t session_u64(struct Row r, int i);
uint32_t session_u32(struct Row r, int i);
uint32_t session_wide_u32(struct Row r, int i);
bool session_flag(struct Row r, int i);
bool session_read_uuid_column(struct Row r, int i, uint8_t id[16]);
Datum session_make_uuid_datum(const uint8_t id[16]);
bool session_empty_id(const uint8_t id[16]);
bool session_valid_text(struct HarnessSessionBytes s, size_t max);
Datum session_text_arg(struct HarnessSessionBytes s);
Datum session_opt_uuid(const uint8_t id[16], char *null);
Datum session_opt_text(struct HarnessSessionBytes s, char *null);
struct Value session_bounded_column(struct Row r, int i, size_t max);
struct HarnessSessionSlice session_copy_value(struct Value s, char *payload, size_t *used);
enum HarnessSessionOutcome session_get_outcome(struct Row r);
bool session_binding_lock(const struct HarnessBinding *b, bool summary);
struct Row session_position(const struct HarnessBinding *b, const uint8_t session[16], uint64_t after);
bool session_room(struct HarnessSessionPage *page, size_t capacity, size_t need);
bool session_valid_epoch(uint64_t execution, uint32_t epoch);

#pragma GCC visibility pop
