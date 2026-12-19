#pragma once

#include "postgres.h"
#include "executor/spi.h"

typedef struct HarnessStatement {
    const char *sql;
    Oid *types;
    int count, options;
    SPIPlanPtr plan;
} HarnessStatement;

/* Backend-local plan storage. SPI retains responsibility for invalidation. */
#define RETAINED_STATEMENT(name, policy, query, ...) \
    static Oid name##_types[] = {__VA_ARGS__}; \
    static HarnessStatement name = {query, name##_types, lengthof(name##_types), policy, NULL}

static inline SPIPlanPtr
statement_plan(HarnessStatement *s)
{
    if (!s->plan) {
        SPIPlanPtr plan = SPI_prepare_cursor(s->sql, s->count, s->types, s->options);
        if (!plan || SPI_keepplan(plan) != 0)
            elog(ERROR, "could not retain harness statement");
        s->plan = plan;
    }
    return s->plan;
}

static inline int
statement_execute(HarnessStatement *s, Datum *args, const char *nulls, bool read_only, long rows)
{
    return SPI_execute_plan(statement_plan(s), args, nulls, read_only, rows);
}

static inline void
statement_run(HarnessStatement *s, Datum *args, const char *nulls, long rows, int expected)
{
    if (statement_execute(s, args, nulls, false, rows) != expected)
        elog(ERROR, "unexpected retained SPI statement result");
}
