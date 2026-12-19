#pragma once

#include "postgres.h"

/* Worker lifecycle shared with SPI transactions. */
bool harness_pg_stopping(void);

bool harness_pg_group_commit_enabled(void);
void harness_pg_commit_worker_transaction(void);
uint64_t harness_pg_delivery_lsn(void);
bool harness_pg_defer_delivery_wake(uint64_t lsn);
