#pragma once

#include "postgres.h"
#include "utils/memutils.h"

bool harness_identity_db_can_transact(void);
void harness_identity_db_abort(MemoryContext caller);

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
uint64_t harness_identity_fixture_stamp(const uint8_t binding[16]);
#endif
