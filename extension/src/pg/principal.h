#pragma once

#include "postgres.h"

enum HarnessAppPrincipal {
    HARNESS_APP_CONTROLLER, HARNESS_APP_WORKER, HARNESS_APP_RECIPIENT, HARNESS_APP_PRINCIPALS
};

/* Transaction-local catalog access; invalidations discard cached identities. */
Oid harness_app_principal_oid(enum HarnessAppPrincipal principal);
Datum harness_pg_spi_value(int result);
