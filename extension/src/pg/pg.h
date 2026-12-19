#pragma once

enum HarnessPgResult {
    HARNESS_PG_UNUSABLE = -1,
    HARNESS_PG_COMMITTED = 0,
    HARNESS_PG_ABORTED = 1,
    HARNESS_PG_CORRUPT = 3,
};
