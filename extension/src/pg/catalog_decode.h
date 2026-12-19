#pragma once

#include "postgres.h"
#include "executor/spi.h"
#include "utils/uuid.h"

static inline void
spi_connect(void)
{
    if (SPI_connect() != SPI_OK_CONNECT)
        elog(ERROR, "RELMOOR identity SPI connect failed");
}

static inline void
spi_finish(void)
{
    if (SPI_finish() != SPI_OK_FINISH)
        elog(ERROR, "RELMOOR identity SPI finish failed");
}

static inline bool
uuid_present(const uint8_t id[16])
{
    static const uint8_t nil[16];
    return id && memcmp(id, nil, sizeof(nil)) != 0;
}

static inline Datum
required(HeapTuple tuple, TupleDesc desc, int col)
{
    bool isnull;
    Datum value = SPI_getbinval(tuple, desc, col, &isnull);
    if (isnull)
        elog(ERROR, "RELMOOR catalog returned a missing required field");
    return value;
}

static inline bool
copy_uuid(HeapTuple tuple, TupleDesc desc, int col, uint8_t out[16])
{
    bool isnull;
    Datum value = SPI_getbinval(tuple, desc, col, &isnull);
    if (isnull)
        return false;
    memcpy(out, DatumGetUUIDP(value)->data, 16);
    if (!uuid_present(out))
        elog(ERROR, "RELMOOR catalog returned a nil UUID");
    return true;
}

static inline uint64_t
nullable_positive(HeapTuple tuple, TupleDesc desc, int col)
{
    bool isnull;
    Datum value = SPI_getbinval(tuple, desc, col, &isnull);
    if (isnull)
        return 0;
    if (DatumGetInt64(value) <= 0)
        elog(ERROR, "RELMOOR catalog returned invalid identity coordinates");
    return (uint64_t) DatumGetInt64(value);
}
