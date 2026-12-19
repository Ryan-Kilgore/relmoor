#include "postgres.h"

#include "utils/memutils.h"
#include "utils/memutils_internal.h"
#include "utils/memutils_memorychunk.h"

#include "pg/memory/context.h"
#include "pg/memory/instrumentation.h"

#if HARNESS_MEMORY_ASAN
enum { bump_asan_alignment = 8, bump_asan_redzone = 16 };
StaticAssertDecl(MAXIMUM_ALIGNOF % bump_asan_alignment == 0,
                 "PostgreSQL allocations must align to an ASan shadow granule");

struct BumpAsanAllocation {
    MemoryContextCallback cleanup;
    size_t region_size;
};

static void
unpoison_bump_allocation(void *arg)
{
    struct BumpAsanAllocation *allocation = arg;
    HARNESS_ASAN_UNPOISON((char *) allocation + MAXALIGN(sizeof(*allocation)), allocation->region_size);
}
#endif

MemoryContext
harness_bump_create(MemoryContext parent, const char *name, size_t init_bytes, size_t max_block_bytes)
{
    if (!name || init_bytes < 1024 || init_bytes > max_block_bytes ||
        max_block_bytes > MEMORYCHUNK_MAX_BLOCKOFFSET || !AllocHugeSizeIsValid(max_block_bytes) ||
        init_bytes != MAXALIGN(init_bytes) || max_block_bytes != MAXALIGN(max_block_bytes))
        return NULL;

    MemoryContext caller = CurrentMemoryContext;
    volatile MemoryContext context = NULL;

    PG_TRY();
    {
#if HARNESS_MEMORY_ASAN
        context = AllocSetContextCreateInternal(parent ? parent : TopMemoryContext, name, 0, 8192, 8192);
#else
        context = BumpContextCreate(parent ? parent : TopMemoryContext, name, 0, init_bytes, max_block_bytes);
#endif
    }
    PG_CATCH();
    {
        MemoryContextSwitchTo(caller);
        FlushErrorState();
    }
    PG_END_TRY();
    return context;
}

void *
harness_bump_allocate(MemoryContext context, size_t bytes, size_t alignment)
{
    if (!context || !alignment || (alignment & (alignment - 1)) != 0)
        return NULL;
    if (!bytes)
        bytes = 1;
#if HARNESS_MEMORY_ASAN
    const size_t header = MAXALIGN(sizeof(struct BumpAsanAllocation));
    alignment = Max(alignment, bump_asan_alignment);
    const size_t mask = alignment - 1;
    const size_t overhead = header + 2 * bump_asan_redzone + MAXIMUM_ALIGNOF - 1;
    if (mask > MaxAllocSize - overhead || bytes > MaxAllocSize - overhead - mask)
        return NULL;

    const size_t region_size = MAXALIGN(bytes + mask + 2 * bump_asan_redzone);
    struct BumpAsanAllocation *allocation = MemoryContextAllocExtended(context,
        header + region_size, MCXT_ALLOC_NO_OOM);
    if (!allocation)
        return NULL;

    char *region = (char *) allocation + header;
    char *payload = region + bump_asan_redzone;
    const size_t misalignment = (uintptr_t) payload & mask;
    if (misalignment)
        payload += alignment - misalignment;

    /* PostgreSQL can reset or delete a context through its parent. Register
     * cleanup before poisoning so every teardown path clears the shadow. */
    allocation->region_size = region_size;
    allocation->cleanup.func = unpoison_bump_allocation;
    allocation->cleanup.arg = allocation;
    MemoryContextRegisterResetCallback(context, &allocation->cleanup);
    HARNESS_ASAN_POISON(region, region_size);
    HARNESS_ASAN_UNPOISON(payload, bytes);
    return payload;
#else
    size_t padding = alignment > MAXIMUM_ALIGNOF ? alignment - 1 : 0;
    if (padding > MaxAllocSize || bytes > MaxAllocSize - padding)
        return NULL;

    /* The requested size is valid and NO_OOM makes exhaustion return NULL. */
    void *storage = MemoryContextAllocExtended(context, bytes + padding, MCXT_ALLOC_NO_OOM);
    if (!storage || !padding)
        return storage;

    const size_t misalignment = (uintptr_t) storage & padding;
    return (char *) storage + (misalignment ? alignment - misalignment : 0);
#endif
}

MemoryContext
harness_allocset_create(MemoryContext parent, const char *name)
{
    if (!name)
        return NULL;
    MemoryContext caller = CurrentMemoryContext;
    volatile MemoryContext context = NULL;
    PG_TRY();
    {
        context = AllocSetContextCreateInternal(parent ? parent : TopMemoryContext, name, 0, 8192, 65536);
    }
    PG_CATCH();
    {
        MemoryContextSwitchTo(caller);
        FlushErrorState();
    }
    PG_END_TRY();
    return context;
}

void *
harness_memory_allocate(MemoryContext context, size_t bytes, size_t alignment)
{
    if (!context || !alignment || alignment > 4096 || (alignment & (alignment - 1)) != 0)
        return NULL;
    if (!bytes)
        bytes = 1;
    if (alignment <= MAXIMUM_ALIGNOF)
        return AllocSizeIsValid(bytes) ? MemoryContextAllocExtended(context, bytes, MCXT_ALLOC_NO_OOM) : NULL;

    /* Include the sentinel reserved by assert builds of PostgreSQL. */
    if (bytes > MaxAllocSize - PallocAlignedExtraBytes(alignment) - 1)
        return NULL;
    return MemoryContextAllocAligned(context, bytes, alignment, MCXT_ALLOC_NO_OOM);
}

void *
harness_process_allocate(size_t bytes, size_t alignment)
{
    return harness_memory_allocate(TopMemoryContext, bytes, alignment);
}

size_t
harness_memory_retained(MemoryContext context)
{
    return MemoryContextMemAllocated(context, false);
}

void
harness_memory_free(void *pointer)
{
    if (pointer)
        pfree(pointer);
}

void
harness_memory_reset(MemoryContext context)
{
    if (context)
        MemoryContextReset(context);
}

void
harness_memory_delete(MemoryContext context)
{
    if (context)
        MemoryContextDelete(context);
}
