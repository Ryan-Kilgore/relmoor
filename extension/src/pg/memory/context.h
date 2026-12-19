#pragma once

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

struct MemoryContextData;

/* Backend-thread only. Names have static lifetime. Reset callbacks must
 * return normally, including when PostgreSQL tears down a parent context. */
struct MemoryContextData *harness_bump_create(struct MemoryContextData *parent, const char *name,
                                             size_t init_bytes, size_t max_block_bytes);
void *harness_bump_allocate(struct MemoryContextData *, size_t bytes, size_t alignment);
struct MemoryContextData *harness_allocset_create(struct MemoryContextData *parent, const char *name);
void *harness_memory_allocate(struct MemoryContextData *, size_t bytes, size_t alignment);
void *harness_process_allocate(size_t bytes, size_t alignment);
size_t harness_memory_retained(struct MemoryContextData *);
void harness_memory_free(void *);
void harness_memory_reset(struct MemoryContextData *);
void harness_memory_delete(struct MemoryContextData *);

#ifdef __cplusplus
}
#endif
