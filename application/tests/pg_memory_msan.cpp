#include "pg/memory/arena.hpp"

#include <sanitizer/msan_interface.h>

#include <cstddef>
#include <cstdio>
#include <cstdlib>

// Exercise the production buddy implementation without a PostgreSQL or TLS
// shared library whose writes MemorySanitizer cannot see.
struct MemoryContextData {
    alignas(4096) std::byte storage[4096];
    std::size_t used = 0;
};

namespace {
MemoryContextData context;
MemoryContextData allocset;

void require(bool condition, const char *message)
{
    if (condition) return;
    std::fputs(message, stderr);
    std::fputc('\n', stderr);
    std::exit(1);
}
} // namespace

extern "C" MemoryContextData *harness_bump_create(MemoryContextData *, const char *, std::size_t, std::size_t)
{
    return &context;
}

extern "C" void *harness_bump_allocate(MemoryContextData *owner, std::size_t bytes, std::size_t alignment)
{
    if (alignment > alignof(MemoryContextData)) return nullptr;
    const auto offset = (owner->used + alignment - 1) & ~(alignment - 1);
    if (offset > sizeof(owner->storage) || bytes > sizeof(owner->storage) - offset) return nullptr;
    owner->used = offset + bytes;
    return owner->storage + offset;
}

extern "C" void harness_memory_reset(MemoryContextData *owner) { owner->used = 0; }
extern "C" void harness_memory_delete(MemoryContextData *owner) { harness_memory_reset(owner); }
extern "C" MemoryContextData *harness_allocset_create(MemoryContextData *, const char *) { return &allocset; }
extern "C" void *harness_memory_allocate(MemoryContextData *owner, std::size_t bytes, std::size_t alignment)
{
    return harness_bump_allocate(owner, bytes, alignment);
}
extern "C" std::size_t harness_memory_retained(MemoryContextData *) { return 4096; }
extern "C" void harness_memory_free(void *) { allocset.used = 0; }

int main(int argc, char **)
{
    harness::wire::PgBumpResource parent("memory sanitizer fixture");
    constexpr std::size_t size = 13;
    {
    harness::wire::PgBuddyResource buddy(parent, 256);
    auto *p = static_cast<unsigned char *>(buddy.allocate(size));
    if (argc > 1) {
        const volatile unsigned char *unwritten = p;
        return unwritten[0];
    }
    require(__msan_test_shadow(p, size) == 0, "new buddy allocation is marked initialized");
    for (std::size_t i = 0; i != size; ++i) p[i] = 7;
    require(__msan_test_shadow(p, size) == -1, "initialized buddy bytes still carry poison");
    buddy.deallocate(p, size);
    auto *reused = buddy.allocate(size);
    require(reused == p && __msan_test_shadow(reused, size) == 0, "reused buddy block is marked initialized");
    buddy.deallocate(reused, size);
    }
    parent.reset();
    // Reuse initialized keeper and freelist storage, not merely fresh pages.
    {
        harness::wire::PgBumpResource bump("bump sanitizer fixture");
        auto *first = static_cast<unsigned char *>(bump.allocate(size));
        for (std::size_t i = 0; i != size; ++i) first[i] = 1;
        bump.reset();
        auto *again = static_cast<unsigned char *>(bump.allocate(size));
        require(again == first && __msan_test_shadow(again, size) == 0, "reset bump allocation is initialized");
    }
    {
        harness::wire::PgAllocSetResource resource(parent, "AllocSet sanitizer fixture");
        auto *first = static_cast<unsigned char *>(resource.allocate(size));
        for (std::size_t i = 0; i != size; ++i) first[i] = 1;
        resource.deallocate(first, size);
        auto *again = static_cast<unsigned char *>(resource.allocate(size));
        require(again == first && __msan_test_shadow(again, size) == 0, "recycled allocation is initialized");
        for (std::size_t i = 0; i != size; ++i) again[i] = 2;
        resource.deallocate(again, size);
        resource.reset();
        auto *after = static_cast<unsigned char *>(resource.allocate(size));
        require(after == first && __msan_test_shadow(after, size) == 0, "reset AllocSet allocation is initialized");
        resource.deallocate(after, size);
    }
    std::puts("PASS: MSan marks fresh and reused buddy, bump and AllocSet allocations uninitialized");
}
