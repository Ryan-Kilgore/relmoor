#include "pg/memory/arena.hpp"

#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <new>

namespace harness::wire {

#if HARNESS_MEMORY_CHECK_THREAD
namespace {
void check_owner(std::thread::id owner) noexcept
{
    if (owner == std::this_thread::get_id()) return;
    assert(false && "PostgreSQL memory resource accessed from a different thread");
    std::abort();
}
} // namespace
#define HARNESS_CHECK_MEMORY_OWNER() check_owner(owner_)
#else
#define HARNESS_CHECK_MEMORY_OWNER() ((void)0)
#endif

void *PgProcessResource::do_allocate(std::size_t bytes, std::size_t alignment)
{
    HARNESS_CHECK_MEMORY_OWNER();
    auto *p = harness_process_allocate(bytes, alignment);
    if (!p) throw std::bad_alloc{};
    return p;
}

void PgProcessResource::do_deallocate(void *p, std::size_t, std::size_t) noexcept
{
    HARNESS_CHECK_MEMORY_OWNER();
    harness_memory_free(p);
}

PgBumpResource::PgBumpResource(const char *name, MemoryContextData *parent,
                               std::size_t init_bytes, std::size_t max_block_bytes)
    : context_(harness_bump_create(parent, name, init_bytes, max_block_bytes))
{
    if (!context_) throw std::bad_alloc{};
}

PgBumpResource::~PgBumpResource()
{
    HARNESS_CHECK_MEMORY_OWNER();
    harness_memory_delete(context_);
}

void PgBumpResource::reset() noexcept
{
    HARNESS_CHECK_MEMORY_OWNER();
    harness_memory_reset(context_);
}

void *PgBumpResource::do_allocate(std::size_t bytes, std::size_t alignment)
{
    HARNESS_CHECK_MEMORY_OWNER();
    if (auto *p = harness_bump_allocate(context_, bytes, alignment)) {
        HARNESS_MSAN_UNINIT(p, bytes);
        return p;
    }
    throw std::bad_alloc{};
}

void PgBumpResource::do_deallocate(void *, std::size_t, std::size_t) noexcept
{
    HARNESS_CHECK_MEMORY_OWNER();
}

PgBuddyResource::PgBuddyResource(PgBumpResource &parent, std::size_t slab_bytes)
    : slab_bytes_(slab_bytes)
{
    if (!std::has_single_bit(slab_bytes) || slab_bytes < min_block) throw std::bad_alloc{};
    // Slot zero is unused. A wholly free or allocated node hides its children.
    const auto nodes = 2 * (slab_bytes / min_block);
    if (slab_bytes > std::numeric_limits<std::size_t>::max() - nodes) throw std::bad_alloc{};
    const auto slab_alignment = std::min(slab_bytes, max_alignment);
    slab_ = static_cast<std::byte *>(parent.allocate(slab_bytes + nodes, slab_alignment));
    std::uninitialized_default_construct_n(slab_, slab_bytes);
    free_order_ = reinterpret_cast<signed char *>(slab_ + slab_bytes);
    std::uninitialized_default_construct_n(free_order_, nodes);
    free_order_[1] = static_cast<signed char>(std::countr_zero(slab_bytes / min_block));
    HARNESS_ASAN_POISON(slab_, slab_bytes_);
}

PgBuddyResource::~PgBuddyResource()
{
    HARNESS_CHECK_MEMORY_OWNER();
    // PostgreSQL can reuse or free the backing chunk after this resource dies.
    HARNESS_ASAN_UNPOISON(slab_, slab_bytes_);
}

PgBuddyResource::Stats PgBuddyResource::stats() const noexcept
{
    HARNESS_CHECK_MEMORY_OWNER();
    return stats_;
}

std::size_t PgBuddyResource::block_size(std::size_t bytes, std::size_t alignment) const noexcept
{
    if (!std::has_single_bit(alignment) || bytes > slab_bytes_ ||
        alignment > std::min(slab_bytes_, max_alignment)) return 0;
    return std::bit_ceil(std::max({bytes, alignment, min_block}));
}

void PgBuddyResource::update_ancestors(std::size_t node, int order) noexcept
{
    while (node > 1) {
        const auto left = node & ~std::size_t{1};
        const auto a = free_order_[left], b = free_order_[left + 1];
        node /= 2;
        free_order_[node] = static_cast<signed char>(
            a == order && b == order ? order + 1 : std::max<int>({a, b, no_free}));
        ++order;
    }
}

void *PgBuddyResource::do_allocate(std::size_t bytes, std::size_t alignment)
{
    HARNESS_CHECK_MEMORY_OWNER();
    const auto block = block_size(bytes, alignment);
    const int target = block ? std::countr_zero(block / min_block) : 0;
    if (!block || free_order_[1] < target) {
        ++stats_.oom_count;
        throw std::bad_alloc{};
    }

    std::size_t node = 1;
    for (int order = std::countr_zero(slab_bytes_ / min_block); order > target; --order) {
        const auto left = node * 2;
        if (free_order_[node] == order)
            free_order_[left] = free_order_[left + 1] = static_cast<signed char>(order - 1);
        node = free_order_[left] >= target ? left : left + 1;
    }
    free_order_[node] = allocated;
    update_ancestors(node, target);
    stats_.live_bytes += block;
    stats_.peak_bytes = std::max(stats_.peak_bytes, stats_.live_bytes);
    ++stats_.alloc_count;
    auto *p = slab_ + (node - slab_bytes_ / block) * block;
    HARNESS_ASAN_UNPOISON(p, bytes);
#if !defined(NDEBUG)
    std::memset(p, 0xCD, bytes);
#endif
    HARNESS_MSAN_UNINIT(p, bytes);
    return p;
}

void PgBuddyResource::do_deallocate(void *p, std::size_t bytes, std::size_t alignment) noexcept
{
    HARNESS_CHECK_MEMORY_OWNER();
    const auto block = block_size(bytes, alignment);
    const auto base = reinterpret_cast<std::uintptr_t>(slab_);
    const auto address = reinterpret_cast<std::uintptr_t>(p);
    if (!block || address < base) { assert(false && "invalid buddy deallocation"); return; }
    const auto offset = address - base;
    if (offset >= slab_bytes_ || offset % block) { assert(false && "invalid buddy deallocation"); return; }

    const auto node = slab_bytes_ / block + offset / block;
    const int target = std::countr_zero(block / min_block);
    // Walk from the root so a coalesced node never exposes stale descendants.
    const int root = std::countr_zero(slab_bytes_ / min_block);
    for (int order = root; order > target; --order) {
        const auto ancestor = node >> (order - target);
        if (free_order_[ancestor] == order || free_order_[ancestor] == allocated) {
            assert(false && "invalid buddy deallocation");
            return;
        }
    }
    if (free_order_[node] != allocated) { assert(false && "invalid buddy deallocation"); return; }
#if !defined(NDEBUG)
    HARNESS_ASAN_UNPOISON(p, block);
    std::memset(p, 0xDD, block);
#endif
    HARNESS_ASAN_POISON(p, block);
    stats_.live_bytes -= block;
    free_order_[node] = static_cast<signed char>(target);
    update_ancestors(node, target);
}

PgAllocSetResource::PgAllocSetResource(PgBumpResource &parent, const char *name)
    : context_(harness_allocset_create(parent.context(), name))
{
    if (!context_) throw std::bad_alloc{};
}

PgAllocSetResource::~PgAllocSetResource()
{
    HARNESS_CHECK_MEMORY_OWNER();
    harness_memory_delete(context_);
}

void PgAllocSetResource::reset() noexcept
{
    HARNESS_CHECK_MEMORY_OWNER();
    harness_memory_reset(context_);
}

std::size_t PgAllocSetResource::retained_bytes() const noexcept
{
    HARNESS_CHECK_MEMORY_OWNER();
    return harness_memory_retained(context_);
}

void *PgAllocSetResource::do_allocate(std::size_t bytes, std::size_t alignment)
{
    HARNESS_CHECK_MEMORY_OWNER();
    auto *p = harness_memory_allocate(context_, bytes, alignment);
    if (!p) throw std::bad_alloc{};
    HARNESS_MSAN_UNINIT(p, bytes);
    return p;
}

void PgAllocSetResource::do_deallocate(void *p, std::size_t, std::size_t) noexcept
{
    HARNESS_CHECK_MEMORY_OWNER();
    harness_memory_free(p);
}

} // namespace harness::wire
