#pragma once

#include "pg/memory/context.h"
#include "pg/memory/instrumentation.h"

#include <cstdint>
#include <memory>
#include <memory_resource>
#include <span>
#include <type_traits>
#include <utility>

#if HARNESS_MEMORY_CHECK_THREAD
#include <thread>
#endif

namespace harness::wire {

// Backing storage belongs to TopMemoryContext. Only the kernel-visible
// reactor buffers need to survive ordinary worker teardown on fatal I/O.
class PgProcessResource final : public std::pmr::memory_resource {
    void *do_allocate(std::size_t bytes, std::size_t alignment) override;
    void do_deallocate(void *p, std::size_t, std::size_t) noexcept override;
    bool do_is_equal(const std::pmr::memory_resource &other) const noexcept override { return this == &other; }
#if HARNESS_MEMORY_CHECK_THREAD
    const std::thread::id owner_ = std::this_thread::get_id();
#endif
};

template<class T>
struct ArenaDestroy {
    void operator()(T *object) const noexcept { std::destroy_at(object); }
};

template<class T>
using ArenaPtr = std::unique_ptr<T, ArenaDestroy<T>>;

class PgBumpResource final : public std::pmr::memory_resource {
public:
    explicit PgBumpResource(const char *name, MemoryContextData *parent = nullptr,
                            std::size_t init_bytes = 8192, std::size_t max_block_bytes = 65536);
    ~PgBumpResource() override;
    PgBumpResource(const PgBumpResource &) = delete;
    PgBumpResource &operator=(const PgBumpResource &) = delete;

    // Destroy objects and child resource owners before reset. PostgreSQL deletes
    // descendant contexts and invalidates all allocations in this context.
    void reset() noexcept;
    MemoryContextData *context() const noexcept { return context_; }

    template<class T, class... Args>
    ArenaPtr<T> make(Args &&...args)
    {
        auto *p = std::pmr::polymorphic_allocator<T>(this).allocate(1);
        return ArenaPtr<T>(std::construct_at(p, std::forward<Args>(args)...));
    }

    template<class T>
    std::span<T> buffer(std::size_t count)
    {
        static_assert(std::is_trivially_default_constructible_v<T> && std::is_trivially_destructible_v<T>);
        auto *p = std::pmr::polymorphic_allocator<T>(this).allocate(count);
        std::uninitialized_default_construct_n(p, count);
        return {p, count};
    }

private:
    void *do_allocate(std::size_t bytes, std::size_t alignment) override;
    void do_deallocate(void *, std::size_t, std::size_t) noexcept override;
    bool do_is_equal(const std::pmr::memory_resource &other) const noexcept override { return this == &other; }

#if HARNESS_MEMORY_CHECK_THREAD
    const std::thread::id owner_ = std::this_thread::get_id();
#endif
    MemoryContextData *const context_;
};

// Backend-thread only. The parent owns the backing allocation and must
// outlive this resource. Clients release blocks before either resource dies.
// Supports alignments up to the smaller of the slab size and 4 KiB.
class PgBuddyResource final : public std::pmr::memory_resource {
public:
    struct Stats {
        std::size_t live_bytes, peak_bytes; // Rounded block bytes.
        std::uint64_t alloc_count, oom_count; // Successful and failed allocation requests.
    };

    PgBuddyResource(PgBumpResource &parent, std::size_t slab_bytes);
    ~PgBuddyResource() override;
    PgBuddyResource(const PgBuddyResource &) = delete;
    PgBuddyResource &operator=(const PgBuddyResource &) = delete;

    Stats stats() const noexcept;

private:
    void *do_allocate(std::size_t bytes, std::size_t alignment) override;
    void do_deallocate(void *, std::size_t bytes, std::size_t alignment) noexcept override;
    bool do_is_equal(const std::pmr::memory_resource &other) const noexcept override { return this == &other; }

    std::size_t block_size(std::size_t bytes, std::size_t alignment) const noexcept;
    void update_ancestors(std::size_t node, int order) noexcept;

    static constexpr std::size_t min_block = 64;
    static constexpr std::size_t max_alignment = 4096;
    static constexpr int allocated = -2, no_free = -1;
#if HARNESS_MEMORY_CHECK_THREAD
    const std::thread::id owner_ = std::this_thread::get_id();
#endif
    const std::size_t slab_bytes_;
    std::byte *slab_;
    signed char *free_order_;
    Stats stats_{};
};

// Owns a child AllocSet for mixed-size allocations. The parent must outlive it.
class PgAllocSetResource final : public std::pmr::memory_resource {
public:
    PgAllocSetResource(PgBumpResource &parent, const char *name);
    ~PgAllocSetResource() override;
    PgAllocSetResource(const PgAllocSetResource &) = delete;
    PgAllocSetResource &operator=(const PgAllocSetResource &) = delete;

    // Destroy all clients and any child context owners before reset.
    void reset() noexcept;
    std::size_t retained_bytes() const noexcept;

private:
    void *do_allocate(std::size_t bytes, std::size_t alignment) override;
    void do_deallocate(void *p, std::size_t, std::size_t) noexcept override;
    bool do_is_equal(const std::pmr::memory_resource &other) const noexcept override { return this == &other; }

#if HARNESS_MEMORY_CHECK_THREAD
    const std::thread::id owner_ = std::this_thread::get_id();
#endif
    MemoryContextData *const context_;
};

} // namespace harness::wire
