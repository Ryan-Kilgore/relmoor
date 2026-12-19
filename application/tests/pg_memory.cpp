#include "pg/memory/arena.hpp"
#include "runtime/control_ingress.hpp"

#include <cstdio>
#include <cstdlib>
#include <stdexcept>

#if HARNESS_MEMORY_ASAN
#include <cerrno>
#include <csignal>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

extern "C" {
#include "postgres.h"
#include "fmgr.h"
}

namespace {
using harness::wire::PgBuddyResource;
using harness::wire::PgBumpResource;
using harness::wire::PgAllocSetResource;

void require(bool condition, const char *message)
{
    if (!condition) throw std::runtime_error(message);
}

void check_stats(const PgBuddyResource &buddy, PgBuddyResource::Stats wanted)
{
    const auto stats = buddy.stats();
    require(stats.live_bytes == wanted.live_bytes && stats.peak_bytes == wanted.peak_bytes &&
            stats.alloc_count == wanted.alloc_count && stats.oom_count == wanted.oom_count, "buddy telemetry mismatch");
}

void expect_oom(PgBuddyResource &buddy, std::size_t bytes)
{
    try {
        auto *p = buddy.allocate(bytes);
        buddy.deallocate(p, bytes);
    } catch (const std::bad_alloc &) {
        return;
    }
    throw std::runtime_error("buddy unexpectedly accepted allocation");
}

void test_stats(PgBumpResource &parent)
{
    PgBuddyResource buddy(parent, 256);
    check_stats(buddy, {0, 0, 0, 0});
    auto *small = buddy.allocate(13);
    auto *large = buddy.allocate(100);
    auto *last = buddy.allocate(1, 64);
    check_stats(buddy, {256, 256, 3, 0});
    expect_oom(buddy, 1);
    expect_oom(buddy, 257);
    check_stats(buddy, {256, 256, 3, 2});
    buddy.deallocate(small, 13);
    buddy.deallocate(last, 1, 64);
    check_stats(buddy, {128, 256, 3, 2});
    buddy.deallocate(large, 100);
    check_stats(buddy, {0, 256, 3, 2});
    auto *whole = buddy.allocate(256);
    require(whole == small, "buddy did not coalesce the full slab");
    check_stats(buddy, {256, 256, 4, 2});
    buddy.deallocate(whole, 256);
    check_stats(buddy, {0, 256, 4, 2});
}

#if HARNESS_MEMORY_ASAN
int asan_report_fd = -1; // Set only in the forked child.

void expect_asan_abort(void (*access)(volatile unsigned char *), unsigned char *p)
{
    int pipe_fds[2];
    require(pipe(pipe_fds) == 0, "cannot create ASan test pipe");
    const auto child = fork();
    if (child == 0) {
        close(pipe_fds[0]);
        asan_report_fd = pipe_fds[1];
        const rlimit core{0, 0};
        if (setrlimit(RLIMIT_CORE, &core) != 0) _exit(2);
        __asan_set_error_report_callback([](const char *) {
            const char reported = 'a';
            if (write(asan_report_fd, &reported, 1) != 1) _exit(2);
            std::abort();
        });
        access(p);
        _exit(0);
    }
    close(pipe_fds[1]);
    int status = 0;
    pid_t reaped = -1;
    if (child > 0) {
        do { reaped = waitpid(child, &status, 0); } while (reaped < 0 && errno == EINTR);
    }
    char reported = 0;
    const auto read_size = read(pipe_fds[0], &reported, 1);
    close(pipe_fds[0]);
    require(child > 0 && reaped == child && WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT &&
            read_size == 1 && reported == 'a', "invalid buddy access did not produce an ASan abort");
}

void test_buddy_deaths(PgBumpResource &parent)
{
    PgBuddyResource buddy(parent, 256);
    auto *p = static_cast<unsigned char *>(buddy.allocate(13));
    p[12] = 0;
    expect_asan_abort([](volatile unsigned char *bytes) { bytes[13] = 1; }, p);
    buddy.deallocate(p, 13);
    expect_asan_abort([](volatile unsigned char *bytes) { (void)bytes[0]; }, p);
}
#endif

void test_allocset(PgBumpResource &parent)
{
    PgAllocSetResource resource(parent, "harness AllocSet test");
    PgAllocSetResource sibling(parent, "harness AllocSet sibling");
    std::pmr::vector<int> live(&sibling);
    live.push_back(42);
    const auto keeper = resource.retained_bytes();
    auto *aligned = resource.allocate(23, 256);
    require(reinterpret_cast<std::uintptr_t>(aligned) % 256 == 0, "AllocSet alignment was lost");
    resource.deallocate(aligned, 23, 256);

    auto *first = resource.allocate(7000);
    resource.deallocate(first, 7000);
    auto *reused = resource.allocate(7000);
    require(first == reused, "AllocSet did not reuse the freed chunk");
    resource.deallocate(reused, 7000);

    {
        std::pmr::vector<std::pmr::string> strings(&resource);
        for (unsigned i = 0; i != 256; ++i) strings.emplace_back(7000, 'a');
        require(resource.retained_bytes() > keeper, "AllocSet did not acquire additional blocks");
    }
    require(resource.retained_bytes() > keeper, "free did not leave small AllocSet blocks for reuse");
    resource.reset();
    require(resource.retained_bytes() == keeper, "reset did not reclaim additional blocks");
    require(live.size() == 1 && live.front() == 42, "reset invalidated a live sibling");
    std::pmr::string after(7000, 'b', &resource);
    require(after.back() == 'b', "AllocSet was unusable after reset");
}

void test_proto_reset(PgBumpResource &parent)
{
    constexpr std::size_t threshold = 4 * 1024 * 1024;
    harness::wire::PgProtoScratch<relmoor::wire::ControlRequest> scratch(parent, "harness protobuf reset test");
    for (unsigned i = 0; i != 200000 && scratch.retained_bytes() < threshold; ++i) {
        scratch.use(0, [](auto &request) {
            request.mutable_prompt()->set_text("a non-SSO payload for scratch reset");
            request.Clear();
        });
    }
    require(scratch.retained_bytes() >= threshold, "protobuf scratch did not reach reset threshold");
    scratch.begin();
    require(scratch.retained_bytes() < threshold, "protobuf scratch did not reset");
    scratch.use(0, [](auto &request) {
        request.mutable_prompt()->set_text("a non-SSO payload after scratch reset");
        require(request.prompt().text() == "a non-SSO payload after scratch reset",
                "protobuf scratch was unusable after reset");
    });
}

void test_context_reuse()
{
    for (unsigned i = 0; i != 32; ++i) {
        PgBumpResource parent("harness memory test parent");
        for (unsigned j = 0; j != 8; ++j) {
            auto *bump = static_cast<unsigned char *>(parent.allocate(23, 256));
            require(reinterpret_cast<std::uintptr_t>(bump) % 256 == 0, "bump alignment was lost");
            bump[0] = bump[22] = 1;
#if HARNESS_MEMORY_ASAN
            require(__asan_address_is_poisoned(bump - 1) && __asan_address_is_poisoned(bump + 23),
                    "bump redzones are missing");
#endif
            auto *child = harness_bump_create(parent.context(), "harness memory test child", 8192, 8192);
            auto *nested = static_cast<unsigned char *>(harness_bump_allocate(child, 33, 64));
            require(nested != nullptr, "bump child allocation failed");
            nested[0] = nested[32] = 1;
            unsigned char *p;
            {
                PgBuddyResource buddy(parent, 512);
                p = static_cast<unsigned char *>(buddy.allocate(37));
                p[0] = p[36] = 1;
                buddy.deallocate(p, 37);
            }
#if HARNESS_MEMORY_ASAN
            require(__asan_region_is_poisoned(p, 512) == nullptr, "buddy destructor left poison in the parent slab");
#endif
            // Exercise both explicit reset (which deletes the raw child) and
            // context destruction with poisoned bump redzones still registered.
            if (j != 7) parent.reset();
        }
    }
}
} // namespace

extern "C" {
PG_FUNCTION_INFO_V1(harness_memory_test);

Datum harness_memory_test(PG_FUNCTION_ARGS)
{
    (void) fcinfo;
    char error[256]{};
    try {
        PgBumpResource parent("harness memory test");
        test_stats(parent);
        test_allocset(parent);
        test_proto_reset(parent);
#if HARNESS_MEMORY_ASAN
        test_buddy_deaths(parent);
#endif
        test_context_reuse();
    } catch (const std::exception &e) {
        snprintf(error, sizeof(error), "%s", e.what());
    }
    if (error[0]) ereport(ERROR, (errmsg_internal("%s", error)));
    PG_RETURN_VOID();
}
}
