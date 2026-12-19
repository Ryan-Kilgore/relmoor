#include "stages.hpp"

#include <atomic>
#include <bit>
#include <cstddef>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

namespace harness::fixture_stage {
namespace {
constexpr std::uint32_t capacity = 262144;
constexpr char magic[] = "RLMSTG1";
struct Capture {
    char magic[8];
    std::uint32_t reserved, overflow;
    Sample rows[capacity];
};
static_assert(sizeof(Sample) == 72 && offsetof(Capture, rows) == 16);
static_assert(std::endian::native == std::endian::little);
using Counter = std::atomic_ref<std::uint32_t>;
static_assert(Counter::is_always_lock_free);
static_assert(alignof(Capture) >= Counter::required_alignment);
static_assert(offsetof(Capture, reserved) % Counter::required_alignment == 0);
static_assert(offsetof(Capture, overflow) % Counter::required_alignment == 0);
static_assert((offsetof(Capture, rows) + offsetof(Sample, kind)) % Counter::required_alignment == 0);
static_assert(sizeof(Sample) % Counter::required_alignment == 0);

Capture *open_capture() noexcept
{
    const char *path = std::getenv("RELMOOR_FIXTURE_STAGE_TRACE");
    if (!path || path[0] != '/') return nullptr;
    constexpr char loopback[] = "http://127.0.0.1:";
    const char *provider = std::getenv("RELMOOR_PROVIDER_TEST_BASE_URL");
    if (!provider || std::strncmp(provider, loopback, sizeof(loopback) - 1) != 0)
        return nullptr;
    int fd = open(path, O_RDWR | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return nullptr;
    struct stat st;
    void *mapped = MAP_FAILED;
    if (fstat(fd, &st) == 0 && S_ISREG(st.st_mode) && st.st_uid == geteuid() &&
        !(st.st_mode & 077) && st.st_size == static_cast<off_t>(sizeof(Capture)))
        mapped = mmap(nullptr, sizeof(Capture), PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    close(fd);
    if (mapped == MAP_FAILED) return nullptr;
    auto *trace = static_cast<Capture *>(mapped);
    if (std::memcmp(trace->magic, magic, sizeof(magic)) == 0) return trace;
    munmap(trace, sizeof(Capture));
    return nullptr;
}

Capture *capture() noexcept
{
    // First reached by the owning worker, never the postmaster or DNS helpers.
    static auto *const trace = open_capture();
    return trace;
}
} // namespace

std::uint64_t now() noexcept
{
    if (!capture()) return 0;
    timespec tp;
    if (clock_gettime(CLOCK_MONOTONIC, &tp) != 0) return 0;
    return std::uint64_t(tp.tv_sec) * 1'000'000'000 + tp.tv_nsec;
}

void record(Kind kind, const Sample &sample) noexcept
{
    if (!sample.start_ns || !sample.end_ns) return;
    auto *trace = capture();
    if (!trace) return;
    Counter reserved(trace->reserved);
    auto index = reserved.load(std::memory_order_relaxed);
    do {
        if (index >= capacity) {
            Counter(trace->overflow).store(1, std::memory_order_relaxed);
            return;
        }
    } while (!reserved.compare_exchange_weak(index, index + 1, std::memory_order_relaxed));
    auto &out = trace->rows[index];
    std::memcpy(&out, &sample, offsetof(Sample, pid));
    static const auto pid = static_cast<std::uint32_t>(getpid());
    out.pid = pid;
    // Readers count abandoned reservations as missing; neither writer waits
    // for the other process or overwrites a completed record at capacity.
    Counter(out.kind).store(kind, std::memory_order_release);
}
} // namespace harness::fixture_stage
