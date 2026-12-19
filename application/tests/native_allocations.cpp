/* Test-only counters for ordinary C++ new/new[] on this owner thread. */
#include "pg/worker.h"

#include <dlfcn.h>
#include <fcntl.h>
#include <execinfo.h>
#include <link.h>
#include <limits.h>
#include <sys/syscall.h>
#include <unistd.h>

#include <cinttypes>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <time.h>
#include <cstring>
#include <new>
#include <cerrno>

namespace {
struct Count { std::uint64_t requests, bytes; };
thread_local Count count{};
thread_local unsigned active = 0;

// Stack traces are deliberately separate from the timing fixture. Each thread
// gets a private, bounded file; only addresses, ELF identities and paths are
// recorded, never allocation contents.
thread_local int stack_fd = -1;
thread_local pid_t stack_pid = 0;
thread_local std::uint64_t stack_written = 0;
constexpr std::uint64_t stack_limit = 64 * 1024 * 1024;
struct Range { std::uintptr_t start, end; };
struct CachedModule {
    std::uintptr_t base;
    Range ranges[16];
    unsigned range_count;
    bool resolved;
};
thread_local CachedModule modules[256];
thread_local unsigned module_count = 0;
thread_local unsigned long long loader_unloads = 0;
thread_local unsigned stack_depth = 0;

int loader_info(dl_phdr_info *info, std::size_t size, void *arg) {
    if (size < offsetof(dl_phdr_info, dlpi_subs) + sizeof(info->dlpi_subs)) std::abort();
    *static_cast<unsigned long long *>(arg) = info->dlpi_subs;
    return 1;
}

unsigned long long unloads() {
    unsigned long long count{};
    if (!dl_iterate_phdr(loader_info, &count)) std::abort();
    return count;
}

void stack_write(const char *data, std::size_t length) {
    if (length > stack_limit - stack_written) std::abort();
    while (length) {
        const auto n = write(stack_fd, data, length);
        if (n <= 0) std::abort();
        data += n;
        length -= static_cast<std::size_t>(n);
        stack_written += static_cast<std::size_t>(n);
    }
}

void stack_open() {
    const auto *directory = std::getenv("RELMOOR_FIXTURE_ALLOC_STACKS");
    if (!directory || !*directory) return;
    const auto pid = getpid();
    if (stack_fd >= 0 && stack_pid == pid) return;
    if (stack_fd >= 0) close(stack_fd);
    char path[PATH_MAX];
    const int n = std::snprintf(path, sizeof(path), "%s/alloc-%d-%ld.trace",
                                directory, pid, syscall(SYS_gettid));
    if (n <= 0 || n >= static_cast<int>(sizeof(path))) std::abort();
    stack_fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (stack_fd < 0) std::abort();
    stack_pid = pid;
    stack_written = 0;
    module_count = 0;
    stack_depth = 0;
    constexpr char header[] = "RELMOOR_ALLOC_STACKS_2\n";
    stack_write(header, sizeof(header) - 1);
}

struct Module {
    std::uintptr_t pc;
    std::uintptr_t base = 0;
    const char *path = nullptr;
    const unsigned char *id = nullptr;
    std::size_t id_size = 0;
    Range ranges[16]{};
    unsigned range_count = 0;
};

int find_module(dl_phdr_info *info, std::size_t, void *arg) {
    auto &module = *static_cast<Module *>(arg);
    bool contains = false;
    for (std::size_t i = 0; i < info->dlpi_phnum; ++i) {
        const auto &ph = info->dlpi_phdr[i];
        const auto start = static_cast<std::uintptr_t>(info->dlpi_addr) + ph.p_vaddr;
        if (ph.p_type == PT_LOAD && module.pc >= start && module.pc - start < ph.p_memsz)
            contains = true;
    }
    if (!contains) return 0;
    module.base = info->dlpi_addr;
    module.path = info->dlpi_name[0] ? info->dlpi_name : "/proc/self/exe";
    for (std::size_t i = 0; i < info->dlpi_phnum; ++i) {
        const auto &ph = info->dlpi_phdr[i];
        if (ph.p_type != PT_LOAD || !ph.p_memsz) continue;
        if (module.range_count == 16) std::abort();
        const auto start = static_cast<std::uintptr_t>(info->dlpi_addr) + ph.p_vaddr;
        module.ranges[module.range_count++] = {start, start + ph.p_memsz};
    }
    for (std::size_t i = 0; i < info->dlpi_phnum; ++i) {
        const auto &ph = info->dlpi_phdr[i];
        if (ph.p_type != PT_NOTE) continue;
        const auto *p = reinterpret_cast<const unsigned char *>(info->dlpi_addr + ph.p_vaddr);
        std::size_t left = ph.p_memsz;
        while (left >= sizeof(ElfW(Nhdr))) {
            ElfW(Nhdr) note;
            std::memcpy(&note, p, sizeof(note));
            p += sizeof(note);
            left -= sizeof(note);
            const auto namesz = (static_cast<std::size_t>(note.n_namesz) + 3) & ~std::size_t(3);
            const auto descsz = (static_cast<std::size_t>(note.n_descsz) + 3) & ~std::size_t(3);
            if (namesz > left || descsz > left - namesz) break;
            if (note.n_type == NT_GNU_BUILD_ID && note.n_namesz == 4 &&
                std::memcmp(p, "GNU", 4) == 0 && note.n_descsz && note.n_descsz <= 64) {
                module.id = p + namesz;
                module.id_size = note.n_descsz;
                return 1;
            }
            p += namesz + descsz;
            left -= namesz + descsz;
        }
    }
    return 1;
}

unsigned stack_module(std::uintptr_t pc) {
    for (unsigned i = 0; i < module_count; ++i)
        for (unsigned j = 0; j < modules[i].range_count; ++j)
            if (pc >= modules[i].ranges[j].start && pc < modules[i].ranges[j].end)
                return i;
    Module module{pc};
    dl_iterate_phdr(find_module, &module);
    if (!module.path) return 256;
    if (module_count == 256) std::abort();
    const auto index = module_count++;
    auto &cached = modules[index];
    cached.base = module.base;
    cached.range_count = module.range_count;
    std::memcpy(cached.ranges, module.ranges, sizeof(module.ranges));
    char resolved[PATH_MAX];
    cached.resolved = module.id && realpath(module.path, resolved);
    if (!cached.resolved) return index;
    static constexpr char hex[] = "0123456789abcdef";
    char row[PATH_MAX * 2 + 256];
    const int n = std::snprintf(row, sizeof(row), "M %u %" PRIxPTR " ", index, module.base);
    if (n <= 0 || n >= static_cast<int>(sizeof(row))) std::abort();
    std::size_t pos = n;
    for (std::size_t j = 0; j < module.id_size; ++j) {
        row[pos++] = hex[module.id[j] >> 4];
        row[pos++] = hex[module.id[j] & 15];
    }
    row[pos++] = ' ';
    for (const unsigned char *p = reinterpret_cast<const unsigned char *>(resolved); *p; ++p) {
        if (pos + 3 >= sizeof(row)) std::abort();
        row[pos++] = hex[*p >> 4];
        row[pos++] = hex[*p & 15];
    }
    row[pos++] = '\n';
    stack_write(row, pos);
    return index;
}

[[gnu::noinline]] void stack_sample(std::size_t size) {
    if (stack_fd < 0) return;
    const auto previous = active;
    active = 0;
    void *frames[32];
    const int depth = backtrace(frames, 32);
    unsigned indices[32];
    std::uintptr_t offsets[32];
    for (int i = 2; i < depth; ++i) {
        const auto pc = reinterpret_cast<std::uintptr_t>(frames[i]) - 1;
        indices[i] = stack_module(pc);
        offsets[i] = indices[i] < 256 && modules[indices[i]].resolved
            ? pc - modules[indices[i]].base : 0;
    }
    char row[2048];
    int n = std::snprintf(row, sizeof(row), "A %zu", size);
    if (n <= 0 || n >= static_cast<int>(sizeof(row))) std::abort();
    std::size_t pos = n;
    for (int i = 2; i < depth; ++i) {
        n = indices[i] < 256 && modules[indices[i]].resolved
            ? std::snprintf(row + pos, sizeof(row) - pos, " %u:%" PRIxPTR, indices[i], offsets[i])
            : std::snprintf(row + pos, sizeof(row) - pos, " U");
        if (n <= 0 || static_cast<std::size_t>(n) >= sizeof(row) - pos) std::abort();
        pos += n;
    }
    row[pos++] = '\n';
    stack_write(row, pos);
    active = previous;
}

void stack_begin(const char *cut) {
    stack_open();
    if (stack_fd < 0) return;
    // First use may load libgcc. New DSOs do not invalidate cached ranges.
    // Unloads can recycle an address, so refuse attribution across one.
    const auto previous = active;
    active = 0;
    void *warm[1];
    backtrace(warm, 1);
    const auto generation = unloads();
    active = previous;
    if (generation != loader_unloads) {
        if (stack_depth) std::abort();
        for (unsigned i = 0; i < module_count; ++i) modules[i].range_count = 0;
    }
    loader_unloads = generation;
    ++stack_depth;
    char row[64];
    const int n = std::snprintf(row, sizeof(row), "B %s\n", cut);
    if (n <= 0 || n >= static_cast<int>(sizeof(row))) std::abort();
    stack_write(row, n);
}

void stack_end(Count delta) {
    if (stack_fd < 0) return;
    if (!stack_depth || unloads() != loader_unloads) {
        std::fputs("allocation trace cannot attribute frames across a DSO unload\n", stderr);
        std::abort();
    }
    --stack_depth;
    char row[80];
    const int n = std::snprintf(row, sizeof(row), "E %" PRIu64 " %" PRIu64 "\n",
                                delta.requests, delta.bytes);
    if (n <= 0 || n >= static_cast<int>(sizeof(row))) std::abort();
    stack_write(row, n);
}

void *next(const char *symbol) {
    auto *result = dlsym(RTLD_NEXT, symbol);
    if (!result) std::abort();
    return result;
}
std::uint64_t cpu() {
    timespec now;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &now)) std::abort();
    return static_cast<std::uint64_t>(now.tv_sec) * 1000000000 + now.tv_nsec;
}
void record(const char *cut, Count delta, std::uint64_t cpu_ns) {
    const auto *path = std::getenv("RELMOOR_FIXTURE_ALLOC_TRACE");
    if (!path) return;
    const int fd = open(path, O_WRONLY | O_APPEND | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) std::abort();
    char row[160];
    const int n = std::snprintf(row, sizeof(row), "%d\t%s\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
                                getpid(), cut, delta.requests, delta.bytes, cpu_ns);
    if (n <= 0 || n >= static_cast<int>(sizeof(row)) || write(fd, row, n) != n) std::abort();
    close(fd);
}
}

void *operator new(std::size_t size) {
    using New = void *(*)(std::size_t);
    static const auto original = reinterpret_cast<New>(next("_Znwm"));
    if (active) { ++count.requests; count.bytes += size; stack_sample(size); }
    return original(size);
}
void *operator new[](std::size_t size) {
    using New = void *(*)(std::size_t);
    static const auto original = reinterpret_cast<New>(next("_Znam"));
    if (!active) return original(size);
    ++count.requests;
    count.bytes += size;
    stack_sample(size);
    // libstdc++ new[] may delegate to new. Count the caller's request once.
    struct Suspend {
        unsigned previous = active;
        Suspend() { active = 0; }
        ~Suspend() { active = previous; }
    } suspend;
    return original(size);
}

void *operator new(std::size_t size, std::align_val_t align) {
    using New = void *(*)(std::size_t, std::align_val_t);
    static const auto original = reinterpret_cast<New>(next("_ZnwmSt11align_val_t"));
    if (active) { ++count.requests; count.bytes += size; stack_sample(size); }
    return original(size, align);
}

void *operator new[](std::size_t size, std::align_val_t align) {
    using New = void *(*)(std::size_t, std::align_val_t);
    static const auto original = reinterpret_cast<New>(next("_ZnamSt11align_val_t"));
    if (!active) return original(size, align);
    ++count.requests;
    count.bytes += size;
    stack_sample(size);
    struct Suspend {
        unsigned previous = active;
        Suspend() { active = 0; }
        ~Suspend() { active = previous; }
    } suspend;
    return original(size, align);
}

// Route nothrow requests through the counted throwing overloads exactly once.
void *operator new(std::size_t size, const std::nothrow_t &) noexcept {
    try { return ::operator new(size); } catch (...) { return nullptr; }
}
void *operator new[](std::size_t size, const std::nothrow_t &) noexcept {
    try { return ::operator new[](size); } catch (...) { return nullptr; }
}
void *operator new(std::size_t size, std::align_val_t align, const std::nothrow_t &) noexcept {
    try { return ::operator new(size, align); } catch (...) { return nullptr; }
}
void *operator new[](std::size_t size, std::align_val_t align, const std::nothrow_t &) noexcept {
    try { return ::operator new[](size, align); } catch (...) { return nullptr; }
}

extern "C" void native_count_snapshot(std::uint64_t *requests, std::uint64_t *bytes) {
    *requests = count.requests;
    *bytes = count.bytes;
}

extern "C" int harness_worker_step(HarnessRuntime *owner, bool *ready, long *wait_ms, char *error, std::size_t size) {
    static const auto step = reinterpret_cast<decltype(&harness_worker_step)>(next("harness_worker_step"));
    if (!std::getenv("RELMOOR_FIXTURE_ALLOC_TRACE")) return step(owner, ready, wait_ms, error, size);
    if (const auto *start = std::getenv("RELMOOR_FIXTURE_ALLOC_START"); start && access(start, F_OK) != 0) {
        if (errno != ENOENT) std::abort();
        return step(owner, ready, wait_ms, error, size);
    }
    stack_begin("whole-turn");
    const auto before = count;
    const auto start = cpu();
    ++active;
    const int result = step(owner, ready, wait_ms, error, size);
    --active;
    stack_end({count.requests - before.requests, count.bytes - before.bytes});
    record("whole-turn", {count.requests - before.requests, count.bytes - before.bytes}, cpu() - start);
    return result;
}

namespace {
using Main = int (*)(int, char **, char **);
Main fixture_main;
int measure_main(int argc, char **argv, char **env) {
    stack_begin("standalone");
    const auto before = count;
    const auto start = cpu();
    ++active;
    const int result = fixture_main(argc, argv, env);
    --active;
    stack_end({count.requests - before.requests, count.bytes - before.bytes});
    record("standalone", {count.requests - before.requests, count.bytes - before.bytes}, cpu() - start);
    return result;
}
}

extern "C" int __libc_start_main(Main main, int argc, char **argv, void (*init)(), void (*fini)(),
                                  void (*rtld_fini)(), void *stack_end) {
    static const auto start = reinterpret_cast<decltype(&__libc_start_main)>(next("__libc_start_main"));
    if (std::getenv("RELMOOR_STANDALONE_ALLOCATIONS")) {
        fixture_main = main;
        main = measure_main;
    }
    return start(main, argc, argv, init, fini, rtld_fini, stack_end);
}
