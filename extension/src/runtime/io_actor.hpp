#pragma once

#include "reactor.hpp"
#include "pg/identity.h"
#include "pg/memory/arena.hpp"

#include <memory>
#include <span>
#include <string>
#include <string_view>

#include "pg/worker.h"

namespace harness::wire {

struct WorkerState {
    std::uint64_t generation = 0;
    bool ready = false;
};

// Runs only on the reactor owner, with the I/O endpoint selected and no
// PostgreSQL transaction open. The supervisor owns reactor reap/flush/wait.
class IoActor {
public:
    IoActor(Reactor &, const HarnessIdentityLimits &, std::uint64_t capabilities, MemoryContextData *);
    ~IoActor();
    IoActor(const IoActor &) = delete;
    IoActor &operator=(const IoActor &) = delete;

    bool listen(std::string_view, std::uint16_t, const char *cert, const char *key, std::string &error);
    void complete(const Reactor::Completion &);
    bool tick(std::span<const WorkerState> workers, MonoTime now);
    std::optional<MonoTime> expiry() const noexcept;
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
    void memory(HarnessWorkerMemory &) const noexcept;
#endif

private:
    struct State;
    PgBumpResource arena_;
    ArenaPtr<State> state_;
};

} // namespace harness::wire
