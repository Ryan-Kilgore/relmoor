#pragma once

#include "time.hpp"
#include "pg/identity.h"
#include "pg/memory/arena.hpp"

#include <memory>
#include <optional>

#include "pg/worker.h"

namespace harness::wire {

// Called by the leased DB worker after recovery, identity publication and IPC
// pairing. All PostgreSQL transactions are owned by the C entry points.
class DbActor {
public:
    DbActor(const HarnessIdentityLimits &, bool primary, MemoryContextData *);
    ~DbActor();
    DbActor(const DbActor &) = delete;
    DbActor &operator=(const DbActor &) = delete;

    bool tick(std::uint64_t generation, MonoTime now, bool combined);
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
