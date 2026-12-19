#include "pg/worker.h"

#include "quic/transport.hpp"
#include "wire/lanes.hpp"
#include "runtime/db_actor.hpp"
#include "runtime/io_actor.hpp"
#include "runtime/endpoint.hpp"
#include "pg/identity.h"
#include "pg/session.h"
#include "pg/channel.h"
#include "pg/pg.h"

#include <algorithm>
#include <cstdio>
#include <limits>
#include <memory>
#include <optional>
#include <stdexcept>

using namespace harness;
using namespace harness::wire;

namespace {
constexpr MonoTime ms = 1'000'000;
constexpr MonoTime forever = std::numeric_limits<MonoTime>::max();
constexpr MonoTime idle_catalog_retry = 500 * ms;
constexpr MonoTime dirty_verifier_retry = 25 * ms;

void check_status(int status)
{
    if (status == HARNESS_SPLIT_ERROR) throw std::runtime_error("Invalid RELMOOR IPC endpoint state");
    if (status == HARNESS_SPLIT_GONE) throw std::runtime_error("RELMOOR IPC peer retired; recovering the lease");
}

long wait_ms(MonoTime now, MonoTime deadline)
{
    if (deadline == forever) return -1;
    if (deadline <= now) return 0;
    const auto remaining = deadline - now;
    return static_cast<long>(std::min<MonoTime>((remaining - 1) / ms + 1, std::numeric_limits<int>::max()));
}
} // namespace

struct HarnessRuntime {
    explicit HarnessRuntime(const HarnessWorkerOptions &opts) : options(opts) {}
    ~HarnessRuntime()
    {
        if (db_generation && options.worker_index == 0) {
            harness_identity_db_offline(db_generation);
        }
        if (options.io) harness_identity_io_offline();
    }

    HarnessWorkerOptions options;
    PgBumpResource arena{"harness worker"};
    PgProcessResource reactor_memory;
    Reactor reactor;
    std::optional<DbActor> database;
    std::optional<IoActor> endpoint;
    std::uint64_t db_generation = 0;
    std::uint64_t identity_generation = 0;
    bool published = false;
    bool bound = false;
    MonoTime catalog_retry = 0;

    void db_turn(MonoTime now, MonoTime &deadline)
    {
        harness_split_select(HARNESS_SPLIT_DB);
        std::uint64_t generation = 0;
        bool attached = false;
        const auto status = harness_split_sync(&generation, &attached);
        check_status(status);
        if (!generation) return;
        if (!db_generation) {
            if (now < catalog_retry) { deadline = std::min(deadline, catalog_retry); return; }
            if (options.worker_index == 0) {
                bool acquired = false;
                const auto lease = harness_session_lease(&acquired);
                if (lease == HARNESS_PG_UNUSABLE || lease == HARNESS_PG_CORRUPT)
                    throw std::runtime_error("RELMOOR catalog cannot enter the worker lease");
                if (!acquired || lease != HARNESS_PG_COMMITTED) {
                    catalog_retry = now + idle_catalog_retry;
                    deadline = std::min(deadline, catalog_retry);
                    return;
                }
                if (harness_recover_inference(options.worker_index, generation) != HARNESS_PG_COMMITTED)
                    throw std::runtime_error("RELMOOR inference recovery did not commit");
                db_generation = generation;
                harness_identity_db_online(generation);
            } else {
                const auto id_gen = harness_split_identity_gen();
                if (!id_gen) {
                    catalog_retry = now + dirty_verifier_retry;
                    deadline = std::min(deadline, catalog_retry);
                    return;
                }
                identity_generation = id_gen;
                bool ok = false;
                const auto st = harness_session_verify_worker(&ok);
                if (st == HARNESS_PG_UNUSABLE || st == HARNESS_PG_CORRUPT)
                    throw std::runtime_error("RELMOOR catalog cannot verify secondary DB worker");
                if (!ok || st != HARNESS_PG_COMMITTED) {
                    catalog_retry = now + idle_catalog_retry;
                    deadline = std::min(deadline, catalog_retry);
                    return;
                }
                if (harness_recover_inference(options.worker_index, generation) != HARNESS_PG_COMMITTED)
                    throw std::runtime_error("RELMOOR secondary inference recovery did not commit");
                db_generation = generation;
            }
        }
        if (generation != db_generation) throw std::runtime_error("RELMOOR lease generation changed in place");
        if (options.worker_index == 0) {
            if (harness_identity_needs_refresh(generation) && !harness_identity_refresh(generation)) {
                if (harness_identity_recovery_failed()) throw std::runtime_error("RELMOOR verifier refresh cannot recover");
                deadline = std::min(deadline, now + dirty_verifier_retry);
                return;
            }
        }
        if (options.worker_index && harness_split_identity_gen() != identity_generation)
            throw std::runtime_error("Primary DB worker changed during secondary recovery");
        if (!published) {
            if (!harness_split_ready(options.worker_index ? identity_generation : generation)) throw std::runtime_error("RELMOOR I/O endpoint changed before lease publication");
            published = true;
        }
        if (!attached) return;
        if (database->tick(generation, now, options.io)) deadline = std::min(deadline, now);
        if (const auto expiry = database->expiry()) deadline = std::min(deadline, *expiry);
    }

    void io_turn(MonoTime &deadline, bool &listening)
    {
        const unsigned n_workers = static_cast<unsigned>(std::clamp<int>(options.db_workers, 1, HARNESS_SPLIT_MAX_WORKERS));
        std::array<WorkerState, HARNESS_SPLIT_MAX_WORKERS> workers{};
        harness_split_select(HARNESS_SPLIT_IO);
        for (unsigned w = 0; w < n_workers; ++w) {
            auto &state = workers[w];
            const auto status = on_worker(w, harness_split_sync, &state.generation, &state.ready);
            check_status(status);
        }
        if (workers[0].ready && !bound) {
            std::string error;
            if (!endpoint->listen(options.bind_address, static_cast<std::uint16_t>(options.port),
                                  options.tls_cert, options.tls_key, error)) throw std::runtime_error(error);
            bound = listening = true;
        }
        bool more = reactor.reap(&*endpoint, [](void *ctx, const Reactor::Completion &completion) {
            static_cast<IoActor *>(ctx)->complete(completion);
        });
        // Receive completions call ngtcp2 with their own monotonic timestamp.
        // The following transport pump must not run with an earlier sample.
        const auto now = monotonic_now();
        WorkerCall::check();
        more |= endpoint->tick(std::span(workers).first(n_workers), now);
        WorkerCall::check();
        more |= reactor.flush();
        if (reactor.failure()) throw std::runtime_error(reactor.failed_operation());
        if (more) deadline = std::min(deadline, now);
        if (const auto expiry = endpoint->expiry()) deadline = std::min(deadline, *expiry);
    }
};

namespace {
// PostgreSQL runs one harness runtime per background worker process.
std::optional<HarnessRuntime> worker_runtime;
}

extern "C" HarnessRuntime *harness_worker_create(const HarnessWorkerOptions *options, char *error, std::size_t capacity)
{
    WorkerCall call(error, capacity);
    if (worker_runtime) {
        WorkerCall::fail("RELMOOR worker runtime already exists");
        return nullptr;
    }
    try {
        // This process owns the worker. Implicit PMR allocations are bugs.
        std::pmr::set_default_resource(std::pmr::null_memory_resource());
        auto *runtime = &worker_runtime.emplace(*options);
        HarnessIdentityLimits limits;
        harness_identity_limits(&limits);
        if (options->database) runtime->database.emplace(limits, options->worker_index == 0, runtime->arena.context());
        if (options->io) {
            if (options->quic_idle_timeout_ms > 0)
                quic_set_idle_timeout_ms(static_cast<unsigned>(options->quic_idle_timeout_ms));
            if (runtime->reactor.initialize(runtime->reactor_memory) != 0) throw std::runtime_error(runtime->reactor.failed_operation());
            runtime->endpoint.emplace(runtime->reactor, limits, cap_datagram, runtime->arena.context());
            harness_identity_io_online();
        }
        WorkerCall::check();
        return runtime;
    } catch (const std::exception &e) {
        WorkerCall::fail(e.what());
        worker_runtime.reset();
        return nullptr;
    } catch (...) {
        WorkerCall::fail("Unknown worker initialization error");
        worker_runtime.reset();
        return nullptr;
    }
}

extern "C" void harness_worker_destroy(HarnessRuntime *runtime, char *error, std::size_t capacity)
{
    if (!runtime) return;
    WorkerCall call(error, capacity);
    if (worker_runtime && runtime == &*worker_runtime) worker_runtime.reset();
}
extern "C" int harness_worker_event_fd(const HarnessRuntime *runtime) { return runtime->reactor.event_fd(); }

extern "C" int harness_worker_step(HarnessRuntime *runtime, bool *listening, long *wait,
                                   char *error, std::size_t capacity)
{
    WorkerCall call(error, capacity);
    try {
        *listening = false;
        auto deadline = forever;
        if (runtime->database) runtime->db_turn(monotonic_now(), deadline);
        WorkerCall::check();
        if (runtime->endpoint) runtime->io_turn(deadline, *listening);
        WorkerCall::check();
        *wait = wait_ms(monotonic_now(), deadline);
        return 0;
    } catch (const std::exception &e) {
        WorkerCall::fail(e.what());
        return -1;
    } catch (...) {
        WorkerCall::fail("Unknown worker step error");
        return -1;
    }
}

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
extern "C" void harness_worker_memory(const HarnessRuntime *runtime, HarnessWorkerMemory *out)
{
    *out = {};
    if (runtime->database) runtime->database->memory(*out);
    if (runtime->endpoint) runtime->endpoint->memory(*out);
}
#endif
