#include "runtime/io_actor_state.hpp"

namespace harness::wire {
using namespace io_actor_detail;

IoActor::State::State(Reactor &loop, const HarnessIdentityLimits &limits, std::uint64_t capabilities, PgBumpResource &arena)
    : reactor(loop), io(loop, limits, callbacks(this), capabilities, arena),
      peer_memory(arena, "harness I/O peers"),
      peers(&arena),
      worker_count(static_cast<unsigned>(harness_split_worker_count())),
      attachments(static_cast<std::size_t>(worker_count) * HARNESS_SPLIT_ATTACHMENTS, &arena),
      provider_memory(arena, "harness provider"),
      preview_scratch(arena.buffer<char>(HARNESS_SPLIT_PREVIEW_MAX)),
      dispatch_message(arena, "harness I/O protobuf tool dispatch"),
      scratch(arena.buffer<char>(max_body))
{
    peers.reserve(limits.active_associations);
    for (unsigned i = 0; i < limits.active_associations; ++i) peers.emplace_back(peer_memory);
}

bool IoActor::State::worker_online(unsigned w) const noexcept
{
    if (w >= worker_count || !workers[w].ready || !workers[w].generation) return false;
    return harness_split_io_live(w, workers[w].generation);
}

IoActor::State::~State()
{
    ready = false;
    stop_provider();
}

bool IoActor::State::tick(std::span<const WorkerState> states, MonoTime clock)
{
    now = clock;
    flush_retry = 0;
    const auto flushed = harness_pg_primary_flush_lsn();
    // PostgreSQL fixes the channel count at postmaster start. Slot identities
    // and borrowed replay buffers depend on this storage for the actor lifetime.
    if (states.empty() || states.size() != worker_count || states.size() > workers.size()) invalid_ipc();
    const auto gen = states[0].generation;
    if (gen != generation) {
        ready = false;
        stop_provider();
        WorkerCall::check();
        provider_memory.reset();
        io.retire_generation();
        const auto peer_count = peers.size();
        peers.clear();
        peer_memory.reset();
        for (std::size_t i = 0; i < peer_count; ++i) peers.emplace_back(peer_memory);
        generation = gen;
        sequence = credential_token = 0;
        for (auto &e : attachments) e = {};
    }
    for (unsigned w = 0; w < worker_count; ++w) {
        if (states[w].generation != workers[w].generation) {
            for (auto &inf : inferences) {
                if (!inf || inf->address.worker != w) continue;
                const auto execution = inf->address.execution;
                const bool pending = !inf->result;
                inf.reset();
                if (pending && provider) provider->cancel(execution);
            }
            for (auto &p : peers) if (p.native && p.worker == w) io.close_peer(p.native);
            for (auto &e : attachments) if (e.route.slot && e.worker == w) e = {};
            workers[w].generation = states[w].generation;
            replay_work[w] = {};
        }
        workers[w].ready = states[w].ready;
    }
    ready = states[0].ready;
    bool more = false;
    const auto first_peer = peer_cursor;
    if (!peers.empty()) peer_cursor = (peer_cursor + 1) % peers.size();
    if (online()) {
        if (!provider) open_provider();
        for (unsigned w = 0; w < worker_count; ++w) {
            if (!worker_online(w)) continue;
            more |= drain_dispatch(w, flushed);
            more |= drain_control(w, flushed);
            more |= drain_start(w, flushed);
            if (w == 0) more |= service_credentials();
        }
        for (std::size_t i = 0; i < peers.size(); ++i) {
            auto &p = peers[(first_peer + i) % peers.size()];
            if (p.native) more |= flush_peer(p);
        }
    }
    more |= io.pump(now, generation, online());
    WorkerCall::check();
    if (!online()) {
        return more;
    }
    for (std::size_t i = 0; i < peers.size(); ++i) {
        auto &p = peers[(first_peer + i) % peers.size()];
        if (p.native) more |= service_streams(p);
    }
    more |= replay(flushed);
    more |= provider->progress(now);
    // HTTP callbacks run after the control flush and can leave curl idle.
    more |= std::exchange(provider_output, false);
    more |= flush_results();
    provider->arm();
    if (const char *fault = provider->fault()) throw std::runtime_error(fault);
    return more;
}

std::optional<MonoTime> IoActor::State::expiry() const noexcept
{
    constexpr auto never = std::numeric_limits<MonoTime>::max();
    auto when = io.expiry().value_or(never);
    if (flush_retry) when = std::min(when, flush_retry);
    if (ready && provider) when = std::min(when, provider->expiry().value_or(never));
    if (ready) for (const auto &p : peers) if (p.native && p.tool_retry) when = std::min(when, p.tool_retry);
    return when == never ? std::nullopt : std::optional{when};
}
IoActor::IoActor(Reactor &reactor, const HarnessIdentityLimits &limits, std::uint64_t capabilities, MemoryContextData *parent)
    : arena_("harness I/O actor", parent),
      state_(arena_.make<State>(reactor, limits, capabilities, arena_)) {}

IoActor::~IoActor() = default;

bool IoActor::listen(std::string_view address, std::uint16_t port, const char *cert, const char *key, std::string &error)
{
    return state_->io.listen(address, port, cert, key, error);
}

void IoActor::complete(const Reactor::Completion &completion)
{
    state_->io.complete(completion);
    if (state_->provider) state_->provider->complete_io(completion);
}

bool IoActor::tick(std::span<const WorkerState> workers, MonoTime now)
{
    return state_->tick(workers, now);
}
std::optional<MonoTime> IoActor::expiry() const noexcept { return state_->expiry(); }

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
void IoActor::memory(HarnessWorkerMemory &out) const noexcept
{
    out.io_peer_retained = state_->peer_memory.retained_bytes() + state_->io.peer_retained_bytes();
    out.io_provider_retained = state_->provider_memory.retained_bytes();
    out.io_quic_retained = state_->io.quic_retained_bytes();
}
#endif

} // namespace harness::wire
