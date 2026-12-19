#pragma once

#include "runtime/io_actor.hpp"
#include "runtime/io_replay.hpp"

#include "provider/provider.hpp"
#include "provider/responses.hpp"
#include "runtime/io.hpp"
#include "runtime/link.hpp"
#include "runtime/endpoint.hpp"
#include "wire/lanes.hpp"

#include <algorithm>
#include <array>
#include <deque>
#include <list>
#include <limits>
#include <utility>
#include <variant>
#include <vector>

namespace harness::wire {
namespace io_actor_detail {
constexpr unsigned turn_limit = 64;
constexpr unsigned max_inferences = 8 * HARNESS_SPLIT_MAX_WORKERS;
constexpr unsigned max_pending_control = 64;
// One control window can be queued behind the already-native streams.
constexpr unsigned max_tracked_watches = max_pending_control + HARNESS_SPLIT_ATTACHMENTS;
constexpr unsigned max_deferred = 2 * max_pending_control + 2 * HARNESS_SPLIT_ATTACHMENTS +
                                  HARNESS_SPLIT_DISPATCHES;
constexpr MonoTime tool_retry_ns = 10'000'000;
constexpr MonoTime flush_retry_ns = 1'000'000;

inline HarnessSplitPart part(std::string_view s) noexcept { return {s.data(), s.size()}; }

[[noreturn]] inline void invalid_ipc()
{
    throw std::runtime_error("Invalid RELMOOR I/O worker message or capacity invariant");
}
} // namespace io_actor_detail

struct IoActor::State {
    struct Watch {
        Id id;
        std::optional<std::pmr::string> pending;
    };
    struct Tool {
        Attempt attempt;
        bool cancel_pending = false;
    };
    struct Peer {
        explicit Peer(std::pmr::memory_resource &memory) : watches(&memory), tools(&memory) {}
        std::uint64_t native = 0;
        HarnessSplitRoute route{};
        PeerAuthority authority{};
        std::optional<std::pmr::deque<Job>> notices;
        std::optional<std::pmr::list<DeferredReply>> deferred_replies;
        std::pmr::vector<Watch> watches;
        std::pmr::vector<Tool> tools;
        MonoTime tool_retry = 0;
        unsigned worker = 0;
        unsigned tool_credit = 0;
        bool close = false;

        bool notice_pending() const noexcept { return notices && !notices->empty(); }
    };
    struct ProviderAddress {
        std::uint64_t generation, execution;
        unsigned epoch, worker;
        bool operator==(const ProviderAddress &) const = default;
    };
    struct Inference {
        ProviderAddress address;
        Id session, owner, workspace;
        FinalMetadata meta{};
        struct Output {
            explicit Output(std::pmr::memory_resource &memory) : content(&memory), display(&memory) {}
            Output(std::pmr::string &&content, std::pmr::string &&display)
                : content(std::move(content)), display(std::move(display)) {}
            std::pmr::string content, display;
        };
        struct Delivery {
            unsigned worker;
            std::uint64_t generation;
            bool consumed = false;
        };
        std::optional<Output> result{};
        std::optional<Delivery> delivery{};
    };
    struct CredentialOp {
        HarnessSplitCredential key{};
        Provider::LoadDone load;
        Provider::UpdateDone update;
        OwnedCredential candidate;
        bool sent = false;
    };

    Reactor &reactor;
    Io io;
    PgAllocSetResource peer_memory;
    std::pmr::vector<Peer> peers;
    const unsigned worker_count;
    std::pmr::vector<ReplayEscrow> attachments;
    PgAllocSetResource provider_memory;
    std::array<std::optional<Inference>, io_actor_detail::max_inferences> inferences;
    std::array<CredentialOp, HARNESS_SPLIT_CREDENTIALS> credentials;
    HarnessCredential credential_scratch;
    std::optional<Provider> provider;
    std::span<char> preview_scratch;
    PgProtoScratch<relmoor::wire::ToolDispatch> dispatch_message;
    std::span<char> scratch;
    std::uint64_t generation = 0, association_high = 0, sequence = 0, credential_token = 0;
    std::size_t replay_cursor = 0, peer_cursor = 0, result_cursor = 0;
    unsigned result_worker = 0;
    MonoTime now = 0;
    struct ReplayWork {
        std::uint64_t replay_seen = 0, replay_scanned = 0, replay_lsn_gated = 0;
        bool replay_pending = false;
    };
    std::array<WorkerState, HARNESS_SPLIT_MAX_WORKERS> workers{};
    std::array<ReplayWork, HARNESS_SPLIT_MAX_WORKERS> replay_work{};
    MonoTime flush_retry = 0;
    bool ready = false, provider_output = false;

    State(Reactor &loop, const HarnessIdentityLimits &limits, std::uint64_t capabilities, PgBumpResource &arena);
    bool worker_online(unsigned w) const noexcept;
    unsigned pick_worker(std::uint64_t id) noexcept;
    ~State();
    static IoWork callbacks(State *self) noexcept;
    bool online() const noexcept { return ready && worker_online(0); }
    Peer *native_peer(std::uint64_t native) noexcept;
    Peer *routed_peer(unsigned worker, const HarnessSplitRoute &route) noexcept;
    BindingStatus callback_current(Peer &p, unsigned roles = 0) noexcept;
    BindingStatus current(Peer &p, unsigned roles = 0);
    bool room(std::uint64_t native, std::size_t bytes, bool) noexcept;
    HarnessSplitRoute next_route(HarnessSplitRoute route);
    bool connect(std::uint64_t native, const PeerAuthority &auth);
    void disconnect(std::uint64_t native, std::uint64_t gen) noexcept;
    ReplayEscrow *escrow(AttachmentAddress address) noexcept;
    std::optional<AttachmentAddress> attachment_scope(const Peer &p, const Job &job) const noexcept;
    ReplayEscrow *escrow(const HarnessSplitRoute &route, std::optional<AttachmentAddress> scope) noexcept;
    void detach(AttachmentAddress address) noexcept;
    void closed(AttachmentAddress address) noexcept;
    static Provider::Scope provider_scope(const HarnessBinding &b) noexcept;
    bool control(const ControlWork &cmd);
    void provider_reply(unsigned worker, const HarnessSplitRoute &route, relmoor::wire::ControlReply reply);
    bool runner(const ToolWork &cmd);
    void defer(Peer &p, const Job &job) noexcept;
    void tool_closed(std::uint64_t native, const Attempt &attempt, bool undelivered = false) noexcept;
    void unwatch(std::uint64_t native, const Id &watch) noexcept;
    void defer_reply(Peer &p, DeferredReply reply);
    void finish_tool(Peer &p, const Attempt &attempt, bool complete);
    bool publish_reply(Peer &p, DeferredReply &r);
    void publish_or_defer(Peer &p, DeferredReply reply);
    bool flush_peer(Peer &p);
    void deliver_control(unsigned w, const HarnessSplitView &view);
    bool drain_control(unsigned w, std::uint64_t flushed);
    bool dispatch_scope(const Peer &p, const relmoor::wire::ToolDispatch &d) const noexcept;
    void dispatch(unsigned w, const HarnessSplitView &view);
    bool drain_dispatch(unsigned w, std::uint64_t flushed);
    bool service_streams(Peer &p);
    bool durable(std::uint64_t commit_lsn, std::uint64_t flushed) noexcept;
    bool replay(std::uint64_t flushed);
    void preview(ProviderAddress address, const Provider::PreviewDelta &delta);
    std::optional<Inference> *inference(ProviderAddress address) noexcept;
    void finish(ProviderAddress address, Provider::Result result);
    bool flush_results();
    void start(unsigned w, const HarnessSplitView &view);
    bool drain_start(unsigned w, std::uint64_t flushed);
    void credential(Provider::Scope scope, OwnedCredential value, std::uint64_t version,
                    Provider::LoadDone load, Provider::UpdateDone update);
    bool service_credentials();
    void stop_provider();
    void open_provider();
    bool tick(std::span<const WorkerState> states, MonoTime clock);
    std::optional<MonoTime> expiry() const noexcept;
};

} // namespace harness::wire
