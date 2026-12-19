#pragma once

#include "runtime/db_actor.hpp"

#include "runtime/db_delivery.hpp"
#include "runtime/link.hpp"
#include "pg/pg.h"
#include "pg/memory/protobuf.hpp"
#include "runtime/control_ingress.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <utility>
#include <variant>

namespace harness::wire {
inline constexpr unsigned ingress_turn = 32, batch_limit = 8, pump_turn = 4;
inline constexpr MonoTime retry_delay = 50'000'000, blocked_begin_delay = 250'000'000;

inline void check_ipc(int status)
{
    if (status == HARNESS_SPLIT_ERROR) throw std::runtime_error("Invalid RELMOOR DB IPC operation");
}

inline HarnessToolResult checked_tool(HarnessToolResult result)
{
    if (result == HARNESS_TOOL_UNUSABLE) throw std::runtime_error("Unusable RELMOOR tool catalog");
    return result;
}

struct DbActor::State {
    struct Parked {
        Attempt attempt;
        bool cancel_requested;
    };
    struct Peer {
        HarnessSplitRoute route{};
        PeerAuthority authority;
        unsigned credit = 0, release_credit = 0;
        std::size_t dispatch_wait = 0;
        bool tool_dirty = false, wrap = false;
        std::uint64_t after_execution = 0, scan_tool_change = 0;
        std::uint32_t after_ordinal = 0;
        MonoTime retry_tool = 0;
        std::array<Parked, HARNESS_TOOL_CANDIDATE_MAX> parked{};
        unsigned park_count = 0, park_head = 0;
    };
    struct Watch {
        explicit Watch(PgBumpResource &arena) : memory(arena, "harness summary watch"), projection(memory) {}

        HarnessSplitRoute route{};
        Id id{}, request{};
        PgAllocSetResource memory;
        SummaryWatch projection;
        bool started = false, dirty = true, in_flight = false, ending = false;
        std::optional<std::uint64_t> wait_credit;
        MonoTime retry_at = 0;
    };
    using WatchSlot = std::optional<Watch>;

    struct Ingress {
        HarnessSplitRoute route;
        Job job;
        HarnessSplitPart body;
        bool runner_prefix;
    };
    struct PendingReplies {
        struct Reply {
            HarnessSplitRoute route{};
            Job job{};
            std::optional<relmoor::wire::ControlReply> message;
            bool priority = true;
            std::variant<std::monostate, CursorAckReply, SessionCommandReply, ToolReply> native{};
        };

        void push(const HarnessSplitRoute &route, Job job, std::optional<relmoor::wire::ControlReply> message,
                  bool priority = true)
        {
            if (count == batch.size()) throw std::logic_error("Control reply batch exceeds ingress limit");
            batch[count++] = {association(route), job, std::move(message), priority};
        }

        void push_ack(const HarnessSplitRoute &route, CursorAckReply ack)
        {
            push(route, Job::cursor_ack_reply(), {});
            batch[count - 1].native = ack;
        }

        void push_session(const HarnessSplitRoute &route, Job job, const SessionCommandReply &session)
        {
            push(route, job, {});
            batch[count - 1].native = session;
        }

        void push_tool(const HarnessSplitRoute &route, Job job, const RunnerOutcome &tool)
        {
            push(route, job, {});
            if (tool.request) batch[count - 1].native = ToolReply{*tool.request, tool.result, job.attempt()};
        }

        Reply *head() noexcept { return at < count ? &batch[at] : nullptr; }
        void consume()
        {
            batch[at++] = {};
            wait_credit.reset();
            if (at == count) at = count = 0;
        }

        std::optional<std::uint64_t> wait_credit;
    private:
        std::array<Reply, batch_limit> batch{};
        unsigned at = 0, count = 0;
    };

    static_assert(std::has_single_bit(max_body));

    State(const HarnessIdentityLimits &limits, bool primary, PgBumpResource &storage)
        : arena(storage), db(arena),
          peers(std::min<unsigned>(limits.active_associations, HARNESS_SPLIT_ASSOCIATIONS), &arena),
          // Budget one maximum serialized row per attachment, rounded to a
          // power of two for the shared buddy slab. Larger pages can be reread.
          retained_replay(arena, max_body * std::bit_ceil(std::max(1u, std::min<unsigned>(
              limits.attachments, HARNESS_SPLIT_ATTACHMENTS)))),
          watches(std::span(watch_slots).first(std::min<unsigned>(limits.attachments, HARNESS_SPLIT_ATTACHMENTS))),
          dispatch(arena, limits.tool_exchanges), handoff(arena), publish_summaries(primary),
          scratch(arena.buffer<char>(max_body)), chunk_scratch(arena.buffer<char>(HARNESS_TOOL_OUTPUT_MAX)),
          control_messages(arena), runner_messages(arena),
          replay_messages(arena, "harness DB protobuf replay")
    {}

    PgBumpResource &arena;
    Database db;
    std::pmr::vector<Peer> peers;
    PgBuddyResource retained_replay;
    ReplayDelivery replay_delivery;
    std::array<WatchSlot, HARNESS_SPLIT_ATTACHMENTS> watch_slots{};
    std::span<WatchSlot> watches;
    ToolDispatch dispatch;
    InferenceHandoff handoff;
    PendingReplies replies;
    std::size_t watch_at = 0, tool_at = 0;
    std::uint64_t generation = 0, serial = 0, history = 0, tool_change = 0, ready_change = 0;
    MonoTime now = 0, retry_begin = 0, retry_result = 0;
    MonoTime runner_batch_deadline = 0;
    bool ready_work = true;
    std::uint64_t summary_queue_seen = 0, summary_publication_seen = 0;
    MonoTime publish_at = 0;
    const bool publish_summaries;
    bool recover_publications = true;
    std::optional<MonoTime> deadline;
    CredentialReply credential;
    std::span<char> scratch, chunk_scratch;
    ControlIngress control_messages;
    RunnerIngress runner_messages;
    ReplayMessages replay_messages;

    HarnessSplitRoute downlink(const HarnessSplitRoute &ref);
    HarnessSplitRoute execution_route(std::uint64_t execution) const noexcept;
    Peer *find_peer(const HarnessSplitRoute &route);
    BindingStatus authority(Peer &p, unsigned roles = 0);
    void reset(std::uint64_t next);
    void prune();
    bool connect(const Ingress &item);
    bool head(Ingress &out);
    static void consume_ingress();
    bool flush_replies();
    ReplayAttachment *attachment(const Ingress &item);
    static bool valid_ack(const Ingress &item, const relmoor::wire::CursorAck &ack, const ReplayAttachment &slot);
    unsigned acks(Peer &p, const Ingress &first, const Id &request, const relmoor::wire::CursorAck &ack, unsigned budget);
    std::span<WatchSlot>::iterator find_watch(const HarnessSplitRoute &route, const Id &id);
    relmoor::wire::ControlReply start_watch(Peer &p, const Id &request, const relmoor::wire::WatchSessions &cmd);
    void interrupt(const HarnessSessionReply &session);
    Inference *offer_begin(HarnessBeginBuffer &buffer);
    const relmoor::wire::ControlRequest &decode_control(HarnessSplitPart);
    unsigned command(Peer &p, const Ingress &item, unsigned budget);
    void remember_park(Peer &p, const Attempt &attempt, bool cancel_requested);
    void tool_reply(Peer &p, const Ingress &item, RunnerOutcome result);
    unsigned runner(Peer &p, const Ingress &item, unsigned budget);
    bool pump_ingress(bool combined);
    bool refresh_cancels();
    void history_wake();
    void ready_wake();
    void tool_wake();
    bool due(MonoTime time);
    bool pump_replay();
    struct SummaryEmit { State &self; Watch &watch; bool attempted = false; };
    static bool emit_summary(void *opaque, const relmoor::wire::SessionSummaryDelta &message);
    void pump_publications();
    bool pump_watches();
    void pump_cancels();
    void publish_grant(Peer &p, Tool &tool, const HarnessToolGrant &g, const HarnessSplitRoute &route,
                       HarnessSplitDispatch &permit, const HarnessDispatchRecord *record);
    void deliver(Peer &p, const HarnessToolCandidate &candidate);
    bool pump_tools();
    bool pump_credentials();
    int finish_result(const HarnessFinalResult &result, HarnessSessionOutcome &outcome);
    void retire_inference(Inference &inference);
    bool pump_result();
    bool pump_begin();
    bool tick(std::uint64_t next, MonoTime time, bool combined);
};
} // namespace harness::wire
