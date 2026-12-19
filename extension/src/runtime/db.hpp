#pragma once

#include "util/json.hpp"
#include "pg/memory/arena.hpp"
#include "runtime/record.hpp"

#include <array>
#include <memory>
#include <optional>
#include <unordered_set>
#include <vector>

namespace harness::wire {

struct Replay {
    HarnessReplayPage state{};
    // Materialize only records the actor attempts to enqueue. Database
    // owns the rows and payload until its next replay read.
    void record(relmoor::wire::DurableEvent &, std::size_t index) const;
    unsigned kind(std::size_t index) const;

private:
    friend class Database;
    std::span<const HarnessEventRow> rows_;
    std::span<const char> bytes_;
};

struct RunnerOutcome {
    HarnessToolResult result;
    std::optional<Id> request;
};

RunnerOutcome completion_outcome(const relmoor::wire::ToolCompletion *, HarnessToolResult);

struct SummaryWatch {
    explicit SummaryWatch(std::pmr::memory_resource &memory) : labels(&memory), visible(&memory) {}
    struct IdHash {
        std::size_t operator()(const Id &) const noexcept;
    };
    HarnessSessionFilter filter{};
    std::pmr::string labels;
    std::pmr::unordered_set<Id, IdHash> visible;

    bool init(const relmoor::wire::WatchSessions &);
};

// One instance on the leased DB endpoint. Methods own their transactions and
// return only native values; output is not published on a rolled-back command.
class Database {
public:
    explicit Database(PgBumpResource &);
    SessionCommandReply command(const HarnessBinding &, const relmoor::wire::ControlRequest &, const Id *escrow, HarnessBeginBuffer *);
    relmoor::wire::ControlReply list(const HarnessBinding &, const Id &, const relmoor::wire::ListSessions &);
    HarnessSessionOutcome ack(const HarnessBinding &, const Id &session, std::uint64_t sequence, std::uint64_t sent);
    Replay replay(const HarnessBinding &, const Id &session, std::uint64_t after);
    enum class WatchResult { idle, sent, blocked, retired };
    // A false emit result leaves the revision unchanged; call after transport
    // credit returns. Every binding and each page are checked in the DB.
    WatchResult watch(const HarnessBinding &, SummaryWatch &, bool (*emit)(void *, const relmoor::wire::SessionSummaryDelta &), void *);
    RunnerOutcome ingest(const HarnessBinding &, const Attempt &, bool receipt,
                         std::span<const HarnessToolChunk>, const relmoor::wire::ToolCompletion *, HarnessBeginBuffer *);

private:
    bool usable(int pg_status);
    HarnessToolResult fail_closed(HarnessToolResult);
    std::array<HarnessEventRow, HARNESS_REPLAY_ROWS> replay_rows_;
    std::span<char> replay_bytes_;
    std::span<char> summary_bytes_;
    json::Pool json_;
    std::pmr::string labels_;
};

CursorAckReply ack_reply(const Id &, HarnessSessionOutcome);
} // namespace harness::wire
