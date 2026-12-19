#include "wire/validation.hpp"
#include "runtime/db.hpp"
#include "pg/pg.h"

#include <algorithm>
#include <array>
#include <stdexcept>

namespace harness::wire {
namespace {
// Leave priority capacity in the control lane and the QUIC control reserve.
constexpr std::size_t list_bytes = 384 * 1024;
constexpr std::size_t summary_row_bytes = HARNESS_LABEL_JSON_BYTES + HARNESS_MODEL_BYTES + 256;
constexpr std::size_t replay_bytes = max_body + (HARNESS_REPLAY_ROWS - 1) * 16384;
constexpr std::size_t max_watch_members = 65536;

relmoor::wire::ControlReply addressed(const Id &id)
{
    relmoor::wire::ControlReply res;
    res.set_request_id(id.data(), id.size());
    return res;
}

relmoor::wire::Failure::Kind kind(HarnessSessionOutcome o)
{
    switch (o) {
    case HARNESS_SESSION_INVALID: return relmoor::wire::Failure::INVALID;
    case HARNESS_SESSION_FORBIDDEN: return relmoor::wire::Failure::FORBIDDEN;
    case HARNESS_SESSION_UNAUTHENTICATED: return relmoor::wire::Failure::UNAUTHENTICATED;
    case HARNESS_SESSION_CONFLICT: case HARNESS_SESSION_STALE: return relmoor::wire::Failure::CONFLICT;
    default: return relmoor::wire::Failure::UNAVAILABLE;
    }
}
} // namespace

std::size_t SummaryWatch::IdHash::operator()(const Id &id) const noexcept
{
    return std::hash<std::string_view>{}({reinterpret_cast<const char *>(id.data()), id.size()});
}

bool SummaryWatch::init(const relmoor::wire::WatchSessions &request)
{
    return session_filter(request, filter, labels);
}

Database::Database(PgBumpResource &arena)
    : replay_bytes_(arena.buffer<char>(replay_bytes)),
      summary_bytes_(arena.buffer<char>(HARNESS_SUMMARY_ROWS * summary_row_bytes)), json_(arena), labels_(&arena)
{
    labels_.reserve(HARNESS_LABEL_JSON_BYTES);
}

bool Database::usable(int status)
{
    if (status == HARNESS_PG_UNUSABLE || status == HARNESS_PG_CORRUPT)
        throw std::runtime_error("RELMOOR catalog or transaction state is unusable");
    return status == HARNESS_PG_COMMITTED;
}

HarnessToolResult Database::fail_closed(HarnessToolResult result)
{
    if (result == HARNESS_TOOL_UNUSABLE)
        throw std::runtime_error("RELMOOR tool transaction state is unusable");
    return result;
}

SessionCommandReply Database::command(const HarnessBinding &binding, const relmoor::wire::ControlRequest &request,
                                   const Id *escrow, HarnessBeginBuffer *begin)
{
    const auto id = *parse_id(request.request_id()); // Already validated on ingress.
    SessionCommandReply out{.request = id, .attachment = escrow ? *escrow : Id{}};
    HarnessSessionCommand cmd;
    if (!session_command(request, cmd, labels_, replay_bytes_.first(max_body)) ||
        ((cmd.kind == HARNESS_SESSION_ATTACH || cmd.attach) != !!escrow))
        out.error = SessionCommandReply::Error::invalid;
    else {
        out.command = cmd.kind;
        if (!usable(harness_session_command(&binding, &cmd, &out.row, begin)))
            out.error = SessionCommandReply::Error::interrupted;
    }
    return out;
}

relmoor::wire::ControlReply Database::list(const HarnessBinding &binding, const Id &id, const relmoor::wire::ListSessions &request)
{
    HarnessSessionFilter filter{};
    if (!session_filter(request, filter, labels_))
        return failure(id, relmoor::wire::Failure::INVALID, "Invalid session list filter or page token.");
    const std::size_t page_cap = HARNESS_SUMMARY_ROWS;
    const auto limit = request.page_size() ? std::min<std::size_t>(request.page_size(), page_cap) : page_cap;
    std::array<HarnessSessionSummary, HARNESS_SUMMARY_ROWS> rows;
    HarnessSessionPage page;
    if (!usable(harness_session_summaries(&binding, &filter, false, limit, rows.data(),
                                          summary_bytes_.data(), summary_bytes_.size(), &page)))
        return failure(id, relmoor::wire::Failure::UNAVAILABLE, "Session list read was interrupted.");
    if (page.outcome != HARNESS_SESSION_OK)
        return failure(id, kind(page.outcome), "Session list is not available to this binding.");
    auto out = addressed(id);
    auto *list = out.mutable_session_list();
    std::size_t bytes = 128, i = 0;
    for (; i < page.count; ++i) {
        auto item = session_summary(rows[i], {summary_bytes_.data(), page.used}, json_);
        if (!item) throw std::runtime_error("RELMOOR session summary exceeds its catalog bounds");
        const auto cost = item->ByteSizeLong() + 8;
        if (cost > list_bytes - bytes) break;
        bytes += cost;
        *list->add_sessions() = std::move(*item);
    }
    if (i && (page.more || i != page.count)) list->set_next_page_token(page_token(copy_id(rows[i - 1].session)));
    return out;
}

HarnessSessionOutcome Database::ack(const HarnessBinding &binding, const Id &id,
                                      std::uint64_t sequence, std::uint64_t sent)
{
    HarnessSessionOutcome out;
    return usable(harness_session_ack(&binding, id.data(), sequence, sent, &out)) ? out : HARNESS_SESSION_UNAVAILABLE;
}

CursorAckReply ack_reply(const Id &id, HarnessSessionOutcome result)
{
    return {id, result == HARNESS_SESSION_OK ? relmoor::wire::Failure::KIND_UNSPECIFIED : kind(result)};
}

unsigned Replay::kind(std::size_t index) const
{
    if (index >= rows_.size() || rows_[index].kind < HARNESS_EVENT_USER ||
        rows_[index].kind > HARNESS_EVENT_TOOL_OBSERVATION)
        throw std::runtime_error("Invalid RELMOOR replay record kind");
    return rows_[index].kind;
}

void Replay::record(relmoor::wire::DurableEvent &out, std::size_t index) const
{
    if (index >= rows_.size()) throw std::out_of_range("RELMOOR replay record index");
    if (!session_event(out, rows_[index], bytes_))
        throw std::runtime_error("RELMOOR committed replay record is not frameable");
}

Replay Database::replay(const HarnessBinding &binding, const Id &id, std::uint64_t after)
{
    Replay out;
    if (!usable(harness_session_replay(&binding, id.data(), after, replay_rows_.size(), replay_rows_.data(),
                                        replay_bytes_.data(), replay_bytes_.size(), &out.state))) {
        out.state.page.outcome = HARNESS_SESSION_UNAVAILABLE;
        return out;
    }
    out.rows_ = {replay_rows_.data(), out.state.page.count};
    out.bytes_ = replay_bytes_.first(out.state.page.used);
    return out;
}

Database::WatchResult Database::watch(const HarnessBinding &binding, SummaryWatch &watch,
    bool (*emit)(void *, const relmoor::wire::SessionSummaryDelta &), void *context)
{
    std::array<HarnessSessionSummary, HARNESS_SUMMARY_ROWS> rows;
    HarnessSessionPage page;
    auto filter = watch.filter;
    filter.labels_json = {watch.labels.data(), watch.labels.size()};
    if (!usable(harness_session_summaries(&binding, &filter, true, rows.size(), rows.data(),
                                          summary_bytes_.data(), summary_bytes_.size(), &page)))
        return WatchResult::blocked;
    if (page.outcome != HARNESS_SESSION_OK) return WatchResult::retired;
    for (std::size_t i = 0; i < page.count; ++i) {
        const auto &row = rows[i];
        const auto id = copy_id(row.session);
        if (row.matches) {
            if (watch.visible.size() >= max_watch_members && !watch.visible.contains(id)) return WatchResult::retired;
            auto item = session_summary(row, {summary_bytes_.data(), page.used}, json_);
            if (!item) throw std::runtime_error("RELMOOR watch summary exceeds its catalog bounds");
            relmoor::wire::SessionSummaryDelta delta;
            *delta.mutable_summary() = std::move(*item);
            if (!emit(context, delta)) return WatchResult::blocked;
            watch.visible.insert(id);
        } else if (const auto seen = watch.visible.find(id); seen != watch.visible.end()) {
            relmoor::wire::SessionSummaryDelta delta;
            delta.mutable_summary()->set_session_id(id.data(), id.size());
            delta.set_removed(true);
            if (!emit(context, delta)) return WatchResult::blocked;
            watch.visible.erase(seen);
        }
        watch.filter.after_revision = row.revision;
    }
    watch.filter.after_revision = page.next_revision;
    return page.more || page.count ? WatchResult::sent : WatchResult::idle;
}

RunnerOutcome completion_outcome(const relmoor::wire::ToolCompletion *comp, HarnessToolResult status)
{
    if (!comp || !validation::expects_settlement(*comp)) return {status, {}};
    const auto correlation = parse_id(comp->request_id());
    if (!correlation) throw std::runtime_error("Missing validated runner correlation in IPC");
    return {status, correlation};
}

RunnerOutcome Database::ingest(const HarnessBinding &binding, const Attempt &ref, bool receipt,
                                 std::span<const HarnessToolChunk> batch, const relmoor::wire::ToolCompletion *comp,
                                 HarnessBeginBuffer *begin)
{
    const auto address = tool_address(ref);
    std::optional<HarnessToolCompletion> parsed;
    if (comp) {
        parsed = tool_completion(*comp);
        if (!parsed) return completion_outcome(comp, HARNESS_TOOL_INVALID);
    }
    const auto status = fail_closed(harness_tool_ingest(&binding, &address, receipt,
        batch.empty() ? nullptr : batch.data(), batch.size(), parsed ? &*parsed : nullptr, begin));
    return completion_outcome(comp, status);
}
} // namespace harness::wire
