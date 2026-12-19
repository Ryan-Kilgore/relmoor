#include "pg/credential.h"
#pragma once

#include "session/authority.hpp"
#include "runtime/endpoint.hpp"
#include "wire/lanes.hpp"
#include "pg/session.h"

#include <cstring>
#include <optional>
#include <span>
#include <stdexcept>
#include <string_view>
#include <type_traits>

namespace harness::wire {
// Process-local ABI shared only by workers of the same preloaded module.
// Never accept these structures from the wire; queue decoders copy headers
// before accessing fields, since byte-ring payloads need not be aligned.
enum class WorkKind : std::uint8_t {
    connect, command, runner, tool_credit, tool_closed, watch_credit, unwatch,
    reply, tool_reply, dispatch, reconcile, done_tool_credit, summary, end_watch, end_attachment,
    infer, cancel, completed, provider_command, provider_reply,
    cursor_ack_reply, session_command_reply,
};

// Job::command is followed by [opcode][16-byte request ID][request child].
// Job::runner is followed by one unframed runner-lane body; runner_terminal
// duplicates the terminal subtype in the fixed header for queue lookahead.
using RunnerBody = RunnerToolOpcode;
// Job::dispatch is followed by HarnessSplitDispatch and the ToolDispatch child.
// Replay holds the DurableEvent child. Preview holds its compact private fields
// (form, BE16 call/action lengths, call ID, action, text); the descriptor
// carries execution and epoch.
// Fixed-width local mailbox header. Only the operation codecs know the slot
// layout. Keep its size and representation stable for lane credit accounting.
class Job {
public:
    Job() = default;
    WorkKind kind() const noexcept { return tag; }
    static Job connected() { return Job(WorkKind::connect); }
    static Job command(unsigned slot, std::uint64_t incarnation, std::uint64_t sent)
    { return Job(WorkKind::command, slot, incarnation, sent); }
    static Job reply(unsigned slot = 0, std::uint64_t incarnation = 0, bool replayed = false)
    {
        Job job(WorkKind::reply, slot, incarnation);
        job.first = replayed;
        return job;
    }
    static Job cursor_ack_reply() { return Job(WorkKind::cursor_ack_reply); }
    static Job session_command_reply(unsigned slot, std::uint64_t incarnation, bool replayed)
    {
        Job job(WorkKind::session_command_reply, slot, incarnation);
        job.first = replayed;
        return job;
    }
    static Job end_attachment(unsigned slot, std::uint64_t incarnation)
    { return Job(WorkKind::end_attachment, slot, incarnation); }
    static Job run(const Attempt &a, bool terminal) { return Job(WorkKind::runner, a, terminal); }
    bool runner_terminal() const { return first; }
    static Job tool_closed(const Attempt &a, bool undelivered)
    { return Job(WorkKind::tool_closed, a, undelivered); }
    static Job tool_reply(const Attempt &a, bool complete)
    {
        return Job(WorkKind::tool_reply, a, complete);
    }
    static Job dispatch(const Attempt &a, bool cancel) { return Job(WorkKind::dispatch, a, cancel); }
    static Job reconcile(const Attempt &a, bool cancel) { return Job(WorkKind::reconcile, a, cancel); }
    static Job cancel_tool(const Attempt &a) { return Job(WorkKind::cancel, a); }
    static Job infer(std::uint64_t execution, unsigned epoch) { return Job(WorkKind::infer, epoch, 0, execution); }
    static Job cancel_inference(std::uint64_t execution, unsigned epoch)
    { return Job(WorkKind::cancel, epoch, 0, execution); }
    static Job tool_credit(unsigned count) { return Job(WorkKind::tool_credit, count); }
    static Job release_credit(unsigned count) { return Job(WorkKind::done_tool_credit, count); }
    static Job watch_credit(const Id &id) { return Job(WorkKind::watch_credit, id); }
    static Job unwatch(const Id &id) { return Job(WorkKind::unwatch, id); }
    static Job summary(const Id &id) { return Job(WorkKind::summary, id); }
    static Job end_watch(const Id &id) { return Job(WorkKind::end_watch, id); }

    unsigned attachment_slot() const { return small; }
    std::uint64_t incarnation() const { return scope; }
    std::uint64_t sent_cursor() const { return large; }
    std::uint64_t execution() const { return large; }
    unsigned epoch() const { return small; }
    unsigned credits() const { return small ? small : 1; }
    bool replayed_open() const { return first; }
    bool undelivered() const { return first; }
    bool completed() const { return first; }
    bool cancel_requested() const { return first; }
    const Attempt &attempt() const { return address; }
    const Id &watch() const { return watch_id; }

private:
    explicit Job(WorkKind k, unsigned n = 0, std::uint64_t i = 0, std::uint64_t seq = 0)
        : tag(k), small(n), large(seq), scope(i) {}
    Job(WorkKind k, const Attempt &a, bool b = false) : tag(k), first(b), address(a) {}
    Job(WorkKind k, const Id &id) : tag(k), watch_id(id) {}

    WorkKind tag{};
    bool first = false;
    unsigned small = 0;
    std::uint64_t large = 0, scope = 0;
    Id watch_id{};
    Attempt address{};
};

// Each lane charges this many bytes before admitting the payload.
static_assert(std::is_trivially_copyable_v<Job> && std::is_standard_layout_v<Job>);
static_assert(sizeof(Job) == 104, "Worker header changed the IPC credit charge");

// START carries Job::infer, the begin intent, metadata through the maximum
// slice end, and intent.input_size input bytes. Job::cancel_inference stands alone.
// RESULT mailbox: output + display + FinalMetadata. Route sequence is execution.
// No function_call blobs repeat output. Credential jobs use empty bytes for a
// lookup and a HarnessCredential for a versioned CAS. Reply header precedes
// material only for successful loads; no secrets in ordinary worker messages.
struct FinalMetadata {
    std::uint32_t epoch;
    std::uint32_t failure_kind;
    bool openai_compatible;
    bool has_calls;
    bool forwarded;
    HarnessUsage usage;
    std::uint32_t model_size, detail_size;
    char model[HARNESS_MODEL_BYTES];
    char detail[HARNESS_EVENT_DETAIL_BYTES];
};
struct CredentialReplyHeader {
    std::uint64_t version;
    int status;
};
struct CredentialReply {
    CredentialReplyHeader header;
    HarnessCredential material;
};
static_assert(offsetof(CredentialReply, material) == sizeof(CredentialReplyHeader));
static_assert(sizeof(CredentialReply) <= HARNESS_SPLIT_CREDENTIAL_MAX);

inline HarnessSplitRoute association(HarnessSplitRoute route) noexcept
{
    route.slot = 0;
    route.slot_generation = 0;
    route.sequence = 0;
    std::memset(route.attachment, 0, sizeof(route.attachment));
    return route;
}

template<class T>
HarnessSplitPart header(const T &value) noexcept
{
    static_assert(std::is_trivially_copyable_v<T>);
    return {&value, sizeof(value)};
}

template<class T>
T take_header(HarnessSplitPart &part)
{
    static_assert(std::is_trivially_copyable_v<T>);
    if (part.size < sizeof(T)) throw std::runtime_error("Truncated RELMOOR worker message");
    T out;
    std::memcpy(&out, part.data, sizeof(out));
    part.data = static_cast<const char *>(part.data) + sizeof(out);
    part.size -= sizeof(out);
    return out;
}

inline std::string_view body_view(HarnessSplitPart part) noexcept
{
    return {static_cast<const char *>(part.data), part.size};
}

inline int send(HarnessSplitLane lane, const HarnessSplitRoute &route, const Job &job, bool priority = false)
{
    const auto part = header(job);
    return harness_split_send(lane, &route, &part, 1, priority);
}

template<class M>
std::optional<std::string_view> encode(const M &message, std::span<char> scratch)
{
    const auto size = message.ByteSizeLong();
    if (size > max_body || size > scratch.size() ||
        !message.SerializeToArray(scratch.data(), static_cast<int>(size))) return {};
    return std::string_view(scratch.data(), size);
}

template<class M>
int send(HarnessSplitLane lane, const HarnessSplitRoute &route, const Job &job, const M &message,
         std::span<char> scratch, bool priority = false)
{
    const auto encoded = encode(message, scratch);
    if (!encoded) return HARNESS_SPLIT_ERROR;
    const HarnessSplitPart parts[] = {header(job), {encoded->data(), encoded->size()}};
    return harness_split_send(lane, &route, parts, 2, priority);
}
template<class... Args>
int send_ingress(unsigned worker, const HarnessSplitRoute &route, const Job &job, Args&&... args)
{
    return on_worker(worker, [&] { return send(HARNESS_SPLIT_INGRESS, route, job, std::forward<Args>(args)...); });
}
} // namespace harness::wire
