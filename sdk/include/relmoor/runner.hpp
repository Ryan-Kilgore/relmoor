#pragma once

#include "harness.pb.h"
#include "relmoor/types.hpp"
#include <openssl/types.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string_view>

namespace relmoor {

// The caller supplies the provisioned identity and its separately provisioned
// Ed25519 evidence key. Pairing keys are not evidence keys.
struct RunnerIdentity {
    Id owner, workspace, binding, runner, observer;
    std::uint64_t binding_version, runner_incarnation, observer_key_version;

    bool operator==(const RunnerIdentity &) const = default;
};

// Only construct from a verified ToolRecord (dispatch) or ToolReady
// (reconciliation). The dispatch pointer is borrowed for the call.
struct RunnerOffer {
    Attempt address;
    ToolMode mode;
    const relmoor::wire::ToolDispatch *dispatch = nullptr;
};

struct RunnerIntent {
    Attempt address;
    RunnerIdentity identity;
    Primitive primitive; // action borrows storage
    Digest arguments_sha256;
    std::optional<Digest> snapshot_sha256;
};

struct RunnerInvocation {
    RunnerIntent intent;
    std::string_view arguments_json; // original octets, no reserialization
};

struct RunnerApproval {
    void *context;
    // Before granting, resolve the installed handler by exact action/version,
    // enforce its argument schema and local workspace/snapshot/effect policy,
    // and require any user approval for this exact invocation. No effects here.
    // The invocation and its views are borrowed only for this callback.
    bool (*allows)(void *, const RunnerInvocation &) noexcept;
};

struct RunnerChunk {
    std::uint32_t sequence;
    relmoor::wire::Channel channel;
    std::span<const std::uint8_t> bytes; // arbitrary bytes, not text
};

struct RunnerDisposition {
    relmoor::wire::Outcome outcome;
    std::optional<std::int32_t> exit_code;
    std::optional<std::uint32_t> signal;
    bool truncated = false;
    std::string_view detail; // borrowed for the complete() call
};

struct SavedRunnerResult {
    RunnerIntent intent;
    std::span<const RunnerChunk> chunks;
    relmoor::wire::ToolCompletion completion;
};

enum class RunnerInsert { inserted, exact, conflict, unavailable };
enum class RunnerResult {
    ready,        // operation succeeded as documented below
    duplicate,    // a durable, exact intent already exists; no new effect permit
    rejected,     // local handler/policy refused the invocation
    invalid,      // malformed/misaddressed notice or invalid local input
    unresolved,   // unknown effect, missing/incomplete evidence or ACK mismatch
    unavailable,  // journal or crypto failed; no outbound evidence or new effect
};

// Caller-owned, crash-durable journal. No callback may retain input views or
// execute an external effect. Callbacks do not reenter Runner/RunnerReply.
// Isolate journals by the provisioned authority (including the trusted server).
struct RunnerJournal {
    void *context;

    // Atomically insert by session/execution/operation/attempt/generation and
    // treat a changed nonce or other immutable grant field as a conflict,
    // not another insert. Only the first confirmed durable insert returns
    // inserted, including across concurrent processes and restart. An uncertain
    // commit, torn store, or lost journal cannot be treated as a fresh empty
    // store. Retain intents across lost replies.
    RunnerInsert (*persist_intent)(void *, const RunnerInvocation &) noexcept;

    // Atomically publish an immutable result against the exact durable intent.
    // Persist the original ordered chunk bytes and all completion fields,
    // including presence bits, digest, proof and the original request ID.
    // Return true only after commit is confirmed. Never overwrite a result.
    bool (*persist_result)(void *, const RunnerIntent &, std::span<const RunnerChunk>,
                           const relmoor::wire::ToolCompletion &) noexcept;

    // Return only an integrity-checked, fully committed result, or null on
    // missing, interrupted or unreadable evidence. This includes integrity of
    // the request ID, which is not part of the wire's signed statement. The
    // result and all its views remain immutable until the matching release.
    // Pin a snapshot, not a write transaction, across TX backpressure.
    const SavedRunnerResult *(*pin_result)(void *, const Attempt &) noexcept;
    void (*release_result)(void *, const SavedRunnerResult *) noexcept;

    // Optional. Atomically record an ACK only for an exact saved result by
    // attempt, identity AND completion request ID; accept an exact retry.
    // An ACK is not permission to erase deduplication state or resubmit work.
    bool (*mark_settled)(void *, const RunnerIdentity &, const Attempt &,
                         const Id &) noexcept = nullptr;
};

class Runner;

// One caller-owned slot per live job; not persisted or transferable. Dropping
// or abandoning a permit produces no evidence and makes no claim about effects.
class RunnerPermit {
public:
    RunnerPermit() = default;
    RunnerPermit(const RunnerPermit &) = delete;
    RunnerPermit &operator=(const RunnerPermit &) = delete;

    // Match a cancel notice against the live job; the caller must fence and
    // drain its handler. Cancel itself is not proof of any disposition.
    [[nodiscard]] bool matches(const Attempt &) const noexcept;
    void abandon() noexcept { runner_ = nullptr; }

private:
    friend class Runner;
    const Runner *runner_ = nullptr;
    RunnerIntent intent_{};
    std::array<char, max_action> action_{};
    std::size_t chunk_limit_ = 0, frame_limit_ = 0;
};

// One outgoing batch per stream. From complete(): all chunk views and bytes
// must remain immutable until reset/destruction. From reconcile(): owns a
// journal pin until reset/destruction. Runner and journal context outlive pins.
class RunnerReply {
public:
    RunnerReply() = default;
    ~RunnerReply();
    RunnerReply(const RunnerReply &) = delete;
    RunnerReply &operator=(const RunnerReply &) = delete;

    void reset() noexcept;
    [[nodiscard]] std::size_t size() const noexcept;
    // Index 0 is the receipt, then the contiguous chunks, then completion.
    // Send FIN with the last index. Advance only when the pump accepts a record.
    // Start at 1 only if you already sent the receipt on this SAME stream.
    // Chunks are borrowed until reset/destruction. Null for receipt, completion
    // and out-of-range indices. Send with Backend::send_tool_chunk.
    [[nodiscard]] const RunnerChunk *chunk(std::size_t index) const noexcept;
    // Only receipt or completion. False leaves record empty.
    [[nodiscard]] bool make_record(std::size_t index, relmoor::wire::RunnerToolRecord &record) const;

private:
    friend class Runner;
    const RunnerJournal *journal_ = nullptr;
    const SavedRunnerResult *pin_ = nullptr;
    std::span<const RunnerChunk> chunks_;
    relmoor::wire::ToolCompletion live_completion_;
    const relmoor::wire::ToolCompletion *completion_ = nullptr;
};

// Owner-thread boundary, independent of the transport and effect execution.
// The caller owns the evidence key and journal context for the Runner lifetime.
class Runner {
public:
    static constexpr std::size_t max_output_bytes = max_chunk;
    static constexpr std::size_t max_output_chunks = 2048; // v2 server storage ceiling

    Runner(RunnerIdentity, EVP_PKEY &observer_key, RunnerJournal) noexcept;
    Runner(const Runner &) = delete;
    Runner &operator=(const Runner &) = delete;

    // Ready is the only result that permits sending a fresh receipt or starting
    // a local effect. The permit slot must be inactive. Welcome must be the
    // authenticated identity of the live association that delivered the notice.
    [[nodiscard]] RunnerResult begin(const relmoor::wire::Welcome &, const RunnerOffer &,
                                     RunnerApproval, RunnerPermit &) const noexcept;

    // Only for an original live permit after an independently established,
    // fenced/drained observation. DECLINED attests deliberate nonexecution;
    // AMBIGUOUS retires the permit without producing a signed result. Use a
    // unique nonzero request_id per completion, not a stream or attempt ID.
    // On ready, reply exposes the just-committed evidence. A save attempt
    // consumes the permit even on uncertain commit; never repeat the effect.
    [[nodiscard]] RunnerResult complete(RunnerPermit &, std::span<const RunnerChunk>,
                                        RunnerDisposition, const Id &request_id,
                                        RunnerReply &) const;

    // Read-only. Never grants an effect permit, signs new evidence, or emits a
    // partial result. Missing/interrupted evidence stays unresolved. Supply
    // Welcome from the live authenticated association of this notice.
    [[nodiscard]] RunnerResult reconcile(const relmoor::wire::Welcome &, const RunnerOffer &,
                                         RunnerReply &) const noexcept;

    // Use only for the authenticated ToolSettled control, with its exact outer
    // request ID. A FIN, cancel, failure, or transport ACK cannot call this.
    [[nodiscard]] RunnerResult settled(const relmoor::wire::Welcome &, const Attempt &,
                                       const Id &request_id) const noexcept;

private:
    RunnerIdentity identity_;
    EVP_PKEY &key_;
    RunnerJournal journal_;
};

} // namespace relmoor
