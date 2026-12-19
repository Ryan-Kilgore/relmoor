#include "relmoor/runner.hpp"
#include "wire/proof.hpp"
#include "runner_size.hpp"

#include <openssl/evp.h>

#include <algorithm>
#include <cstring>

namespace relmoor {
namespace {
namespace w = harness::wire;
namespace v = relmoor::wire;

constexpr std::uint32_t runner_role = 2;
constexpr std::size_t max_arguments = 262'144;

template <std::size_t N>
std::string_view bytes(const std::array<std::uint8_t, N> &value) noexcept
{
    return {reinterpret_cast<const char *>(value.data()), value.size()};
}

template <std::size_t N>
bool read_bytes(std::string_view data, std::array<std::uint8_t, N> &out) noexcept
{
    if (data.size() != N) return false;
    std::memcpy(out.data(), data.data(), N);
    return true;
}

bool valid_attempt(const w::Attempt &ref) noexcept
{
    return w::valid_id(ref.execution) && w::valid_id(ref.operation) &&
           w::valid_id(ref.attempt) && w::valid_id(ref.generation);
}

bool valid_request(std::string_view id) noexcept
{
    return id.size() == w::Id{}.size() && id.find_first_not_of('\0') != id.npos;
}

bool matches_welcome(const RunnerIdentity &id, const v::Welcome &welcome) noexcept
{
    return (welcome.roles() & runner_role) && welcome.roles() <= 3 &&
           w::valid_id(id.binding_version) && w::valid_id(id.runner_incarnation) &&
           w::valid_id(id.observer_key_version) && welcome.binding_version() == id.binding_version &&
           welcome.runner_incarnation() == id.runner_incarnation &&
           welcome.observer_key_version() == id.observer_key_version &&
           welcome.owner_id() == bytes(id.owner) && welcome.workspace_id() == bytes(id.workspace) &&
           welcome.binding_id() == bytes(id.binding) && welcome.runner_id() == bytes(id.runner) &&
           welcome.observer_id() == bytes(id.observer) && welcome.has_limits() &&
           welcome.limits().max_frame_bytes() && welcome.limits().max_frame_bytes() <= w::max_body &&
           welcome.limits().max_chunk_bytes() <= w::max_chunk &&
           welcome.primitives_size() <= static_cast<int>(w::max_primitives);
}

bool matches_dispatch(const RunnerIdentity &id, const v::ToolDispatch &dispatch) noexcept
{
    return dispatch.owner_id() == bytes(id.owner) && dispatch.workspace_id() == bytes(id.workspace) &&
           dispatch.runner_binding_id() == bytes(id.binding) &&
           dispatch.runner_binding_version() == id.binding_version &&
           dispatch.runner_id() == bytes(id.runner) && dispatch.runner_incarnation() == id.runner_incarnation &&
           dispatch.observer_id() == bytes(id.observer) && dispatch.observer_key_version() == id.observer_key_version;
}

bool external(const v::Primitive &value) noexcept
{
    return value.routing_class() == v::EXTERNAL_RUNNER || value.routing_class() == v::ROUTING_CLASS_UNSPECIFIED;
}

bool advertised(const v::Welcome &welcome, w::Primitive value) noexcept
{
    return std::ranges::any_of(welcome.primitives(), [&](const auto &primitive) {
        return external(primitive) && primitive.action() == value.action && primitive.version() == value.version;
    });
}

RunnerResult hash_chunks(std::span<const RunnerChunk> chunks, std::size_t limit, w::Digest &out) noexcept
{
    if (chunks.size() > Runner::max_output_chunks) return RunnerResult::invalid;
    w::ChunkHasher hash;
    for (const auto &chunk : chunks) {
        // The shared hasher checks contiguity, channel, nonempty bytes, and the
        // 128 KiB aggregate. The peer can also negotiate a lower per-record cap.
        if (chunk.bytes.size() > limit || !hash.add(chunk.sequence, chunk.channel, chunk.bytes))
            return RunnerResult::invalid;
    }
    return hash.finish(out) ? RunnerResult::ready : RunnerResult::unavailable;
}

std::span<const std::uint8_t> statement(const RunnerIntent &intent, const w::Digest &digest,
                                        const RunnerDisposition &d, std::size_t chunks, w::Statement &storage) noexcept
{
    const auto &id = intent.identity;
    const w::Join join{
        .address = intent.address,
        .owner = id.owner, .workspace = id.workspace, .runner_binding = id.binding,
        .runner = id.runner, .observer = id.observer,
        .binding_version = id.binding_version, .runner_incarnation = id.runner_incarnation,
        .observer_key_version = id.observer_key_version,
        .primitive = intent.primitive,
        .arguments = intent.arguments_sha256, .chunk = digest,
        .snapshot = intent.snapshot_sha256 ? &*intent.snapshot_sha256 : nullptr,
        .disposition = {static_cast<std::uint32_t>(d.outcome), static_cast<std::uint32_t>(chunks),
                        d.exit_code, d.signal, d.truncated, d.detail},
    };
    const auto encoded = w::join_statement(join, storage);
    return encoded.empty() || d.detail.find('\0') != d.detail.npos ? std::span<const std::uint8_t>{} : encoded;
}

bool valid_saved(EVP_PKEY &key, const v::Welcome &welcome, const SavedRunnerResult &saved) noexcept
{
    const auto &completion = saved.completion;
    if (!valid_request(completion.request_id()) || !completion.has_disposition() ||
        !completion.has_signature() || !completion.has_chunk_sha256() ||
        !advertised(welcome, saved.intent.primitive)) return false;
    const auto &d = completion.disposition();
    if (d.final_sequence() != saved.chunks.size()) return false;
    w::Signature signature;
    if (!read_bytes(completion.signature(), signature) || completion.chunk_sha256().size() != w::Digest{}.size())
        return false;
    const auto &limits = welcome.limits();
    if (detail::typed_runner_size(completion.ByteSizeLong()) > limits.max_frame_bytes()) return false;
    w::Digest digest;
    if (hash_chunks(saved.chunks, detail::runner_chunk_limit(limits.max_chunk_bytes(), limits.max_frame_bytes()),
                    digest) != RunnerResult::ready || bytes(digest) != completion.chunk_sha256()) return false;
    const RunnerDisposition disposition{
        d.outcome(), d.has_exit_code() ? std::optional{d.exit_code()} : std::nullopt,
        d.has_signal() ? std::optional{d.signal()} : std::nullopt, d.truncated(), d.detail(),
    };
    w::Statement storage;
    return w::verify(key, statement(saved.intent, digest, disposition, saved.chunks.size(), storage), signature);
}
} // namespace

Runner::Runner(RunnerIdentity identity, EVP_PKEY &observer_key, RunnerJournal journal) noexcept
    : identity_(identity), key_(observer_key), journal_(journal) {}

bool RunnerPermit::matches(const w::Attempt &ref) const noexcept
{
    return runner_ && intent_.address == ref;
}

RunnerReply::~RunnerReply() { reset(); }

void RunnerReply::reset() noexcept
{
    if (pin_) journal_->release_result(journal_->context, pin_);
    journal_ = nullptr;
    pin_ = nullptr;
    chunks_ = {};
    live_completion_.Clear();
    completion_ = nullptr;
}

std::size_t RunnerReply::size() const noexcept { return completion_ ? chunks_.size() + 2 : 0; }

const RunnerChunk *RunnerReply::chunk(std::size_t index) const noexcept
{
    return index && index <= chunks_.size() ? &chunks_[index - 1] : nullptr;
}

bool RunnerReply::make_record(std::size_t index, v::RunnerToolRecord &record) const
{
    record.Clear();
    if (index >= size() || chunk(index)) return false;
    if (!index) record.mutable_receipt();
    else record.mutable_completion()->CopyFrom(*completion_);
    return true;
}

RunnerResult Runner::begin(const v::Welcome &welcome, const RunnerOffer &offer,
                           RunnerApproval approval, RunnerPermit &permit) const noexcept
{
    if (permit.runner_ || offer.mode != w::ToolMode::dispatch || !offer.dispatch ||
        !valid_attempt(offer.address) || !matches_welcome(identity_, welcome)) return RunnerResult::invalid;
    const auto &dispatch = *offer.dispatch;
    if (!matches_dispatch(identity_, dispatch) || !dispatch.has_primitive() || !external(dispatch.primitive()))
        return RunnerResult::invalid;
    const w::Primitive primitive{dispatch.primitive().action(), dispatch.primitive().version()};
    const std::string_view args = dispatch.arguments_json();
    if (!primitive.version || primitive.action.empty() || primitive.action.size() > w::max_action ||
        !std::ranges::all_of(primitive.action, [](unsigned char c) { return c && c < 128; }) ||
        !advertised(welcome, primitive) || args.empty() || args.size() > max_arguments ||
        args.find('\0') != args.npos || dispatch.arguments_sha256().size() != w::Digest{}.size() ||
        (dispatch.has_snapshot_sha256() && dispatch.snapshot_sha256().size() != w::Digest{}.size()))
        return RunnerResult::invalid;
    if (!approval.allows || !journal_.persist_intent || !journal_.persist_result || !journal_.pin_result ||
        !journal_.release_result || !EVP_PKEY_is_a(&key_, "ED25519")) return RunnerResult::unavailable;

    RunnerInvocation invocation{{offer.address, identity_, primitive, {}, {}}, args};
    auto &digest = invocation.intent.arguments_sha256;
    std::size_t digest_size = 0;
    if (EVP_Q_digest(nullptr, "SHA256", nullptr, args.data(), args.size(), digest.data(), &digest_size) != 1 ||
        digest_size != digest.size()) return RunnerResult::unavailable;
    if (bytes(digest) != dispatch.arguments_sha256()) return RunnerResult::invalid;
    if (dispatch.has_snapshot_sha256()) {
        auto &snapshot = invocation.intent.snapshot_sha256.emplace();
        std::memcpy(snapshot.data(), dispatch.snapshot_sha256().data(), snapshot.size());
    }
    if (!approval.allows(approval.context, invocation)) return RunnerResult::rejected;
    switch (journal_.persist_intent(journal_.context, invocation)) {
    case RunnerInsert::exact: return RunnerResult::duplicate;
    case RunnerInsert::conflict: return RunnerResult::invalid;
    case RunnerInsert::unavailable: return RunnerResult::unavailable;
    case RunnerInsert::inserted: break;
    default: return RunnerResult::unavailable;
    }

    permit.intent_ = invocation.intent;
    std::memcpy(permit.action_.data(), primitive.action.data(), primitive.action.size());
    permit.intent_.primitive.action = {permit.action_.data(), primitive.action.size()};
    permit.chunk_limit_ = detail::runner_chunk_limit(welcome.limits().max_chunk_bytes(),
                                                     welcome.limits().max_frame_bytes());
    permit.frame_limit_ = welcome.limits().max_frame_bytes();
    permit.runner_ = this;
    return RunnerResult::ready;
}

RunnerResult Runner::complete(RunnerPermit &permit, std::span<const RunnerChunk> chunks,
                              RunnerDisposition disposition, const w::Id &request_id, RunnerReply &reply) const
{
    reply.reset();
    if (permit.runner_ != this) return RunnerResult::invalid;
    if (disposition.outcome == v::AMBIGUOUS) {
        permit.abandon();
        return RunnerResult::unresolved;
    }
    if (!valid_request(bytes(request_id))) return RunnerResult::invalid;
    w::Digest digest;
    if (const auto rc = hash_chunks(chunks, permit.chunk_limit_, digest); rc != RunnerResult::ready) return rc;
    w::Statement storage;
    const auto encoded = statement(permit.intent_, digest, disposition, chunks.size(), storage);
    if (encoded.empty()) return RunnerResult::invalid;
    w::Signature signature;
    if (!w::sign(key_, encoded, signature)) return RunnerResult::unavailable;

    auto &saved = reply.live_completion_;
    saved.set_request_id(request_id.data(), request_id.size());
    auto &d = *saved.mutable_disposition();
    d.set_outcome(disposition.outcome);
    d.set_final_sequence(static_cast<std::uint32_t>(chunks.size()));
    if (disposition.exit_code) d.set_exit_code(*disposition.exit_code);
    if (disposition.signal) d.set_signal(*disposition.signal);
    d.set_truncated(disposition.truncated);
    if (!disposition.detail.empty()) d.set_detail(disposition.detail.data(), disposition.detail.size());
    saved.set_chunk_sha256(digest.data(), digest.size());
    saved.set_signature(signature.data(), signature.size());

    if (detail::typed_runner_size(saved.ByteSizeLong()) > permit.frame_limit_) {
        reply.reset();
        return RunnerResult::invalid;
    }
    reply.chunks_ = chunks;
    reply.completion_ = &saved;
    permit.abandon();
    if (!journal_.persist_result(journal_.context, permit.intent_, chunks, saved)) {
        reply.reset();
        return RunnerResult::unavailable;
    }
    return RunnerResult::ready;
}

RunnerResult Runner::reconcile(const v::Welcome &welcome, const RunnerOffer &offer, RunnerReply &reply) const noexcept
{
    reply.reset();
    if (offer.mode != w::ToolMode::reconcile || offer.dispatch || !valid_attempt(offer.address) ||
        !matches_welcome(identity_, welcome)) return RunnerResult::invalid;
    if (!journal_.pin_result || !journal_.release_result) return RunnerResult::unavailable;
    const auto *saved = journal_.pin_result(journal_.context, offer.address);
    if (!saved) return RunnerResult::unresolved;
    if (saved->intent.address != offer.address || saved->intent.identity != identity_ ||
        !valid_saved(key_, welcome, *saved)) {
        journal_.release_result(journal_.context, saved);
        return RunnerResult::unresolved;
    }
    reply.journal_ = &journal_;
    reply.pin_ = saved;
    reply.chunks_ = saved->chunks;
    reply.completion_ = &saved->completion;
    return RunnerResult::ready;
}

RunnerResult Runner::settled(const v::Welcome &welcome, const w::Attempt &ref, const w::Id &request_id) const noexcept
{
    if (!matches_welcome(identity_, welcome) || !valid_attempt(ref) || !valid_request(bytes(request_id)))
        return RunnerResult::invalid;
    if (!journal_.mark_settled) return RunnerResult::unavailable;
    return journal_.mark_settled(journal_.context, identity_, ref, request_id) ?
        RunnerResult::ready : RunnerResult::unresolved;
}

} // namespace relmoor
