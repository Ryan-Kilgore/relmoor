#include "runtime/record.hpp"

#include "util/json.hpp"

#include <google/protobuf/io/zero_copy_stream_impl_lite.h>
#include <openssl/evp.h>

#include <algorithm>
#include <cstring>

namespace harness::wire {
static_assert(static_cast<int>(HARNESS_PHASE_UNSPECIFIED) == static_cast<int>(relmoor::wire::ExecutionStatus::PHASE_UNSPECIFIED));
static_assert(static_cast<int>(HARNESS_PHASE_ACCEPTED) == static_cast<int>(relmoor::wire::ExecutionStatus::ACCEPTED));
static_assert(static_cast<int>(HARNESS_PHASE_INFERENCING) == static_cast<int>(relmoor::wire::ExecutionStatus::INFERENCING));
static_assert(static_cast<int>(HARNESS_PHASE_AWAITING_RUNNER) == static_cast<int>(relmoor::wire::ExecutionStatus::AWAITING_RUNNER));
static_assert(static_cast<int>(HARNESS_PHASE_DISPATCHED) == static_cast<int>(relmoor::wire::ExecutionStatus::DISPATCHED));
static_assert(static_cast<int>(HARNESS_PHASE_RECONCILING) == static_cast<int>(relmoor::wire::ExecutionStatus::RECONCILING));
static_assert(static_cast<int>(HARNESS_PHASE_COMPLETED) == static_cast<int>(relmoor::wire::ExecutionStatus::COMPLETED));
static_assert(static_cast<int>(HARNESS_PHASE_FAILED) == static_cast<int>(relmoor::wire::ExecutionStatus::FAILED));
static_assert(static_cast<int>(HARNESS_PHASE_CANCELED) == static_cast<int>(relmoor::wire::ExecutionStatus::CANCELED));
static_assert(static_cast<int>(HARNESS_PHASE_CANCEL_REQUESTED) == static_cast<int>(relmoor::wire::ExecutionStatus::CANCEL_REQUESTED));
static_assert(static_cast<int>(HARNESS_PHASE_AMBIGUOUS) == static_cast<int>(relmoor::wire::ExecutionStatus::AMBIGUOUS));

namespace {
std::string_view slice(std::span<const char> payload, HarnessSessionSlice s) noexcept
{
    if (!s.size || s.offset > payload.size() || s.size > payload.size() - s.offset) return {};
    return {payload.data() + s.offset, s.size};
}

HarnessSessionBytes borrow(std::string_view s) noexcept { return {s.data(), s.size()}; }

bool copy_wire_id(std::string_view bytes, std::uint8_t (&out)[16], bool zero_allowed = false) noexcept
{
    const auto value = parse_id(bytes, zero_allowed);
    if (!value) return false;
    std::memcpy(out, value->data(), value->size());
    return true;
}

bool labels_json(const google::protobuf::Map<std::string, std::string> &labels, std::pmr::string &out)
{
    if (labels.size() > 64) return false;
    json::BasicWriter json(out, HARNESS_LABEL_JSON_BYTES);
    json.object();
    for (const auto &[key, value] : labels) {
        if (key.empty() || key.size() > 64 || value.size() > 256) return false;
        json.text(key, value);
    }
    json.end();
    return json.finish();
}

} // namespace

std::optional<Id> parse_id(std::string_view bytes, bool zero_allowed) noexcept
{
    if (bytes.size() != Id{}.size()) return {};
    Id out;
    std::memcpy(out.data(), bytes.data(), bytes.size());
    if (!zero_allowed && out == Id{}) return {};
    return out;
}

Id copy_id(const std::uint8_t (&from)[16]) noexcept
{
    Id out;
    std::memcpy(out.data(), from, out.size());
    return out;
}

std::optional<Digest> semantic_digest(const relmoor::wire::ControlRequest &request, std::span<char> scratch)
{
    const auto size = request.ByteSizeLong();
    if (!size || size > max_body || size > scratch.size()) return {};
    auto encoded = scratch.first(size);
    std::ranges::fill(encoded, '\0');
    google::protobuf::io::ArrayOutputStream output(encoded.data(), static_cast<int>(size));
    google::protobuf::io::CodedOutputStream stream(&output);
    stream.SetSerializationDeterministic(true); // Label maps hash by value, not arrival order.
    request.SerializeWithCachedSizes(&stream);
    if (stream.HadError() || static_cast<std::size_t>(stream.ByteCount()) != size) return {};
    Digest digest;
    unsigned bytes;
    if (EVP_Digest(encoded.data(), encoded.size(), digest.data(), &bytes, EVP_sha256(), nullptr) != 1 ||
        bytes != digest.size()) return {};
    return digest;
}

bool session_command(const relmoor::wire::ControlRequest &request, HarnessSessionCommand &out, std::pmr::string &labels, std::span<char> scratch)
{
    out = {};
    if (!copy_wire_id(request.request_id(), out.request_id)) return false;
    if (request.has_open_session()) {
        const auto &open = request.open_session();
        out.kind = HARNESS_SESSION_OPEN;
        out.attach = open.attach();
        out.model = borrow(open.model());
        if (open.model().size() > HARNESS_MODEL_BYTES || !labels_json(open.labels(), labels) ||
            (open.has_credential_id() && !copy_wire_id(open.credential_id(), out.credential_id)) ||
            (open.has_trace_id() && !copy_wire_id(open.trace_id(), out.trace_id, true))) return false;
        out.has_trace_id = open.has_trace_id();
        out.labels_json = borrow(labels);
    } else if (request.has_attach_session()) {
        const auto &attach = request.attach_session();
        out.kind = HARNESS_SESSION_ATTACH;
        out.after_sequence = attach.after_sequence();
        return out.after_sequence <= signed_max && copy_wire_id(attach.session_id(), out.session);
    } else if (request.has_prompt()) {
        const auto &prompt = request.prompt();
        out.kind = HARNESS_SESSION_PROMPT;
        out.prompt = borrow(prompt.text());
        if (!copy_wire_id(prompt.session_id(), out.session) || prompt.text().empty() ||
            prompt.text().size() > HARNESS_PROMPT_BYTES || !json::valid_utf8(prompt.text()) ||
            (!prompt.labels().empty() && !labels_json(prompt.labels(), labels)) ||
            (prompt.has_credential_id() && !copy_wire_id(prompt.credential_id(), out.credential_id)) ||
            (prompt.has_trace_id() && !copy_wire_id(prompt.trace_id(), out.trace_id, true))) return false;
        out.has_trace_id = prompt.has_trace_id();
        if (!prompt.labels().empty())
            out.labels_json = borrow(labels);
    } else if (request.has_interrupt()) {
        const auto &interrupt = request.interrupt();
        out.kind = HARNESS_SESSION_INTERRUPT;
        out.execution = interrupt.execution_id();
        if (!valid_id(out.execution) || !copy_wire_id(interrupt.session_id(), out.session)) return false;
    } else return false;
    const auto digest = semantic_digest(request, scratch);
    if (!digest) return false;
    std::memcpy(out.semantic_sha256, digest->data(), digest->size());
    return true;
}

relmoor::wire::ControlReply failure(const Id &request, relmoor::wire::Failure::Kind kind, std::string_view detail)
{
    relmoor::wire::ControlReply reply;
    reply.set_request_id(request.data(), request.size());
    auto *fail = reply.mutable_failure();
    fail->set_kind(kind);
    if (!detail.empty()) fail->set_detail(detail.data(), detail.size());
    fail->set_retryable(kind == relmoor::wire::Failure::UNAVAILABLE || kind == relmoor::wire::Failure::RATE_LIMIT);
    return reply;
}

relmoor::wire::ControlReply &CommandReplyMessages::fail(const Id &id, relmoor::wire::Failure::Kind kind,
    std::string_view detail, const HarnessSessionReply *expired)
{
    failed_.mutable_request_id()->assign(reinterpret_cast<const char *>(id.data()), id.size());
    auto *field = failed_.mutable_failure();
    field->set_kind(kind);
    field->mutable_detail()->assign(detail);
    field->set_retryable(kind == relmoor::wire::Failure::UNAVAILABLE);
    if (expired) {
        field->set_min_available_sequence(expired->min_retained_sequence);
        field->set_archived(expired->archived);
    } else {
        field->clear_min_available_sequence();
        field->clear_archived();
    }
    return failed_;
}

relmoor::wire::ControlReply &CommandReplyMessages::acknowledge(const Id &id)
{
    acknowledged_.mutable_request_id()->assign(reinterpret_cast<const char *>(id.data()), id.size());
    acknowledged_.mutable_acknowledged();
    return acknowledged_;
}

relmoor::wire::ControlReply &CommandReplyMessages::make(const CursorAckReply &result)
{
    if (result.failure == relmoor::wire::Failure::KIND_UNSPECIFIED) return acknowledge(result.request);
    return fail(result.request, result.failure, "Session cursor did not advance.");
}

relmoor::wire::ControlReply &CommandReplyMessages::make(const SessionCommandReply &result)
{
    using Failure = relmoor::wire::Failure;
    using Error = SessionCommandReply::Error;
    const auto &request = result.request;
    const auto &row = result.row;
    switch (result.error) {
    case Error::invalid: return fail(request, Failure::INVALID, "Invalid session command or attachment escrow.");
    case Error::interrupted: return fail(request, Failure::UNAVAILABLE, "Database command did not confirm a commit.");
    case Error::lost_attachment: return fail(request, Failure::UNAVAILABLE, "Committed result lost its attachment escrow.");
    case Error::retired_attachment: return fail(request, Failure::UNAVAILABLE, "Attachment retired before publication.");
    case Error::none: break;
    }
    switch (row.outcome) {
    case HARNESS_SESSION_OK: break;
    case HARNESS_SESSION_CURSOR_EXPIRED: return fail(request, Failure::CURSOR_EXPIRED, "Cursor predates retained session history.", &row);
    case HARNESS_SESSION_INVALID: return fail(request, Failure::INVALID, "Invalid session command.");
    case HARNESS_SESSION_UNAUTHENTICATED: return fail(request, Failure::UNAUTHENTICATED, "Pairing or credential is no longer current.");
    case HARNESS_SESSION_FORBIDDEN: return fail(request, Failure::FORBIDDEN, "Session is outside this binding's scope.");
    case HARNESS_SESSION_CONFLICT: return fail(request, Failure::CONFLICT, "Session command conflicts with durable state.");
    default: return fail(request, Failure::UNAVAILABLE, "Session command is not currently available.");
    }
    if (result.has_session()) {
        session_.mutable_request_id()->assign(reinterpret_cast<const char *>(request.data()), request.size());
        auto *session = session_.mutable_session();
        session->mutable_session_id()->assign(reinterpret_cast<const char *>(row.session), sizeof(row.session));
        if (result.attachment != Id{})
            session->mutable_attachment_id()->assign(reinterpret_cast<const char *>(result.attachment.data()), result.attachment.size());
        else session->clear_attachment_id();
        session->set_after_sequence(row.after_sequence);
        session->set_latest_sequence(row.latest_sequence);
        session->mutable_workspace_id()->assign(reinterpret_cast<const char *>(row.workspace), sizeof(row.workspace));
        if (copy_id(row.parent_session) != Id{})
            session->mutable_parent_session_id()->assign(reinterpret_cast<const char *>(row.parent_session), sizeof(row.parent_session));
        else session->clear_parent_session_id();
        session->set_min_retained_sequence(row.min_retained_sequence);
        session->mutable_model()->assign(row.model, std::ranges::find(row.model, '\0'));
        return session_;
    }
    if (result.command == HARNESS_SESSION_PROMPT) {
        admitted_.mutable_request_id()->assign(reinterpret_cast<const char *>(request.data()), request.size());
        auto *admitted = admitted_.mutable_admitted();
        admitted->mutable_session_id()->assign(reinterpret_cast<const char *>(row.session), sizeof(row.session));
        admitted->set_execution_id(row.execution);
        return admitted_;
    }
    if (result.command == HARNESS_SESSION_INTERRUPT) return acknowledge(request);
    throw std::runtime_error("Invalid RELMOOR session reply command");
}

std::string page_token(const Id &id)
{
    std::string value(id.size() * 2, '0');
    constexpr char digits[] = "0123456789abcdef";
    for (std::size_t i = 0; i < id.size(); ++i) {
        value[2 * i] = digits[id[i] >> 4];
        value[2 * i + 1] = digits[id[i] & 15];
    }
    return value;
}

relmoor::wire::ControlReply &CommandReplyMessages::make(const ToolReply &result)
{
    const auto &id = result.request;
    switch (result.result) {
    case HARNESS_TOOL_SETTLED: case HARNESS_TOOL_SETTLED_REPLAY: {
        settled_.mutable_request_id()->assign(reinterpret_cast<const char *>(id.data()), id.size());
        const auto &a = result.attempt;
        auto &ref = *settled_.mutable_tool_settled()->mutable_ref();
        ref.mutable_session_id()->assign(reinterpret_cast<const char *>(a.session.data()), a.session.size());
        ref.set_execution_id(a.execution);
        ref.set_operation_id(a.operation);
        ref.set_attempt_id(a.attempt);
        ref.set_generation(a.generation);
        ref.mutable_nonce()->assign(reinterpret_cast<const char *>(a.nonce.data()), a.nonce.size());
        return settled_;
    }
    case HARNESS_TOOL_AMBIGUOUS: case HARNESS_TOOL_AMBIGUOUS_REPLAY:
        return fail(id, relmoor::wire::Failure::AMBIGUOUS_EFFECT, "Tool observation remains unverified.");
    case HARNESS_TOOL_FORBIDDEN:
        return fail(id, relmoor::wire::Failure::FORBIDDEN, "Binding cannot settle this dispatch.");
    case HARNESS_TOOL_INVALID:
        return fail(id, relmoor::wire::Failure::INVALID, "Invalid tool completion or proof.");
    case HARNESS_TOOL_CONFLICT: case HARNESS_TOOL_STALE:
        return fail(id, relmoor::wire::Failure::CONFLICT, "Tool completion conflicts with durable state.");
    default:
        return fail(id, relmoor::wire::Failure::UNAVAILABLE, "Tool settlement did not confirm a commit.");
    }
}

bool session_filter(const relmoor::wire::ListSessions &list, HarnessSessionFilter &out, std::pmr::string &labels)
{
    out = {};
    if (list.has_workspace_id() && !copy_wire_id(list.workspace_id(), out.workspace)) return false;
    const auto &token = list.page_token();
    if (!token.empty()) {
        const auto nibble = [](char c) -> unsigned {
            if (c >= '0' && c <= '9') return c - '0';
            return c >= 'a' && c <= 'f' ? c - 'a' + 10 : 16;
        };
        if (token.size() != 2 * sizeof(out.after_session)) return false;
        for (unsigned i = 0; i < sizeof(out.after_session); ++i) {
            const auto hi = nibble(token[2 * i]), lo = nibble(token[2 * i + 1]);
            if ((hi | lo) >= 16) return false;
            out.after_session[i] = static_cast<std::uint8_t>((hi << 4) | lo);
        }
        if (copy_id(out.after_session) == Id{}) return false;
    }
    if (list.phases_size() > 10 || list.page_size() > HARNESS_SUMMARY_ROWS ||
        !labels_json(list.label_filter(), labels)) return false;
    for (auto phase : list.phases()) {
        if (phase <= 0 || !relmoor::wire::ExecutionStatus_Phase_IsValid(phase)) return false;
        out.phase_mask |= 1u << phase;
    }
    out.labels_json = borrow(labels);
    return true;
}

bool session_filter(const relmoor::wire::WatchSessions &watch, HarnessSessionFilter &out, std::pmr::string &labels)
{
    out = {};
    if ((watch.has_workspace_id() && !copy_wire_id(watch.workspace_id(), out.workspace)) ||
        !labels_json(watch.label_filter(), labels)) return false;
    out.labels_json = borrow(labels);
    return true;
}

std::optional<relmoor::wire::SessionSummary> session_summary(const HarnessSessionSummary &row, std::span<const char> payload,
                                                 json::Pool &pool)
{
    const auto model = slice(payload, row.model), first = slice(payload, row.first_prompt_summary);
    const auto labels = pool.read(slice(payload, row.labels_json), HARNESS_LABEL_JSON_BYTES);
    if (model.empty() || !labels.is_object() || !relmoor::wire::ExecutionStatus_Phase_IsValid(row.phase)) return {};
    relmoor::wire::SessionSummary result;
    result.set_session_id(row.session, 16);
    result.set_workspace_id(row.workspace, 16);
    if (copy_id(row.parent_session) != Id{}) result.set_parent_session_id(row.parent_session, 16);
    result.set_model(model.data(), model.size());
    result.set_phase(static_cast<relmoor::wire::ExecutionStatus::Phase>(row.phase));
    result.set_needs_input(row.needs_input);
    result.set_latest_sequence(row.latest_sequence);
    result.set_min_retained_sequence(row.min_retained_sequence);
    result.set_created_at_unix_ns(row.created_at_unix_ns);
    result.set_updated_at_unix_ns(row.updated_at_unix_ns);
    result.set_total_input_tokens(row.total_input_tokens);
    result.set_total_output_tokens(row.total_output_tokens);
    result.set_total_tool_calls(row.total_tool_calls);
    if (!first.empty()) result.set_first_prompt_summary(first.data(), first.size());
    auto iter = yyjson_obj_iter_with(labels.node);
    while (auto *key = yyjson_obj_iter_next(&iter)) {
        const auto text = json::string({yyjson_obj_iter_get_val(key)});
        if (!text) return {};
        (*result.mutable_labels())[std::string(json::string({key}).value())] = *text;
    }
    return result;
}

bool session_event(relmoor::wire::DurableEvent &event, const HarnessEventRow &row, std::span<const char> payload)
{
    if (!valid_id(row.sequence) || !valid_id(row.execution)) return false;
    const auto text = slice(payload, row.text);
    event.set_sequence(row.sequence);
    event.set_execution_id(row.execution);
    event.set_created_at_unix_ns(row.created_at_unix_ns);
    switch (row.kind) {
    case HARNESS_EVENT_USER:
        if (text.empty()) return false;
        event.mutable_user_text()->mutable_text()->assign(text.data(), text.size());
        break;
    case HARNESS_EVENT_ASSISTANT: {
        if (!row.epoch || text.empty() || text.size() > max_display) return false;
        auto *assistant = event.mutable_assistant_message();
        assistant->set_epoch(row.epoch);
        assistant->mutable_display_text()->assign(text.data(), text.size());
        break;
    }
    case HARNESS_EVENT_STATUS: {
        if (!row.phase || !relmoor::wire::ExecutionStatus_Phase_IsValid(row.phase)) return false;
        auto *status = event.mutable_status();
        status->clear_detail();
        status->set_phase(static_cast<relmoor::wire::ExecutionStatus::Phase>(row.phase));
        if (!text.empty()) status->mutable_detail()->assign(text.data(), text.size());
        break;
    }
    case HARNESS_EVENT_USAGE: {
        auto *usage = event.mutable_usage();
        usage->clear_model();
        usage->set_input_tokens(row.usage.input_tokens);
        usage->set_output_tokens(row.usage.output_tokens);
        usage->set_cached_input_tokens(row.usage.cached_input_tokens);
        usage->set_reasoning_tokens(row.usage.reasoning_tokens);
        usage->set_duration_ms(row.usage.duration_ms);
        const auto model = slice(payload, row.usage_model);
        if (!model.empty()) usage->mutable_model()->assign(model.data(), model.size());
        break;
    }
    case HARNESS_EVENT_TOOL_OFFERED: {
        const auto action = slice(payload, row.action), arguments = slice(payload, row.data);
        if (action.empty() || !row.primitive_version || arguments.empty() || !valid_id(row.operation) ||
            !valid_id(row.attempt) || !valid_id(row.generation)) return false;
        auto *offered = event.mutable_tool_offered();
        offered->clear_target_summary();
        offered->set_operation_id(row.operation);
        offered->set_attempt_id(row.attempt);
        offered->set_generation(row.generation);
        offered->mutable_arguments_json()->assign(arguments.data(), arguments.size());
        if (!text.empty()) offered->mutable_target_summary()->assign(text.data(), text.size());
        auto *primitive = offered->mutable_primitive();
        primitive->mutable_action()->assign(action.data(), action.size());
        primitive->set_version(row.primitive_version);
        primitive->set_routing_class(relmoor::wire::EXTERNAL_RUNNER);
        break;
    }
    case HARNESS_EVENT_TOOL_OUTPUT: {
        const auto data = slice(payload, row.data);
        if (!valid_id(row.operation) || !row.chunk_sequence || data.empty() || data.size() > max_chunk ||
            (row.channel != 1 && row.channel != 2)) return false;
        auto *chunk = event.mutable_tool_output();
        chunk->set_operation_id(row.operation);
        chunk->set_sequence(row.chunk_sequence);
        chunk->set_channel(static_cast<relmoor::wire::Channel>(row.channel));
        chunk->mutable_data()->assign(data.data(), data.size());
        break;
    }
    case HARNESS_EVENT_TOOL_OBSERVATION: {
        if (!valid_id(row.operation) || !row.outcome || !relmoor::wire::Outcome_IsValid(row.outcome)) return false;
        auto *tool = event.mutable_tool_observation();
        tool->set_operation_id(row.operation);
        auto *done = tool->mutable_disposition();
        done->Clear();
        done->set_outcome(static_cast<relmoor::wire::Outcome>(row.outcome));
        done->set_final_sequence(row.chunk_sequence);
        done->set_truncated(row.truncated);
        if (!text.empty()) done->mutable_detail()->assign(text.data(), text.size());
        if (row.has_signal) done->set_signal(row.signal);
        if (row.has_exit_code) done->set_exit_code(row.exit_code);
        break;
    }
    default: return false;
    }
    return true;
}

Attempt tool_address(const HarnessToolRef &r) noexcept
{
    return {copy_id(r.session), r.execution, r.operation, r.attempt, r.generation, copy_id(r.nonce)};
}

HarnessToolRef tool_address(const Attempt &r) noexcept
{
    HarnessToolRef out{.session = {}, .nonce = {}, .execution = r.execution,
                       .operation = r.operation, .attempt = r.attempt, .generation = r.generation};
    std::memcpy(out.session, r.session.data(), r.session.size());
    std::memcpy(out.nonce, r.nonce.data(), r.nonce.size());
    return out;
}

relmoor::wire::AttemptRef tool_ref(const HarnessToolRef &r)
{
    relmoor::wire::AttemptRef out;
    out.set_session_id(r.session, 16);
    out.set_execution_id(r.execution);
    out.set_operation_id(r.operation);
    out.set_attempt_id(r.attempt);
    out.set_generation(r.generation);
    out.set_nonce(r.nonce, 16);
    return out;
}

void tool_dispatch(relmoor::wire::ToolDispatch &dispatch, const HarnessToolGrant &grant)
{
    auto *primitive = dispatch.mutable_primitive();
    primitive->set_action(grant.primitive.action);
    primitive->set_version(grant.primitive.version);
    primitive->set_routing_class(relmoor::wire::EXTERNAL_RUNNER);
    dispatch.mutable_arguments_json()->assign(reinterpret_cast<const char *>(grant.arguments), grant.arguments_size);
    dispatch.mutable_arguments_sha256()->assign(reinterpret_cast<const char *>(grant.arguments_sha256), 32);
    if (grant.has_snapshot) dispatch.mutable_snapshot_sha256()->assign(reinterpret_cast<const char *>(grant.snapshot_sha256), 32);
    else dispatch.clear_snapshot_sha256();
    dispatch.mutable_owner_id()->assign(reinterpret_cast<const char *>(grant.owner), 16);
    dispatch.mutable_workspace_id()->assign(reinterpret_cast<const char *>(grant.workspace), 16);
    dispatch.mutable_runner_id()->assign(reinterpret_cast<const char *>(grant.runner_id), 16);
    dispatch.set_runner_incarnation(grant.runner_incarnation);
    dispatch.mutable_observer_id()->assign(reinterpret_cast<const char *>(grant.observer_id), 16);
    dispatch.set_observer_key_version(grant.observer_key_version);
    dispatch.mutable_runner_binding_id()->assign(reinterpret_cast<const char *>(grant.binding_id), 16);
    dispatch.set_runner_binding_version(grant.binding_version);
}

std::optional<HarnessToolCompletion> tool_completion(const relmoor::wire::ToolCompletion &value) noexcept
{
    HarnessToolCompletion out{};
    if (!copy_wire_id(value.request_id(), out.request_id) || !value.has_disposition() ||
        value.has_chunk_sha256() != value.has_signature()) return {};
    const auto &disposition = value.disposition();
    if (!disposition.outcome() || !relmoor::wire::Outcome_IsValid(disposition.outcome()) ||
        disposition.detail().size() > HARNESS_TOOL_DETAIL_MAX || !json::valid_utf8(disposition.detail())) return {};
    out.outcome = disposition.outcome();
    out.final_sequence = disposition.final_sequence();
    out.has_signal = disposition.has_signal();
    out.signal = disposition.signal();
    out.has_exit_code = disposition.has_exit_code();
    out.exit_code = disposition.exit_code();
    out.truncated = disposition.truncated();
    out.detail = disposition.detail().data();
    out.detail_size = disposition.detail().size();
    out.signed_proof = value.has_signature();
    if (out.signed_proof) {
        if (out.outcome == relmoor::wire::AMBIGUOUS || value.chunk_sha256().size() != sizeof(out.chunk_sha256) ||
            value.signature().size() != sizeof(out.signature)) return {};
        std::memcpy(out.chunk_sha256, value.chunk_sha256().data(), sizeof(out.chunk_sha256));
        std::memcpy(out.signature, value.signature().data(), sizeof(out.signature));
    }
    return out;
}
} // namespace harness::wire
