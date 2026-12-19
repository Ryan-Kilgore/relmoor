#include "wire/validation.hpp"

#include <openssl/evp.h>

#include <algorithm>
#include <cstring>

namespace harness::wire::validation {
namespace w = harness::wire;
using Request = relmoor::wire::ControlRequest;
using Reply = relmoor::wire::ControlReply;
bool uuid(std::string_view v) noexcept { return v.size() == w::Id{}.size(); }
bool cursor(std::uint64_t n) noexcept { return n <= w::signed_max; }
std::string_view bytes(const w::Id &id) noexcept {
    return {reinterpret_cast<const char *>(id.data()), id.size()};
}
bool zero(std::string_view id) noexcept { return id.find_first_not_of('\0') == id.npos; }
bool request_id(std::string_view id) noexcept { return uuid(id) && !zero(id); }
w::Id id_of(std::string_view text) noexcept {
    w::Id id;
    std::memcpy(id.data(), text.data(), id.size());
    return id;
}

bool primitive(const relmoor::wire::Primitive &p) noexcept {
    const std::string_view a = p.action();
    return p.version() && !a.empty() && a.size() <= w::max_action &&
           std::ranges::all_of(a, [](unsigned char c) { return c && c < 128; }) &&
           (p.routing_class() == relmoor::wire::ROUTING_CLASS_UNSPECIFIED || p.routing_class() == relmoor::wire::EXTERNAL_RUNNER);
}
auto primitive_key(const relmoor::wire::Primitive &p) noexcept { return std::pair(std::string_view(p.action()), p.version()); }
bool advertisements(const auto &values) noexcept {
    if (values.size() > static_cast<int>(w::max_primitives)) return false;
    std::pair<std::string_view, unsigned> prior{};
    for (const auto &p : values) {
        if (!primitive(p) || primitive_key(p) <= prior) return false;
        prior = primitive_key(p);
    }
    return true;
}
bool hello(const relmoor::wire::Hello &m) noexcept {
    return uuid(m.binding_id()) && w::valid_id(m.binding_version()) && m.roles() && m.roles() <= 3 &&
           request_id(m.instance_id()) &&
           m.pairing_proof().size() == w::Signature{}.size() && advertisements(m.primitives());
}
template<class Message> void Negotiated::store(const Message &m) {
    binding_ = id_of(m.binding_id());
    instance_ = id_of(m.instance_id());
    binding_version_ = m.binding_version();
    roles_ = m.roles();
    capabilities_ = m.capabilities();
    primitives_.resize(static_cast<std::size_t>(m.primitives_size()));
    for (std::size_t i = 0; i < primitives_.size(); ++i) {
        const auto &p = m.primitives(static_cast<int>(i));
        auto &dst = primitives_[i];
        dst.size = static_cast<unsigned>(p.action().size());
        std::memcpy(dst.action.data(), p.action().data(), dst.size);
        dst.version = p.version();
        dst.route = p.routing_class();
    }
}
void Negotiated::offer(const relmoor::wire::Hello &m) { store(m); }
void Negotiated::select(const relmoor::wire::Welcome &m) {
    store(m);
    owner_ = id_of(m.owner_id());
    workspace_ = id_of(m.workspace_id());
    if (roles_ & 2u) {
        runner_ = id_of(m.runner_id());
        observer_ = id_of(m.observer_id());
    }
    incarnation_ = m.runner_incarnation();
    observer_version_ = m.observer_key_version();
    limits_ = m.limits();
}
bool Negotiated::accepts(const relmoor::wire::Welcome &m) const noexcept {
    if (m.binding_id() != bytes(binding_) || m.binding_version() != binding_version_ ||
        m.instance_id() != bytes(instance_) || !m.roles() || (m.roles() & ~roles_) ||
        (m.capabilities() & ~capabilities_) || !uuid(m.owner_id()) || !uuid(m.workspace_id()) ||
        !m.has_limits() || !advertisements(m.primitives())) return false;
    const auto &l = m.limits();
    if (!l.max_frame_bytes() || l.max_frame_bytes() > w::max_body || l.max_preview_bytes() > w::max_preview ||
        l.max_chunk_bytes() > w::max_chunk || !l.max_active_associations()) return false;
    if (m.roles() & 2u) {
        if (!uuid(m.runner_id()) || !w::valid_id(m.runner_incarnation()) ||
            !uuid(m.observer_id()) || !w::valid_id(m.observer_key_version())) return false;
    } else if (!m.runner_id().empty() || m.runner_incarnation() || !m.observer_id().empty() || m.observer_key_version()) {
        return false;
    }
    auto offered = primitives_.begin();
    for (const auto &p : m.primitives()) {
        const auto key = primitive_key(p);
        while (offered != primitives_.end() && offered->key() < key) ++offered;
        if (offered == primitives_.end() || offered->key() != key) return false;
    }
    return true;
}
bool same_limits(const relmoor::wire::ServerLimits &a, const relmoor::wire::ServerLimits &b) noexcept {
    return a.max_frame_bytes() == b.max_frame_bytes() && a.max_attachments() == b.max_attachments() &&
           a.max_preview_bytes() == b.max_preview_bytes() && a.max_chunk_bytes() == b.max_chunk_bytes() &&
           a.max_active_associations() == b.max_active_associations() &&
           a.max_draining_associations() == b.max_draining_associations() &&
           a.max_active_tool_exchanges() == b.max_active_tool_exchanges();
}
bool Negotiated::matches(const relmoor::wire::Welcome &m) const noexcept {
    if (m.binding_id() != bytes(binding_) || m.binding_version() != binding_version_ ||
        m.instance_id() != bytes(instance_) || m.roles() != roles_ || m.capabilities() != capabilities_ ||
        m.owner_id() != bytes(owner_) || m.workspace_id() != bytes(workspace_) ||
        m.runner_id() != (roles_ & 2u ? bytes(runner_) : std::string_view{}) ||
        m.observer_id() != (roles_ & 2u ? bytes(observer_) : std::string_view{}) ||
        m.runner_incarnation() != incarnation_ || m.observer_key_version() != observer_version_ ||
        !m.has_limits() || !same_limits(limits_, m.limits()) ||
        m.primitives_size() != static_cast<int>(primitives_.size())) return false;
    for (std::size_t i = 0; i < primitives_.size(); ++i) {
        const auto &p = m.primitives(static_cast<int>(i));
        if (primitives_[i].key() != primitive_key(p) || primitives_[i].route != p.routing_class()) return false;
    }
    return true;
}
bool request_fields(const Request &r) {
    if (!request_id(r.request_id())) return false;
    switch (r.body_case()) {
    case Request::kHello: return hello(r.hello());
    case Request::kOpenSession: {
        const auto &p = r.open_session();
        return (!p.has_credential_id() || uuid(p.credential_id())) && (!p.has_trace_id() || uuid(p.trace_id()));
    }
    case Request::kAttachSession: return uuid(r.attach_session().session_id()) && cursor(r.attach_session().after_sequence());
    case Request::kDetachSession: return uuid(r.detach_session().session_id()) && uuid(r.detach_session().attachment_id());
    case Request::kPrompt: {
        const auto &p = r.prompt();
        return uuid(p.session_id()) && !p.text().empty() && (!p.has_credential_id() || uuid(p.credential_id())) &&
               (!p.has_trace_id() || uuid(p.trace_id()));
    }
    case Request::kCursorAck: return uuid(r.cursor_ack().session_id()) && uuid(r.cursor_ack().attachment_id()) && cursor(r.cursor_ack().sequence());
    case Request::kInterrupt: return uuid(r.interrupt().session_id()) && w::valid_id(r.interrupt().execution_id());
    case Request::kListSessions: return !r.list_sessions().has_workspace_id() || uuid(r.list_sessions().workspace_id());
    case Request::kWatchSessions: return !r.watch_sessions().has_workspace_id() || uuid(r.watch_sessions().workspace_id());
    case Request::kLoginStart: return r.login_start().loopback_port() && r.login_start().loopback_port() <= 65535;
    case Request::kLoginResult: return !r.login_result().state().empty() &&
        ((r.login_result().has_code() && !r.login_result().code().empty() && !r.login_result().issued_client_id().empty()) ||
         (r.login_result().has_error() && !r.login_result().error().empty()));
    case Request::kAccountRequest: return !r.account_request().ByteSizeLong();
    case Request::kModelRequest: return !r.model_request().ByteSizeLong();
    case Request::kServerStatus: return !r.server_status().ByteSizeLong();
    case Request::kPing: return !r.ping().ByteSizeLong();
    default: return false;
    }
}

bool attempt_ref(const relmoor::wire::AttemptRef &r) noexcept {
    return uuid(r.session_id()) && uuid(r.nonce()) && w::valid_id(r.execution_id()) &&
           w::valid_id(r.operation_id()) && w::valid_id(r.attempt_id()) && w::valid_id(r.generation());
}
bool attempt_matches(const relmoor::wire::AttemptRef &r, const w::Attempt &a) noexcept {
    return r.session_id() == bytes(a.session) && r.nonce() == bytes(a.nonce) && r.execution_id() == a.execution &&
           r.operation_id() == a.operation && r.attempt_id() == a.attempt && r.generation() == a.generation;
}
bool summary(const relmoor::wire::SessionSummary &s) noexcept {
    return uuid(s.session_id()) && uuid(s.workspace_id()) && (!s.has_parent_session_id() || uuid(s.parent_session_id())) &&
           cursor(s.latest_sequence()) && cursor(s.min_retained_sequence());
}
bool reply_fields(const Reply &r) {
    if (!request_id(r.request_id())) return false;
    switch (r.body_case()) {
    case Reply::kWelcome: return true; // Validated against Hello at the phase transition.
    case Reply::kSession: {
        const auto &s = r.session();
        return uuid(s.session_id()) && uuid(s.workspace_id()) && (s.attachment_id().empty() || uuid(s.attachment_id())) &&
            (!s.has_parent_session_id() || uuid(s.parent_session_id())) &&
            cursor(s.after_sequence()) && cursor(s.latest_sequence()) && cursor(s.min_retained_sequence());
    }
    case Reply::kDetached: return uuid(r.detached().session_id()) && uuid(r.detached().attachment_id());
    case Reply::kAdmitted: return uuid(r.admitted().session_id()) && w::valid_id(r.admitted().execution_id());
    case Reply::kFailure: return r.failure().kind() > relmoor::wire::Failure::KIND_UNSPECIFIED && r.failure().kind() <= relmoor::wire::Failure::AMBIGUOUS_EFFECT &&
        (r.failure().kind() == relmoor::wire::Failure::CURSOR_EXPIRED ? r.failure().has_min_available_sequence() &&
         r.failure().has_archived() && cursor(r.failure().min_available_sequence()) :
         !r.failure().has_min_available_sequence() && !r.failure().has_archived());
    case Reply::kLoginChallenge: return !r.login_challenge().authorization_url().empty();
    case Reply::kAccount: case Reply::kModelList: return true;
    case Reply::kToolSettled: return r.tool_settled().has_ref() && attempt_ref(r.tool_settled().ref());
    case Reply::kAcknowledged: return !r.acknowledged().ByteSizeLong();
    case Reply::kSessionList: return std::ranges::all_of(r.session_list().sessions(), summary);
    case Reply::kWatchStarted: return uuid(r.watch_started().watch_id());
    case Reply::kServerStatus: return !r.server_status().package_version().empty();
    default: return false;
    }
}
Reply::BodyCase response_to(Request::BodyCase request) noexcept {
    switch (request) {
    case Request::kHello: return Reply::kWelcome;
    case Request::kOpenSession: case Request::kAttachSession: return Reply::kSession;
    case Request::kDetachSession: return Reply::kDetached;
    case Request::kPrompt: return Reply::kAdmitted;
    case Request::kCursorAck: case Request::kInterrupt: return Reply::kAcknowledged;
    case Request::kLoginStart: return Reply::kLoginChallenge;
    case Request::kLoginResult: case Request::kAccountRequest: return Reply::kAccount;
    case Request::kModelRequest: return Reply::kModelList;
    case Request::kListSessions: return Reply::kSessionList;
    case Request::kWatchSessions: return Reply::kWatchStarted;
    case Request::kServerStatus: return Reply::kServerStatus;
    default: return Reply::BODY_NOT_SET;
    }
}

bool Negotiated::scope(const relmoor::wire::ToolDispatch &d) const noexcept {
    return (roles_ & 2u) && d.owner_id() == bytes(owner_) && d.workspace_id() == bytes(workspace_) &&
        d.runner_id() == bytes(runner_) && d.runner_incarnation() == incarnation_ &&
        d.runner_binding_id() == bytes(binding_) && d.runner_binding_version() == binding_version_ &&
        d.observer_id() == bytes(observer_) && d.observer_key_version() == observer_version_;
}
bool Negotiated::advertises(const relmoor::wire::Primitive &p) const noexcept {
    const auto key = primitive_key(p);
    return std::ranges::any_of(primitives_, [&](const auto &entry) { return entry.key() == key; });
}
bool dispatch_fields(const relmoor::wire::ToolDispatch &d, const Negotiated &scope, bool verify_digest) {
    if (!d.has_primitive() || !primitive(d.primitive()) || !scope.advertises(d.primitive()) ||
        d.arguments_json().empty() || d.arguments_json().size() > 262144 ||
        d.arguments_json().find('\0') != std::string::npos || d.arguments_sha256().size() != w::Digest{}.size() ||
        (d.has_snapshot_sha256() && d.snapshot_sha256().size() != w::Digest{}.size())) return false;
    if (!verify_digest) return true;
    w::Digest digest;
    std::size_t size = 0;
    return EVP_Q_digest(nullptr, "SHA256", nullptr, d.arguments_json().data(), d.arguments_json().size(), digest.data(), &size) &&
           size == digest.size() && std::memcmp(digest.data(), d.arguments_sha256().data(), size) == 0;
}
bool expects_settlement(const relmoor::wire::ToolCompletion &c) noexcept {
    return c.has_signature() && c.disposition().outcome() != relmoor::wire::AMBIGUOUS;
}

bool disposition(const relmoor::wire::Disposition &d) noexcept {
    return d.outcome() > relmoor::wire::OUTCOME_UNSPECIFIED && d.outcome() <= relmoor::wire::AMBIGUOUS && d.detail().size() <= 4096;
}
bool event_fields(const relmoor::wire::DurableEvent &d, std::size_t framed) noexcept {
    if (!framed || framed > w::max_frame || !w::valid_id(d.sequence()) || !w::valid_id(d.execution_id())) return false;
    switch (d.detail_case()) {
    case relmoor::wire::DurableEvent::kAssistantMessage: {
        const auto &m = d.assistant_message();
        return m.epoch() && !m.display_text().empty() && m.display_text().size() <= w::max_display &&
               m.display_text().find('\0') == std::string::npos;
    }
    case relmoor::wire::DurableEvent::kToolOffered: {
        const auto &o = d.tool_offered();
        return w::valid_id(o.operation_id()) && w::valid_id(o.attempt_id()) && w::valid_id(o.generation()) &&
               o.has_primitive() && primitive(o.primitive()) && o.arguments_json().size() <= 262144;
    }
    case relmoor::wire::DurableEvent::kToolOutput: {
        const auto &o = d.tool_output();
        return w::valid_id(o.operation_id()) && o.sequence() && (o.channel() == relmoor::wire::STDOUT || o.channel() == relmoor::wire::STDERR) &&
               !o.data().empty() && o.data().size() <= w::max_chunk;
    }
    case relmoor::wire::DurableEvent::kToolObservation: {
        const auto &o = d.tool_observation();
        return w::valid_id(o.operation_id()) && o.has_disposition() && disposition(o.disposition());
    }
    case relmoor::wire::DurableEvent::kLegacyToolEvent: return !d.legacy_tool_event().v1_event().empty() && d.legacy_tool_event().v1_event().size() <= 262144;
    default: return true; // Unknown DurableEvent detail is observation-only and preserves its cursor.
    }
}

} // namespace harness::wire::validation
