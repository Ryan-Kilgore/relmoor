#include "wire/lanes.hpp"

#include "wire/bytes.hpp"
#include "wire/validation.hpp"

#include <google/protobuf/io/coded_stream.h>

#include <algorithm>
#include <cstring>
#include <limits>

namespace harness::wire {
namespace {
using Request = relmoor::wire::ControlRequest;
using Reply = relmoor::wire::ControlReply;
using google::protobuf::MessageLite;
using detail::octet, detail::read_be, detail::write_be;

constexpr std::size_t typed_header = 17, chunk_header = 6;
constexpr std::size_t preview_header = 44, preview_fields_header = 5;
constexpr std::uint8_t raw_chunk_opcode = static_cast<std::uint8_t>(RunnerToolOpcode::chunk);
constexpr std::uint8_t preview_kind = static_cast<std::uint8_t>(DatagramKind::preview);

// Keep the read and write selections in lockstep. The fixed Ping/Pong bodies
// and the retired fields deliberately have no typed selection.
#define REQUEST_ARMS(ARM) \
    ARM(Request, Hello, hello) \
    ARM(Request, OpenSession, open_session) \
    ARM(Request, AttachSession, attach_session) \
    ARM(Request, DetachSession, detach_session) \
    ARM(Request, Prompt, prompt) \
    ARM(Request, CursorAck, cursor_ack) \
    ARM(Request, Interrupt, interrupt) \
    ARM(Request, LoginStart, login_start) \
    ARM(Request, LoginResult, login_result) \
    ARM(Request, AccountRequest, account_request) \
    ARM(Request, ModelRequest, model_request) \
    ARM(Request, ListSessions, list_sessions) \
    ARM(Request, WatchSessions, watch_sessions) \
    ARM(Request, ServerStatus, server_status)

#define REPLY_ARMS(ARM) \
    ARM(Reply, Welcome, welcome) \
    ARM(Reply, Session, session) \
    ARM(Reply, Detached, detached) \
    ARM(Reply, Admitted, admitted) \
    ARM(Reply, Failure, failure) \
    ARM(Reply, LoginChallenge, login_challenge) \
    ARM(Reply, Account, account) \
    ARM(Reply, ModelList, model_list) \
    ARM(Reply, ToolSettled, tool_settled) \
    ARM(Reply, Acknowledged, acknowledged) \
    ARM(Reply, SessionList, session_list) \
    ARM(Reply, WatchStarted, watch_started) \
    ARM(Reply, ServerStatus, server_status)

bool chunk_coordinates(std::uint32_t sequence, std::uint8_t channel) noexcept
{
    return sequence && (channel == relmoor::wire::STDOUT || channel == relmoor::wire::STDERR);
}

bool preview_fields_valid(PreviewFields fields) noexcept
{
    return !fields.text.empty() && fields.action.size() <= max_action &&
        (!fields.call_id.empty() || fields.action.empty()) &&
        detail::valid_utf8(fields.call_id, false) && detail::valid_utf8(fields.action, false) &&
        detail::valid_utf8(fields.text, false);
}

std::optional<PreviewFields> preview_payload(std::span<const char> payload, unsigned form,
                                             std::size_t call, std::size_t action) noexcept
{
    if (form != unsigned(call != 0) || call + action >= payload.size() || action > max_action) return {};
    const std::string_view raw(payload.data(), payload.size());
    const PreviewFields fields{raw.substr(call + action), raw.substr(0, call), raw.substr(call, action)};
    return preview_fields_valid(fields) ? std::optional{fields} : std::nullopt;
}

std::size_t preview_payload_size(PreviewFields fields, std::size_t room) noexcept
{
    if (fields.call_id.size() > std::numeric_limits<std::uint16_t>::max() || fields.action.size() > max_action) return 0;
    const auto metadata = fields.call_id.size() + fields.action.size();
    if (metadata > room || fields.text.size() > room - metadata || !preview_fields_valid(fields)) return 0;
    return metadata + fields.text.size();
}

void copy_preview_payload(PreviewFields fields, char *out) noexcept
{
    for (const auto part : {fields.call_id, fields.action, fields.text}) {
        if (!part.empty()) std::memcpy(out, part.data(), part.size());
        out += part.size();
    }
}

bool preview_coordinates(std::uint64_t stream, std::uint64_t execution, std::uint32_t epoch,
                         std::uint64_t sequence) noexcept
{
    return stream && stream < (1ULL << 62) && (stream & 3) == 0 && execution && epoch && sequence;
}

std::uint8_t probe_opcode(bool pong, bool datagram) noexcept
{
    if (datagram) return static_cast<std::uint8_t>(pong ? DatagramKind::pong : DatagramKind::ping);
    return pong ? reliable_pong_opcode : reliable_ping_opcode;
}
} // namespace

std::optional<TypedBody> read_typed(std::string_view body) noexcept
{
    if (body.size() < typed_header || body.size() > max_body || !body.front()) return {};
    const auto id = body.substr(1, 16);
    if (!validation::request_id(id)) return {};
    return TypedBody{static_cast<std::uint8_t>(body.front()), id, body.substr(typed_header)};
}

#define CONST_CHILD(Type, Name, accessor) case Type::k##Name: return &message.accessor();
#define MUTABLE_CHILD(Type, Name, accessor) case Type::k##Name: return message.mutable_##accessor();

const MessageLite *request_child(const Request &message) noexcept
{
    switch (message.body_case()) { REQUEST_ARMS(CONST_CHILD) default: return nullptr; }
}

const MessageLite *reply_child(const Reply &message) noexcept
{
    switch (message.body_case()) { REPLY_ARMS(CONST_CHILD) default: return nullptr; }
}

MessageLite *mutable_request_child(Request &message, std::uint8_t opcode)
{
    switch (opcode) { REQUEST_ARMS(MUTABLE_CHILD) default: return nullptr; }
}

MessageLite *mutable_reply_child(Reply &message, std::uint8_t opcode)
{
    switch (opcode) { REPLY_ARMS(MUTABLE_CHILD) default: return nullptr; }
}

#undef MUTABLE_CHILD
#undef CONST_CHILD
#undef REPLY_ARMS
#undef REQUEST_ARMS

bool parse_child(MessageLite &message, std::string_view child)
{
    if (child.size() > max_body) return false;
    google::protobuf::io::CodedInputStream in(reinterpret_cast<const std::uint8_t *>(child.data()),
                                               static_cast<int>(child.size()));
    in.SetRecursionLimit(32);
    in.SetTotalBytesLimit(max_body);
    return message.ParseFromCodedStream(&in) && in.ConsumedEntireMessage();
}

bool parse_request(Request &message, TypedBody body)
{
    auto *child = mutable_request_child(message, body.opcode);
    if (!child) return false;
    message.mutable_request_id()->assign(body.request_id);
    return parse_child(*child, body.child);
}

bool parse_reply(Reply &message, TypedBody body)
{
    auto *child = mutable_reply_child(message, body.opcode);
    if (!child) return false;
    message.mutable_request_id()->assign(body.request_id);
    return parse_child(*child, body.child);
}

std::optional<StreamKind> request_lane(const Request &message) noexcept
{
    switch (message.body_case()) {
    case Request::kHello: case Request::kServerStatus: case Request::kInterrupt: case Request::kPing:
        return StreamKind::control;
    case Request::kOpenSession:
        return message.open_session().attach() ? StreamKind::session : StreamKind::rpc;
    case Request::kAttachSession: case Request::kDetachSession: case Request::kCursorAck:
        return StreamKind::session;
    case Request::kPrompt: case Request::kLoginStart: case Request::kLoginResult: case Request::kAccountRequest:
    case Request::kModelRequest: case Request::kListSessions: case Request::kWatchSessions:
        return StreamKind::rpc;
    default: return {};
    }
}

std::optional<RawToolChunk> read_raw_chunk(std::span<const char> body, std::size_t limit) noexcept
{
    if (body.size() <= chunk_header || body.size() - chunk_header > std::min(limit, max_chunk) ||
        octet(body[0]) != raw_chunk_opcode) return {};
    const auto sequence = static_cast<std::uint32_t>(read_be(body.data() + 1, 4));
    const auto channel = static_cast<std::uint8_t>(body[5]);
    if (!chunk_coordinates(sequence, channel)) return {};
    return RawToolChunk{sequence, channel, body.subspan(chunk_header)};
}

bool write_raw_chunk_header(std::uint32_t sequence, std::uint8_t channel, std::span<char, 6> out) noexcept
{
    if (!chunk_coordinates(sequence, channel)) return false;
    out[0] = raw_chunk_opcode;
    write_be(out.data() + 1, 4, sequence);
    out[5] = static_cast<char>(channel);
    return true;
}

std::optional<PreviewFields> read_preview_fields(std::span<const char> raw) noexcept
{
    if (raw.size() <= preview_fields_header) return {};
    return preview_payload(raw.subspan(preview_fields_header), octet(raw[0]),
                           read_be(raw.data() + 1, 2), read_be(raw.data() + 3, 2));
}

std::size_t write_preview_fields(PreviewFields fields, std::span<char> out) noexcept
{
    if (out.size() <= preview_fields_header) return 0;
    const auto size = preview_payload_size(fields, out.size() - preview_fields_header);
    if (!size) return 0;
    out[0] = !fields.call_id.empty();
    write_be(out.data() + 1, 2, fields.call_id.size());
    write_be(out.data() + 3, 2, fields.action.size());
    copy_preview_payload(fields, out.data() + preview_fields_header);
    return preview_fields_header + size;
}

std::optional<PreviewFragment> read_preview(std::span<const char> raw) noexcept
{
    if (raw.size() <= preview_header || raw.size() > max_datagram || octet(raw[0]) != preview_kind || raw[2] || raw[3]) return {};
    const char *p = raw.data();
    const auto stream = read_be(p + 4, 8);
    const auto execution = read_be(p + 12, 8);
    const auto epoch = static_cast<std::uint32_t>(read_be(p + 20, 4));
    const auto sequence = read_be(p + 24, 8);
    if (!preview_coordinates(stream, execution, epoch, sequence)) return {};
    const auto fields = preview_payload(raw.subspan(preview_header), octet(raw[1]), read_be(p + 40, 2), read_be(p + 42, 2));
    if (!fields) return {};
    return PreviewFragment{static_cast<std::int64_t>(stream), execution, epoch, sequence, read_be(p + 32, 8), *fields};
}

std::size_t write_preview(const PreviewFragment &fragment, std::span<char> out) noexcept
{
    const auto room = std::min(out.size(), max_datagram);
    if (room <= preview_header || !preview_coordinates(static_cast<std::uint64_t>(fragment.stream), fragment.execution,
                                                        fragment.epoch, fragment.sequence)) return 0;
    const auto fields = fragment.fields;
    const auto size = preview_payload_size(fields, room - preview_header);
    if (!size) return 0;
    char *p = out.data();
    p[0] = preview_kind;
    p[1] = !fields.call_id.empty();
    p[2] = p[3] = 0;
    write_be(p + 4, 8, fragment.stream);
    write_be(p + 12, 8, fragment.execution);
    write_be(p + 20, 4, fragment.epoch);
    write_be(p + 24, 8, fragment.sequence);
    write_be(p + 32, 8, fragment.as_of);
    write_be(p + 40, 2, fields.call_id.size());
    write_be(p + 42, 2, fields.action.size());
    copy_preview_payload(fields, p + preview_header);
    return preview_header + size;
}

std::optional<std::uint64_t> read_probe(std::span<const char> body, bool server, bool datagram) noexcept
{
    const auto offset = datagram ? 8u : 1u;
    if (body.size() != offset + 8 || octet(body[0]) != probe_opcode(!server, datagram) ||
        (datagram && read_be(body.data(), 8) << 8 != 0)) return {};
    const auto nonce = read_be(body.data() + offset, 8);
    if (!nonce) return {};
    return nonce;
}

std::size_t write_probe(std::uint64_t nonce, bool server, bool datagram, std::span<char> out) noexcept
{
    const auto offset = datagram ? 8u : 1u;
    const auto size = offset + 8;
    if (!nonce || out.size() < size) return 0;
    out[0] = static_cast<char>(probe_opcode(server, datagram));
    if (datagram) std::memset(out.data() + 1, 0, 7);
    write_be(out.data() + offset, 8, nonce);
    return size;
}
} // namespace harness::wire
