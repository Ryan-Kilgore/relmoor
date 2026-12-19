#pragma once

#include "harness.pb.h"
#include "wire/preface.hpp"

namespace harness::wire {
inline constexpr std::uint64_t cap_datagram = 1;
inline constexpr std::size_t max_datagram = 1024, max_control_body = 8192;
inline constexpr std::uint8_t stream_update_opcode = 0x80;
inline constexpr std::uint8_t reliable_ping_opcode = relmoor::wire::ControlRequest::kPing;
inline constexpr std::uint8_t reliable_pong_opcode = 10;

enum class RunnerToolOpcode : std::uint8_t { receipt = 1, chunk = 2, completion = 3 };
enum class ServerToolOpcode : std::uint8_t { dispatch = 1, reconcile_grant = 2, cancel = 3 };
enum class DatagramKind : std::uint8_t { ping = 1, pong = 2, preview = 3 };

struct TypedBody {
    std::uint8_t opcode;
    std::string_view request_id, child;
};
std::optional<TypedBody> read_typed(std::string_view body) noexcept;
const google::protobuf::MessageLite *request_child(const relmoor::wire::ControlRequest &) noexcept;
const google::protobuf::MessageLite *reply_child(const relmoor::wire::ControlReply &) noexcept;
google::protobuf::MessageLite *mutable_request_child(relmoor::wire::ControlRequest &, std::uint8_t opcode);
google::protobuf::MessageLite *mutable_reply_child(relmoor::wire::ControlReply &, std::uint8_t opcode);
bool parse_child(google::protobuf::MessageLite &, std::string_view);
bool parse_request(relmoor::wire::ControlRequest &, TypedBody);
bool parse_reply(relmoor::wire::ControlReply &, TypedBody);
std::optional<StreamKind> request_lane(const relmoor::wire::ControlRequest &) noexcept;

struct RawToolChunk {
    std::uint32_t sequence;
    std::uint8_t channel;
    std::span<const char> bytes;
};
std::optional<RawToolChunk> read_raw_chunk(std::span<const char> body, std::size_t limit) noexcept;
bool write_raw_chunk_header(std::uint32_t, std::uint8_t, std::span<char, 6>) noexcept;

struct PreviewFields { std::string_view text, call_id, action; };
std::optional<PreviewFields> read_preview_fields(std::span<const char>) noexcept;
std::size_t write_preview_fields(PreviewFields, std::span<char>) noexcept;

struct PreviewFragment {
    std::int64_t stream;
    std::uint64_t execution;
    std::uint32_t epoch;
    std::uint64_t sequence, as_of;
    PreviewFields fields;
};
std::optional<PreviewFragment> read_preview(std::span<const char>) noexcept;
std::size_t write_preview(const PreviewFragment &, std::span<char>) noexcept;

// 'server' is the local endpoint's role: servers write Pong and read Ping.
std::optional<std::uint64_t> read_probe(std::span<const char>, bool server, bool datagram) noexcept;
std::size_t write_probe(std::uint64_t nonce, bool server, bool datagram, std::span<char>) noexcept;
} // namespace harness::wire
