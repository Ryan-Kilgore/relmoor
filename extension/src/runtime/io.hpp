#pragma once

#include "quic/session.hpp"
#include "session/attachments.hpp"
#include "session/authority.hpp"
#include "runtime/record.hpp"
#include "pg/memory/arena.hpp"
#include "pg/memory/protobuf.hpp"
#include "runtime/control_ingress.hpp"
#include "wire/lanes.hpp"

#include <deque>
#include <list>
#include <optional>
#include <type_traits>
#include <variant>
#include <vector>

namespace harness::wire {

struct ControlWork {
    std::uint64_t peer;
    std::optional<AttachmentAddress> attachment;
    Id attachment_id{};
    std::uint64_t sent_through = 0;
    const relmoor::wire::ControlRequest &request;
    std::string_view body; // Exact admitted wire body; borrowed through immediate ingress enqueue.
};
struct ToolWork {
    std::uint64_t peer;
    std::int64_t stream;
    const Attempt &address;
    using Input = std::variant<std::monostate, RawToolChunk, const relmoor::wire::ToolCompletion *>;
    Input record;
};

// Submit borrows arguments until it returns. Accepted work produces a typed
// result later, or is made unknown by retirement of the generation. Neither
// the wire adapter nor I/O completion calls are allowed to execute SQL.
struct IoWork {
    void *context;
    bool (*room)(void *, std::uint64_t peer, std::size_t bytes, bool control) noexcept;
    bool (*connect)(void *, std::uint64_t peer, const PeerAuthority &);
    void (*disconnect)(void *, std::uint64_t peer, std::uint64_t generation) noexcept;
    bool (*control)(void *, const ControlWork &);
    bool (*tool)(void *, const ToolWork &);
    void (*detach)(void *, AttachmentAddress) noexcept;
    void (*closed)(void *, AttachmentAddress) noexcept;
    void (*parked)(void *, std::uint64_t peer, const Attempt &) noexcept;
    void (*unwatch)(void *, std::uint64_t peer, const Id &) noexcept;
};

class Io {
public:
    Io(Reactor &, const HarnessIdentityLimits &, IoWork, std::uint64_t capabilities, PgBumpResource &);
    bool listen(std::string_view, std::uint16_t, const char *cert, const char *key, std::string &error);
    void complete(const Reactor::Completion &c) { wire_.complete(c); }
    bool pump(MonoTime, std::uint64_t db_generation, bool db_ready);
    std::optional<MonoTime> expiry() const noexcept;

    enum class ReplyDisposition { consumed, defer };
    [[nodiscard]] ReplyDisposition reply(std::uint64_t peer, std::uint64_t generation, relmoor::wire::ControlReply &&,
               std::optional<AttachmentAddress> = {}, bool replayed_open = false);
    [[nodiscard]] ReplyDisposition reply(std::uint64_t peer, std::uint64_t generation, CursorAckReply);
    [[nodiscard]] ReplyDisposition reply(std::uint64_t peer, std::uint64_t generation, ToolReply);
    [[nodiscard]] ReplyDisposition reply(std::uint64_t peer, std::uint64_t generation, SessionCommandReply,
               std::optional<AttachmentAddress>, bool replayed_open);
    bool durable(AttachmentAddress, std::uint64_t sequence, std::size_t, QuicSession::SessionBodyWriter, const void *);
    bool preview(AttachmentAddress, std::uint64_t execution, std::uint32_t epoch,
                 std::span<const char> fields, std::uint64_t expected_latest, bool (*claim)(void *) noexcept, void *);
    bool grant(std::uint64_t peer, std::uint64_t generation, const Attempt &,
               const relmoor::wire::ToolDispatch *, bool cancel_requested);
    bool cancel(std::uint64_t peer, const Attempt &);
    bool summary(std::uint64_t peer, const Id &watch, std::string_view body);
    unsigned tool_credit(std::uint64_t peer) noexcept;
    void reset_attachment(AttachmentAddress);
    void end_watch(std::uint64_t peer, const Id &);
    void park_tool(std::uint64_t peer, const Attempt &, bool completed);
    void close_peer(std::uint64_t peer);
    void retire_generation();
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
    std::size_t peer_retained_bytes() const noexcept { return peer_memory_.retained_bytes(); }
    std::size_t quic_retained_bytes() const noexcept { return wire_memory_.retained_bytes(); }
#endif

private:
    using Request = relmoor::wire::ControlRequest;
    using StreamId = QuicSession::StreamId;
    using Book = AttachmentBook<SessionCommandReply>;
    static_assert(std::is_trivially_copyable_v<SessionCommandReply>);
    static_assert(std::is_nothrow_destructible_v<Book::Slot>);
    struct Pending {
        Id request;
        StreamId stream;
        Request::BodyCase kind;
        std::optional<Attempt> attempt{};
        bool dropped = false;
    };
    struct Reply {
        std::variant<relmoor::wire::ControlReply, CursorAckReply, SessionCommandReply, ToolReply> message;
        Id request;
        StreamId stream;
        Request::BodyCase kind;
        std::optional<AttachmentAddress> attachment;
        bool replayed_open;
        bool finish;
    };
    struct Tool { Attempt ref; std::int64_t stream; bool parked = false, cancel_pending = false; };
    struct Watch { Id id; std::int64_t stream; };
    struct Peer {
        explicit Peer(std::pmr::memory_resource &memory) : pending(&memory), replies(&memory), watches(&memory), tools(&memory) {}
        std::uint64_t id = 0;
        PeerAuthority authority;
        Id instance{};
        bool suspended = false;
        std::size_t reply_cursor = 0;
        std::pmr::vector<Pending> pending;
        std::pmr::deque<Reply> replies;
        std::pmr::vector<Watch> watches;
        std::pmr::vector<Tool> tools;
    };
    static constexpr std::size_t control_limit = 64;
    struct ControlSlot {
        ControlSlot(Io &owner, PgBumpResource &arena) : io(owner), message(arena) {}
        Io &io;
        ControlIngress message;
        ControlSlot *next = nullptr;
    };
    struct CompletionSlot {
        CompletionSlot(Io &owner, PgBumpResource &arena) : io(owner), message(arena) {}
        Io &io;
        RunnerIngress message;
        CompletionSlot *next = nullptr;
    };
    PgBumpResource &arena_;
    PgAllocSetResource wire_memory_;
    PgAllocSetResource peer_memory_;
    // The transport's receive credits and parked record limits bound the
    // leases. Keep stable slots and reuse them after delivery or discard.
    std::pmr::list<ControlSlot> control_slots_;
    ControlSlot *free_controls_ = nullptr;
    std::pmr::list<CompletionSlot> completion_slots_;
    CompletionSlot *free_completions_ = nullptr;
    QuicSession wire_;
    HarnessIdentityLimits limits_;
    IoWork work_;
    const std::uint64_t capabilities_;
    std::uint64_t generation_ = 0;
    bool db_ready_ = false;
    MonoTime now_ = 0;
    Book attachments_;
    std::pmr::vector<Peer> peers_;
    CommandReplyMessages command_replies_;
    relmoor::wire::ControlReply welcome_reply_, status_reply_;
    relmoor::wire::ToolCancel cancel_message_;
    std::span<char> command_scratch_;

    template<class T>
    ReplyDisposition queue_reply(std::uint64_t, std::uint64_t, T &&, std::optional<AttachmentAddress> = {}, bool replayed = false);
    Peer *peer(std::uint64_t) noexcept;
    const Peer *peer(std::uint64_t) const noexcept;
    bool healthy(Peer &);
    void retire_peer(Peer &) noexcept;
    void connected(std::uint64_t, const relmoor::wire::ControlRequest &);
    QuicSession::ParsedControl parse_control(std::string_view);
    QuicSession::ParsedCompletion parse_completion(std::string_view);
    bool can_take(const QuicSession::Notice &) noexcept;
    void consume(QuicSession::Notice &&);
    void control(Peer &, StreamId, const Request &, std::string_view body);
    void terminal(Peer &, StreamId, bool closed);
    bool flush(Peer &);
    void update_attachments();
    void retire_attachment(AttachmentAddress, bool terminal);
    void apply_close(AttachmentAddress, Book::CloseEffect);
};
}
