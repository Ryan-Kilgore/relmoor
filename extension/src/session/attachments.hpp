#pragma once

#include "wire/preface.hpp"

#include <algorithm>
#include <cstdint>
#include <expected>
#include <limits>
#include <memory_resource>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace harness::wire {

// I/O-thread attachment book. A DB reply is scoped to the DB generation
// and to a slot incarnation, never just a session or native stream number.
struct AttachmentAddress {
    std::uint64_t db_generation = 0, association = 0, incarnation = 0;
    std::uint32_t slot = 0;
    bool operator==(const AttachmentAddress &) const = default;
};

template<class CachedReply = std::monostate> requires std::is_trivially_copyable_v<CachedReply>
class AttachmentBook {
    struct Pending {};
    struct Provisional {
        Id session, id;
        std::uint64_t after_sequence, sent, reply_end, deadline;
        CachedReply reply;
    };
    struct Active {
        Id session, id;
        std::uint64_t after_sequence, sent;
        CachedReply reply;
    };
    struct Closing { Id session, id; };

public:
    static constexpr std::size_t correlations_per_peer = 256;
    static constexpr std::uint64_t binding_timeout_ns = 5'000'000'000ULL;

    struct Slot {
        AttachmentAddress address;
        std::int64_t stream;
        std::variant<Pending, Provisional, Active, Closing> phase;
    };
    struct Available {};
    struct PendingRetry {};
    struct AttachedRetry {
        AttachmentAddress address;
        std::int64_t stream;
        // Borrowed until the slot next changes phase or is released.
        const CachedReply &reply;
    };
    struct Detached {};
    struct Changed {};
    struct Unavailable {};
    using RetryResult = std::variant<Available, PendingRetry, AttachedRetry, Detached, Changed, Unavailable>;
    struct CloseEffect {
        std::int64_t stream = -1;
        bool detach_escrow = false, close_escrow = false, park_stream = false;
    };
    struct DeliveryTarget { std::int64_t stream; };
    enum class DurableCheck { retired, blocked, gap };

    AttachmentBook(unsigned slots, unsigned peers, std::pmr::memory_resource &memory)
        : slots_(slots, &memory), peers_(&memory)
    {
        peers_.reserve(peers);
        for (unsigned i = 0; i < peers; ++i)
            peers_.emplace_back(memory).correlations.reserve(correlations_per_peer);
    }

    [[nodiscard]] bool connect(std::uint64_t association) noexcept
    {
        if (!association || peer(association)) return false;
        const auto free = std::ranges::find(peers_, 0, &Peer::association);
        if (free == peers_.end()) return false;
        free->association = association;
        return true;
    }

    [[nodiscard]] RetryResult retry(std::uint64_t association, const Id &request, const Digest &digest) const noexcept
    {
        const auto *p = peer(association);
        if (!p) return Unavailable{};
        const auto it = std::ranges::find(p->correlations, request, &Correlation::request);
        if (it == p->correlations.end()) {
            if (p->correlations.size() == correlations_per_peer || in_use_ == slots_.size() ||
                next_incarnation_ == std::numeric_limits<std::uint64_t>::max()) return Unavailable{};
            return Available{};
        }
        if (it->digest != digest) return Changed{};
        if (it->retired) return Detached{};
        const auto *slot = get(it->address);
        if (!slot) return Unavailable{};
        if (std::holds_alternative<Pending>(slot->phase)) return PendingRetry{};
        if (const auto *provisional = std::get_if<Provisional>(&slot->phase))
            return AttachedRetry{slot->address, slot->stream, provisional->reply};
        if (const auto *active = std::get_if<Active>(&slot->phase))
            return AttachedRetry{slot->address, slot->stream, active->reply};
        return Detached{};
    }

    [[nodiscard]] std::optional<AttachmentAddress> reserve(std::uint64_t generation, std::uint64_t association,
        const Id &request, const Digest &digest, std::int64_t stream)
    {
        if (!generation || stream <= 0 || (stream & 3) ||
            !std::holds_alternative<Available>(retry(association, request, digest))) return {};
        auto *p = peer(association);
        const auto free = std::ranges::find_if(slots_, [](const auto &slot) { return !slot; });
        if (free == slots_.end()) return {};
        const AttachmentAddress address{generation, association, ++next_incarnation_,
                                        static_cast<std::uint32_t>(free - slots_.begin())};
        p->correlations.push_back({request, digest, address});
        free->emplace(Slot{address, stream, Pending{}});
        ++in_use_;
        return address;
    }

    [[nodiscard]] bool can_publish(AttachmentAddress address, std::int64_t stream) const noexcept
    {
        const auto *slot = get(address);
        return slot && slot->stream == stream && std::holds_alternative<Pending>(slot->phase);
    }

    [[nodiscard]] bool publish(AttachmentAddress address, const Id &session, const Id &attachment,
        std::uint64_t cursor, std::uint64_t reply_end, std::uint64_t now, const CachedReply &reply) noexcept
    {
        auto *slot = get(address);
        if (!slot || !std::holds_alternative<Pending>(slot->phase) || session == Id{} || attachment == Id{} ||
            cursor > signed_max || !reply_end ||
            now > std::numeric_limits<std::uint64_t>::max() - binding_timeout_ns) return false;
        slot->phase.template emplace<Provisional>(
            session, attachment, cursor, cursor, reply_end, now + binding_timeout_ns, reply);
        return true;
    }

    [[nodiscard]] CloseEffect close(AttachmentAddress address, bool stream_terminal) noexcept
    {
        auto *slot = get(address);
        if (!slot) return {};
        const auto stream = slot->stream;
        if (std::holds_alternative<Pending>(slot->phase)) {
            auto *p = peer(address.association);
            std::erase_if(p->correlations, [&](const auto &entry) { return entry.address == address; });
            release(address);
            return {stream, false, true, !stream_terminal};
        }
        const bool detached = retire(*slot);
        if (stream_terminal) release(address);
        return {stream, detached, stream_terminal, detached && !stream_terminal};
    }

    [[nodiscard]] std::optional<AttachmentAddress> detach_stream(std::uint64_t association, const Id &session,
        const Id &attachment, std::int64_t stream) noexcept
    {
        const auto address = find_binding(association, session, attachment, stream);
        if (!address || !retire(*get(*address))) return {};
        return address;
    }

    template<class BeforeRelease> void disconnect(std::uint64_t association, BeforeRelease &&before_release) noexcept
    {
        auto *p = peer(association);
        if (!p) return;
        for (const auto &slot : slots_)
            if (slot && slot->address.association == association) before_release(slot->address);
        for (const auto &slot : slots_)
            if (slot && slot->address.association == association) release(slot->address);
        p->correlations.clear();
        p->association = 0;
    }

    template<class AckQuery, class OnExpired>
    void sweep_provisional(std::uint64_t now, AckQuery &&stream_ack, OnExpired &&on_expired)
        noexcept(std::is_nothrow_invocable_v<AckQuery &, const std::uint64_t &, const std::int64_t &> &&
                 std::is_nothrow_invocable_v<OnExpired &, const AttachmentAddress &, CloseEffect>)
    {
        for (auto &slot : slots_) {
            auto *binding = slot ? std::get_if<Provisional>(&slot->phase) : nullptr;
            if (!binding) continue;
            const auto address = slot->address;
            const auto ack = stream_ack(address.association, std::as_const(slot->stream));
            if (ack && *ack >= binding->reply_end) {
                // Construct before emplace invalidates the provisional fields.
                const Active active{binding->session, binding->id, binding->after_sequence, binding->sent, binding->reply};
                slot->phase.template emplace<Active>(active);
            } else if (now >= binding->deadline) {
                on_expired(address, close(address, false));
            }
        }
    }

    [[nodiscard]] std::optional<std::uint64_t> next_deadline() const noexcept
    {
        std::optional<std::uint64_t> deadline;
        for (const auto &slot : slots_)
            if (const auto *binding = slot ? std::get_if<Provisional>(&slot->phase) : nullptr;
                binding && (!deadline || binding->deadline < *deadline)) deadline = binding->deadline;
        return deadline;
    }

    [[nodiscard]] bool has_bound_stream(std::uint64_t association, std::int64_t stream) const noexcept
    {
        return std::ranges::any_of(slots_, [&](const auto &slot) {
            return slot && slot->address.association == association && slot->stream == stream &&
                !std::holds_alternative<Pending>(slot->phase);
        });
    }

    [[nodiscard]] std::optional<std::pair<AttachmentAddress, std::uint64_t>> validate_cursor(std::uint64_t association,
        const Id &session, const Id &attachment, std::int64_t stream, std::uint64_t sequence) const noexcept
    {
        const auto address = find_binding(association, session, attachment, stream);
        if (!address) return {};
        const auto sent = *sent_cursor(*get(*address));
        if (sequence > sent) return {};
        return std::pair{*address, sent};
    }

    [[nodiscard]] std::expected<DeliveryTarget, DurableCheck> prepare_durable(AttachmentAddress address,
        std::uint64_t sequence) const noexcept
    {
        const auto *slot = get(address);
        if (!slot || std::holds_alternative<Closing>(slot->phase)) return std::unexpected(DurableCheck::retired);
        const auto *sent = sent_cursor(*slot);
        if (!sent) return std::unexpected(DurableCheck::blocked);
        if (sequence != *sent + 1) return std::unexpected(DurableCheck::gap);
        if (!valid_id(sequence)) return std::unexpected(DurableCheck::blocked);
        return DeliveryTarget{slot->stream};
    }

    [[nodiscard]] bool record_sent(AttachmentAddress address, std::uint64_t sequence) noexcept
    {
        if (!prepare_durable(address, sequence)) return false;
        *sent_cursor(*get(address)) = sequence;
        return true;
    }

    [[nodiscard]] std::optional<std::int64_t> preview_stream(AttachmentAddress address,
        std::uint64_t expected_latest) const noexcept
    {
        const auto *slot = get(address);
        const auto *active = slot ? std::get_if<Active>(&slot->phase) : nullptr;
        if (!active || active->sent != expected_latest) return {};
        return slot->stream;
    }

    [[nodiscard]] std::optional<AttachmentAddress> find_stream(std::uint64_t association, std::int64_t stream) const noexcept
    {
        for (const auto &slot : slots_)
            if (slot && slot->address.association == association && slot->stream == stream) return slot->address;
        return {};
    }

    unsigned in_use() const noexcept { return in_use_; }

private:
    struct Correlation {
        Id request;
        Digest digest;
        AttachmentAddress address;
        bool retired = false;
    };
    struct Peer {
        std::uint64_t association = 0;
        explicit Peer(std::pmr::memory_resource &memory) : correlations(&memory) {}
        std::pmr::vector<Correlation> correlations;
    };
    std::pmr::vector<std::optional<Slot>> slots_;
    std::pmr::vector<Peer> peers_;
    std::uint64_t next_incarnation_ = 0;
    unsigned in_use_ = 0;

    const Peer *peer(std::uint64_t association) const noexcept
    {
        if (!association) return nullptr;
        const auto p = std::ranges::find(peers_, association, &Peer::association);
        return p == peers_.end() ? nullptr : &*p;
    }

    Peer *peer(std::uint64_t association) noexcept
    {
        return const_cast<Peer *>(std::as_const(*this).peer(association));
    }

    const Slot *get(AttachmentAddress address) const noexcept
    {
        if (address.slot >= slots_.size()) return nullptr;
        const auto &slot = slots_[address.slot];
        return slot && slot->address == address ? &*slot : nullptr;
    }

    Slot *get(AttachmentAddress address) noexcept
    {
        return const_cast<Slot *>(std::as_const(*this).get(address));
    }

    template<class S>
    static auto sent_cursor(S &slot) noexcept -> decltype(&std::get<Provisional>(slot.phase).sent)
    {
        if (auto *binding = std::get_if<Provisional>(&slot.phase)) return &binding->sent;
        if (auto *binding = std::get_if<Active>(&slot.phase)) return &binding->sent;
        return nullptr;
    }

    std::optional<AttachmentAddress> find_binding(std::uint64_t association, const Id &session,
        const Id &attachment, std::int64_t stream) const noexcept
    {
        if (attachment == Id{}) return {};
        const auto matches = [&](const auto *binding) {
            return binding && binding->session == session && binding->id == attachment;
        };
        for (const auto &slot : slots_) {
            if (!slot || slot->address.association != association) continue;
            if (matches(std::get_if<Provisional>(&slot->phase)) || matches(std::get_if<Active>(&slot->phase))) {
                if (slot->stream == stream) return slot->address;
                return {};
            }
        }
        return {};
    }

    bool retire(Slot &slot) noexcept
    {
        Closing closing;
        if (const auto *binding = std::get_if<Provisional>(&slot.phase)) closing = {binding->session, binding->id};
        else if (const auto *active = std::get_if<Active>(&slot.phase)) closing = {active->session, active->id};
        else return false;
        auto *p = peer(slot.address.association);
        const auto correlation = std::ranges::find(p->correlations, slot.address, &Correlation::address);
        correlation->retired = true;
        slot.phase.template emplace<Closing>(closing);
        return true;
    }

    void release(AttachmentAddress address) noexcept
    {
        slots_[address.slot].reset();
        --in_use_;
    }
};

using Attachments = AttachmentBook<>;
}
