#pragma once

#include "relmoor/types.hpp"

#include <openssl/types.h>

#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>

namespace relmoor::wire { class DurableEvent; }

namespace relmoor {

// One per session, retained across attachments. Construct with the last
// locally delivered sequence (throws std::invalid_argument above INT64_MAX).
// Pass decoded, wire-validated events for this session on one owning thread.
class Cursor {
public:
    enum class Result { next, duplicate, gap, conflict };

    explicit Cursor(std::uint64_t delivered = 0);
    Cursor(Cursor &&) noexcept = default;
    Cursor &operator=(Cursor &&) noexcept = default;

    // Only next advances the cursor and should be delivered to the consumer.
    // A duplicate must match a retained fingerprint. A changed or unverifiable
    // retry (including an event at or below the constructor seed) is conflict.
    Result accept(const relmoor::wire::DurableEvent &);
    std::uint64_t delivered() const noexcept { return delivered_; }

private:
    static constexpr std::size_t history_size = 64;
    struct FreeDigestContext {
        void operator()(EVP_MD_CTX *) const noexcept;
    };

    bool fingerprint(const relmoor::wire::DurableEvent &, Digest &) noexcept;

    std::array<Digest, history_size> history_{};
    std::unique_ptr<EVP_MD_CTX, FreeDigestContext> digest_context_;
    std::uint64_t delivered_;
    std::size_t retained_ = 0;
};

// One per active attachment. The argument to due/sent is the highest
// contiguous sequence accepted on that attachment, not the session cursor
// if this attachment is still replaying an earlier prefix. Calls are serial.
class AckWindow {
public:
    using Clock = std::chrono::steady_clock;
    using TimePoint = Clock::time_point;

    // Inactive until begin. A new attachment discards old request/timer state.
    bool begin(std::uint64_t after_sequence) noexcept;

    // Observe the current frontier on delivery and on timer wake. Due after 16
    // unsent events or 16 ms from the first unsent advance. Use monotonic now.
    bool due(std::uint64_t sequence, TimePoint now) noexcept;
    std::optional<TimePoint> deadline() const noexcept;

    // Call only after queue admission of the due request. On refusal don't
    // call sent: the ACK remains due and can be retried on returned credit.
    bool sent(std::uint64_t sequence, TimePoint now) noexcept;

    // Only a successful application reply for this attachment and request
    // may confirm. Match attachment and request ID before calling; the reply
    // carries no cursor. A transport ACK or lost/rejected reply is not success.
    bool confirmed(std::uint64_t sequence) noexcept;

private:
    std::optional<TimePoint> pending_deadline_;
    std::uint64_t observed_ = 0, confirmed_ = 0, in_flight_ = 0;
    bool active_ = false;
};

} // namespace relmoor
