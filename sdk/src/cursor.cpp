#include "relmoor/cursor.hpp"
#include "wire/preface.hpp"

#include "harness.pb.h"

#include <google/protobuf/io/coded_stream.h>
#include "digest_stream.hpp"
#include <openssl/evp.h>

#include <stdexcept>
#include <utility>

namespace relmoor {
namespace {
namespace w = harness::wire;

constexpr std::uint64_t ack_count = 16;
constexpr auto ack_delay = std::chrono::ceil<AckWindow::Clock::duration>(std::chrono::milliseconds{16});
} // namespace

Cursor::Cursor(std::uint64_t delivered) : delivered_(delivered) {
    if (delivered > w::signed_max) throw std::invalid_argument("cursor exceeds INT64_MAX");
}

void Cursor::FreeDigestContext::operator()(EVP_MD_CTX *context) const noexcept { EVP_MD_CTX_free(context); }

bool Cursor::fingerprint(const relmoor::wire::DurableEvent &event, w::Digest &digest) noexcept {
    const auto size = event.ByteSizeLong();
    if (size > w::max_body) return false;

    const auto *algorithm = digest_context_ ? nullptr : EVP_sha256();
    if (!digest_context_) digest_context_.reset(EVP_MD_CTX_new());
    // Reinitialize with the same fetched algorithm and provider context after
    // Final_ex. Passing EVP_sha256() each time would re-fetch it on OpenSSL 3.
    if (!digest_context_ || EVP_DigestInit_ex(digest_context_.get(), algorithm, nullptr) != 1) {
        digest_context_.reset();
        return false;
    }

    detail::DigestStream stream(digest_context_.get());
    {
        google::protobuf::io::CodedOutputStream output(&stream);
        output.SetSerializationDeterministic(true);
        output.EnableAliasing(true);
        // Includes generated presence, metadata, and Lite's retained unknown
        // fields, including future oneof variants. This is not a wire proof.
        event.SerializeWithCachedSizes(&output);
    } // Trim the final buffer before hashing its used prefix.
    return stream.finish(size, digest);
}

Cursor::Result Cursor::accept(const relmoor::wire::DurableEvent &event) {
    const auto sequence = event.sequence();
    if (!w::valid_id(sequence)) return Result::conflict;

    const bool advancing = sequence > delivered_;
    if (advancing) {
        if (sequence != delivered_ + 1) return Result::gap;
    } else if (delivered_ - sequence >= retained_) {
        return Result::conflict;
    }

    w::Digest digest;
    if (!fingerprint(event, digest)) return Result::conflict;
    auto &entry = history_[sequence % history_.size()];
    if (!advancing) return entry == digest ? Result::duplicate : Result::conflict;

    entry = digest;
    delivered_ = sequence;
    if (retained_ < history_.size()) ++retained_;
    return Result::next;
}

bool AckWindow::begin(std::uint64_t after_sequence) noexcept {
    if (after_sequence > w::signed_max) return false;
    active_ = true;
    observed_ = confirmed_ = after_sequence;
    in_flight_ = 0;
    pending_deadline_.reset();
    return true;
}

bool AckWindow::due(std::uint64_t sequence, TimePoint now) noexcept {
    if (!active_ || sequence < observed_ || sequence > w::signed_max) return false;
    if (sequence > observed_) {
        const auto base = in_flight_ ? in_flight_ : confirmed_;
        if (observed_ == base && now <= TimePoint::max() - ack_delay) pending_deadline_ = now + ack_delay;
        if (sequence - base >= ack_count && (!pending_deadline_ || now < *pending_deadline_))
            pending_deadline_ = now;
        observed_ = sequence;
    }
    return !in_flight_ && pending_deadline_ && now >= *pending_deadline_;
}

std::optional<AckWindow::TimePoint> AckWindow::deadline() const noexcept {
    return in_flight_ ? std::nullopt : pending_deadline_;
}

bool AckWindow::sent(std::uint64_t sequence, TimePoint now) noexcept {
    if (in_flight_ || sequence != observed_ || !pending_deadline_ || now < *pending_deadline_) return false;
    in_flight_ = sequence;
    pending_deadline_.reset();
    return true;
}

bool AckWindow::confirmed(std::uint64_t sequence) noexcept {
    if (!in_flight_ || sequence != in_flight_) return false;
    confirmed_ = sequence;
    in_flight_ = 0;
    return true;
}

} // namespace relmoor
