#pragma once
#include <google/protobuf/io/zero_copy_stream.h>
#include <openssl/evp.h>
#include <array>
#include <algorithm>
#include <cstdint>
#include <utility>
#include <limits>

namespace relmoor::detail {
// Hash the generated serialization without making another frame-sized copy.
// Protobuf can send large known strings directly; other bytes use this block.
class DigestStream final : public google::protobuf::io::ZeroCopyOutputStream {
public:
    explicit DigestStream(EVP_MD_CTX *context) noexcept : context_(context), good_(context != nullptr) {}

    bool Next(void **data, int *size) noexcept override {
        if (!flush() || written_ > std::numeric_limits<std::int64_t>::max() - static_cast<int>(buffer_.size())) {
            good_ = false;
            return false;
        }
        can_back_up_ = true;
        *data = buffer_.data();
        *size = pending_ = static_cast<int>(buffer_.size());
        return true;
    }
    void BackUp(int count) noexcept override {
        if (!std::exchange(can_back_up_, false) || count < 0 || count > pending_) good_ = false;
        else pending_ -= count;
    }
    std::int64_t ByteCount() const noexcept override { return written_ + pending_; }
    bool AllowsAliasing() const noexcept override { return true; }
    bool WriteAliasedRaw(const void *data, int size) noexcept override {
        return flush() && update(data, size);
    }

    bool finish(std::size_t expected, std::array<std::uint8_t, 32> &digest) noexcept {
        unsigned size = 0;
        const bool complete = flush() && std::cmp_equal(written_, expected);
        good_ = false;
        return complete && EVP_DigestFinal_ex(context_, digest.data(), &size) == 1 && size == digest.size();
    }

private:
    bool flush() noexcept {
        can_back_up_ = false;
        return update(buffer_.data(), std::exchange(pending_, 0));
    }
    bool update(const void *data, int size) noexcept {
        if (size < 0 || (size && !data) || written_ > std::numeric_limits<std::int64_t>::max() - std::max(size, 0))
            good_ = false;
        if (good_ && size != 0) {
            good_ = EVP_DigestUpdate(context_, data, static_cast<std::size_t>(size)) == 1;
            if (good_) written_ += size;
        }
        return good_;
    }

    EVP_MD_CTX *context_;
    std::array<char, 4096> buffer_;
    std::int64_t written_ = 0;
    int pending_ = 0;
    bool can_back_up_ = false;
    bool good_;
};

} // namespace relmoor::detail
