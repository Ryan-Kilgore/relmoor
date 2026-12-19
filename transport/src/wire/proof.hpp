#pragma once

#include "wire/preface.hpp"

#include "owned_handle.hpp"
#include <openssl/evp.h>

namespace harness::wire {
struct Pairing {
    Digest exporter;
    Id binding;
    std::uint64_t version;
    std::uint32_t roles;
    Id instance_id;
    std::uint64_t capabilities;
    std::span<const Primitive> primitives;
};
struct Disposition {
    std::uint32_t outcome, final_sequence;
    std::optional<std::int32_t> exit_code;
    std::optional<std::uint32_t> signal;
    bool truncated;
    std::string_view detail;
};
struct Join {
    Attempt address;
    Id owner, workspace, runner_binding, runner, observer;
    std::uint64_t binding_version, runner_incarnation, observer_key_version;
    Primitive primitive;
    Digest arguments, chunk;
    const Digest *snapshot; // nullptr encodes absence, not an empty digest.
    Disposition disposition;
};
inline constexpr std::size_t max_statement = 4800;
using Statement = std::array<std::uint8_t, max_statement>;
[[nodiscard]] std::span<const std::uint8_t> pairing_statement(const Pairing &, Statement &) noexcept;
[[nodiscard]] std::span<const std::uint8_t> join_statement(const Join &, Statement &) noexcept;

// Incremental digest of one complete, ordered attempt's durable chunks.
class ChunkHasher {
public:
    ChunkHasher() noexcept;
    ~ChunkHasher();
    ChunkHasher(const ChunkHasher &) = delete;
    ChunkHasher &operator=(const ChunkHasher &) = delete;
    [[nodiscard]] bool add(std::uint32_t sequence, std::uint32_t channel, std::span<const std::uint8_t>) noexcept;
    [[nodiscard]] bool finish(Digest &) noexcept;

private:
    OwnedHandle<EVP_MD_CTX, EVP_MD_CTX_free> ctx_;
    std::uint32_t sequence_ = 0;
    std::size_t bytes_ = 0;
    bool live_;
};
[[nodiscard]] bool sign(EVP_PKEY &, std::span<const std::uint8_t>, Signature &) noexcept;
[[nodiscard]] bool verify(EVP_PKEY &, std::span<const std::uint8_t>, const Signature &) noexcept;
} // namespace harness::wire
