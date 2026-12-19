#pragma once

#include "wire/auth.hpp"
#include "pg/identity.h"
#include "pg/tool.h"

namespace harness::wire {

// Published authority is process-local and holds no provider credential.
// A restart or verifier invalidation never transfers it to another peer.
struct PeerAuthority {
    std::uint64_t generation = 0, stamp = 0;
    HarnessBinding binding{};
    std::array<HarnessToolPrimitive, max_primitives> primitives;
    std::size_t primitive_count = 0;
};

enum class BindingStatus { unavailable, revoked, current };
bool authorize_hello(std::uint64_t generation, const relmoor::wire::Hello &,
    const Digest &exporter, const HarnessIdentityLimits &, std::uint64_t capabilities, PeerAuthority &,
    relmoor::wire::Welcome &);
BindingStatus refresh_authority(std::uint64_t generation, PeerAuthority &) noexcept;
} // namespace harness::wire
