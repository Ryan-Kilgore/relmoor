#pragma once

#include "wire/proof.hpp"
#include "harness.pb.h"

namespace harness::wire {
// View of one public verifier row from a generation-stamped snapshot.
// The caller checks that the generation is still current before publishing
// Welcome or accepting ingress. No database or credential secrets here.
struct BindingVerifier {
    Id binding, owner, workspace, runner, observer;
    std::uint64_t binding_version, runner_incarnation, observer_key_version;
    std::uint32_t roles;
    Digest pairing_public_key;
    std::span<const Primitive> allowed;
};

// Empty result is AUTH_FAILED. The supplied TLS exporter must be derived
// at 1-RTT from the same association, using the binding ID as context.
bool authenticate(const relmoor::wire::Hello &, const Digest &exporter,
                  const BindingVerifier &, const relmoor::wire::ServerLimits &,
                  std::uint64_t supported_capabilities, relmoor::wire::Welcome &);
std::optional<relmoor::wire::Welcome> authenticate(const relmoor::wire::Hello &, const Digest &exporter,
                                       const BindingVerifier &, const relmoor::wire::ServerLimits &,
                                       std::uint64_t supported_capabilities);
} // namespace harness::wire
