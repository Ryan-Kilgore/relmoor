#include "session/authority.hpp"

#include <algorithm>
#include <cstring>

namespace harness::wire {
namespace {
template <std::size_t N>
std::array<std::uint8_t, N> bytes(const std::uint8_t (&data)[N]) noexcept
{
    std::array<std::uint8_t, N> out;
    std::memcpy(out.data(), data, N);
    return out;
}

bool same_authority(const PeerAuthority &peer, const HarnessBinding &b) noexcept
{
    const auto &a = peer.binding;
    if (a.binding_version != b.binding_version || a.runner_incarnation != b.runner_incarnation ||
        a.observer_key_version != b.observer_key_version || a.visibility_scope != b.visibility_scope ||
        (a.role_mask & b.role_mask) != a.role_mask || bytes(a.owner) != bytes(b.owner) ||
        bytes(a.workspace) != bytes(b.workspace) || bytes(a.pairing_key) != bytes(b.pairing_key) ||
        bytes(a.runner_id) != bytes(b.runner_id) || bytes(a.observer_id) != bytes(b.observer_id) ||
        bytes(a.observer_key) != bytes(b.observer_key) || bytes(a.credential_id) != bytes(b.credential_id) ||
        b.primitive_count > max_primitives) return false;
    for (unsigned i = 0, at = 0; i < peer.primitive_count; ++i) {
        const auto &want = peer.primitives[i];
        while (at < b.primitive_count) {
            const auto &p = b.primitives[at];
            const auto comp = std::strcmp(p.action, want.action);
            if (comp > 0 || (!comp && p.version >= want.version)) break;
            ++at;
        }
        if (at == b.primitive_count || std::strcmp(b.primitives[at].action, want.action) ||
            b.primitives[at].version != want.version) return false;
    }
    return true;
}
} // namespace

bool authorize_hello(std::uint64_t generation, const relmoor::wire::Hello &hello, const Digest &exporter,
    const HarnessIdentityLimits &limits, std::uint64_t capabilities, PeerAuthority &peer, relmoor::wire::Welcome &welcome)
{
    if (hello.binding_id().size() != Id{}.size()) return false;
    HarnessBinding row;
    std::uint64_t stamp;
    const auto *binding = reinterpret_cast<const std::uint8_t *>(hello.binding_id().data());
    if (!harness_identity_lookup(generation, binding, &row, &stamp) || row.primitive_count > max_primitives)
        return false;
    std::array<Primitive, max_primitives> allowed;
    for (unsigned i = 0; i < row.primitive_count; ++i)
        allowed[i] = {row.primitives[i].action, row.primitives[i].version};
    BindingVerifier verifier{bytes(row.binding_id), bytes(row.owner), bytes(row.workspace), bytes(row.runner_id),
                             bytes(row.observer_id), row.binding_version, row.runner_incarnation,
                             row.observer_key_version, row.role_mask, bytes(row.pairing_key),
                             std::span(allowed).first(row.primitive_count)};
    relmoor::wire::ServerLimits advertised;
    advertised.set_max_frame_bytes(max_body);
    advertised.set_max_attachments(limits.attachments);
    advertised.set_max_preview_bytes(max_preview);
    advertised.set_max_chunk_bytes(max_chunk);
    advertised.set_max_active_associations(limits.active_associations);
    advertised.set_max_draining_associations(limits.draining_associations);
    advertised.set_max_active_tool_exchanges(limits.tool_exchanges);
    if (!authenticate(hello, exporter, verifier, advertised, capabilities, welcome) ||
        !harness_identity_current(generation, stamp)) return false;
    peer.generation = generation;
    peer.stamp = stamp;
    peer.binding = row;
    peer.binding.role_mask = welcome.roles();
    peer.primitive_count = 0;
    for (const auto &primitive : welcome.primitives()) {
        auto &p = peer.primitives[peer.primitive_count++];
        std::memcpy(p.action, primitive.action().data(), primitive.action().size());
        p.action[primitive.action().size()] = 0;
        p.version = primitive.version();
    }
    return true;
}

BindingStatus refresh_authority(std::uint64_t generation, PeerAuthority &peer) noexcept
{
    if (!peer.generation || generation != peer.generation) return BindingStatus::revoked;
    if (harness_identity_current(generation, peer.stamp)) return BindingStatus::current;
    std::uint64_t stamp, current;
    if (!harness_identity_stamp(generation, &stamp)) return BindingStatus::unavailable;
    HarnessBinding row;
    if (!harness_identity_lookup(generation, peer.binding.binding_id, &row, &current))
        return harness_identity_current(generation, stamp) ? BindingStatus::revoked : BindingStatus::unavailable;
    if (!harness_identity_current(generation, current)) return BindingStatus::unavailable;
    if (!same_authority(peer, row)) return BindingStatus::revoked;
    peer.stamp = current;
    return BindingStatus::current;
}
} // namespace harness::wire
