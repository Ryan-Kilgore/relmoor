#include "owned_handle.hpp"
#include "wire/auth.hpp"
#include "wire/validation.hpp"

#include <openssl/evp.h>

#include <algorithm>
#include <cstring>
#include <memory>

namespace harness::wire {
namespace {
bool primitive_before(const Primitive &a, const Primitive &b) noexcept
{
    return a.action < b.action || (a.action == b.action && a.version < b.version);
}

const char *text(const Id &id) noexcept { return reinterpret_cast<const char *>(id.data()); }
} // namespace

bool authenticate(const relmoor::wire::Hello &hello, const Digest &exporter,
                  const BindingVerifier &row, const relmoor::wire::ServerLimits &limits,
                  std::uint64_t capabilities, relmoor::wire::Welcome &welcome)
{
    constexpr unsigned runner_role = 2;
    const auto roles = hello.roles();
    if (hello.binding_id() != std::string_view(text(row.binding), row.binding.size()) ||
        hello.binding_version() != row.binding_version || hello.pairing_proof().size() != Signature{}.size() ||
        !roles || roles > 3 || (roles & row.roles) != roles || !validation::request_id(hello.instance_id()) ||
        static_cast<unsigned>(hello.primitives_size()) > max_primitives) return false;
    if ((roles & runner_role) && (row.runner == Id{} || row.observer == Id{} ||
        !valid_id(row.runner_incarnation) || !valid_id(row.observer_key_version))) return false;

    std::array<Primitive, max_primitives> requested;
    unsigned count = 0;
    for (const auto &primitive : hello.primitives()) {
        if (primitive.routing_class() != relmoor::wire::ROUTING_CLASS_UNSPECIFIED &&
            primitive.routing_class() != relmoor::wire::EXTERNAL_RUNNER) return false;
        requested[count++] = {primitive.action(), primitive.version()};
    }
    Statement buffer;
    const auto statement = pairing_statement({exporter, row.binding, row.binding_version, roles,
                                              validation::id_of(hello.instance_id()), hello.capabilities(),
                                              std::span(requested).first(count)}, buffer);
    if (statement.empty()) return false;
    Signature signature;
    std::memcpy(signature.data(), hello.pairing_proof().data(), signature.size());
    const harness::OwnedHandle<EVP_PKEY, EVP_PKEY_free> key(
        EVP_PKEY_new_raw_public_key_ex(nullptr, "ED25519", nullptr,
                                     row.pairing_public_key.data(), row.pairing_public_key.size()));
    if (!key || !verify(*key, statement, signature)) return false;

    auto *storage = welcome.unsafe_arena_release_limits();
    welcome.Clear();
    welcome.unsafe_arena_set_allocated_limits(storage);
    welcome.mutable_binding_id()->assign(text(row.binding), row.binding.size());
    welcome.set_binding_version(row.binding_version);
    welcome.set_roles(roles);
    welcome.set_instance_id(hello.instance_id());
    welcome.mutable_owner_id()->assign(text(row.owner), row.owner.size());
    welcome.mutable_workspace_id()->assign(text(row.workspace), row.workspace.size());
    if (roles & runner_role) {
        welcome.mutable_runner_id()->assign(text(row.runner), row.runner.size());
        welcome.set_runner_incarnation(row.runner_incarnation);
        welcome.mutable_observer_id()->assign(text(row.observer), row.observer.size());
        welcome.set_observer_key_version(row.observer_key_version);
        std::size_t at = 0;
        for (auto wanted : std::span(requested).first(count)) {
            while (at < row.allowed.size() && primitive_before(row.allowed[at], wanted)) ++at;
            if (at == row.allowed.size()) break;
            if (primitive_before(wanted, row.allowed[at])) continue;
            auto *primitive = welcome.add_primitives();
            primitive->mutable_action()->assign(wanted.action);
            primitive->set_version(wanted.version);
            primitive->set_routing_class(relmoor::wire::EXTERNAL_RUNNER);
        }
    }
    welcome.set_capabilities(hello.capabilities() & capabilities);
    *welcome.mutable_limits() = limits;
    return true;
}

std::optional<relmoor::wire::Welcome> authenticate(const relmoor::wire::Hello &hello, const Digest &exporter,
    const BindingVerifier &row, const relmoor::wire::ServerLimits &limits, std::uint64_t capabilities)
{
    relmoor::wire::Welcome welcome;
    if (!authenticate(hello, exporter, row, limits, capabilities, welcome)) return {};
    return welcome;
}
} // namespace harness::wire
