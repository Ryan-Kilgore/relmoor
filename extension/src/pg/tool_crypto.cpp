#include "owned_handle.hpp"
#include "pg/tool.h"
#include "pg/identity.h"
#include "wire/proof.hpp"

#include <openssl/evp.h>

#include <algorithm>

namespace {
using namespace harness::wire;

template <std::size_t N>
std::array<std::uint8_t, N> bytes(const std::uint8_t (&source)[N]) noexcept
{
    std::array<std::uint8_t, N> result;
    std::copy_n(source, N, result.begin());
    return result;
}
} // namespace

// No PostgreSQL calls or exceptions while holding EVP resources.
extern "C" bool
harness_tool_verify(const HarnessBinding *binding, const HarnessToolRef *ref,
                    const HarnessToolPrimitive *primitive, const std::uint8_t (*arguments)[32],
                    const std::uint8_t (*snapshot)[32], const HarnessToolCompletion *completion)
{
    using namespace harness::wire;
    const auto snapshot_digest = snapshot ? bytes(*snapshot) : Digest{};
    const Join join{
        .address = {bytes(ref->session), ref->execution, ref->operation, ref->attempt,
                    ref->generation, bytes(ref->nonce)},
        .owner = bytes(binding->owner), .workspace = bytes(binding->workspace),
        .runner_binding = bytes(binding->binding_id), .runner = bytes(binding->runner_id),
        .observer = bytes(binding->observer_id),
        .binding_version = binding->binding_version, .runner_incarnation = binding->runner_incarnation,
        .observer_key_version = binding->observer_key_version,
        .primitive = {primitive->action, primitive->version},
        .arguments = bytes(*arguments), .chunk = bytes(completion->chunk_sha256),
        .snapshot = snapshot ? &snapshot_digest : nullptr,
        .disposition = {
            completion->outcome, completion->final_sequence,
            completion->has_exit_code ? std::optional{completion->exit_code} : std::nullopt,
            completion->has_signal ? std::optional{completion->signal} : std::nullopt,
            completion->truncated, {completion->detail ? completion->detail : "", completion->detail_size},
        },
    };
    Statement storage;
    const auto statement = join_statement(join, storage);
    if (statement.empty()) return false;
    harness::OwnedHandle<EVP_PKEY, EVP_PKEY_free> key(EVP_PKEY_new_raw_public_key(
        EVP_PKEY_ED25519, nullptr, binding->observer_key, sizeof binding->observer_key));
    return key && verify(*key, statement, bytes(completion->signature));
}
