#include "owned_handle.hpp"
#include "provider/identity.hpp"
#include "provider/validation.hpp"
#include "util/json.hpp"
#include <openssl/bn.h>
#include <openssl/core_names.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/param_build.h>
#include <openssl/params.h>
#include <openssl/rsa.h>
#include <algorithm>
#include <chrono>
#include <memory>
namespace harness::provider_internal {
namespace {
constexpr std::string_view issuer = "https://auth.openai.com";
constexpr std::size_t max_control_response = 256 * 1024;
std::pmr::string decode_base64url(std::string_view s, std::pmr::memory_resource &memory) {
    std::pmr::string decoded(&memory);
    if (s.empty() || s.size() % 4 == 1 || s.size() > 64 * 1024) return decoded;
    std::pmr::string encoded(&memory);
    encoded.reserve((s.size() + 3) & ~std::size_t(3));
    for (char c : s) {
        if (c == '-') c = '+';
        else if (c == '_') c = '/';
        else if (!alnum(c)) return decoded;
        encoded.push_back(c);
    }
    const unsigned padding = (4 - encoded.size() % 4) % 4;
    encoded.append(padding, '=');
    decoded.resize(encoded.size() / 4 * 3);
    const int count = EVP_DecodeBlock(reinterpret_cast<unsigned char *>(decoded.data()),
                                      reinterpret_cast<const unsigned char *>(encoded.data()), encoded.size());
    if (count < 0 || static_cast<unsigned>(count) < padding) decoded.clear();
    else decoded.resize(static_cast<unsigned>(count) - padding);
    return decoded;
}

} // namespace
std::optional<Identity> verify_identity(json::Pool &pool, std::string_view token, std::string_view key_document,
                                        std::string_view client, std::string_view nonce, std::pmr::memory_resource &memory) {
    const auto first = token.find('.');
    if (first == token.npos) return {};
    const auto second = token.find('.', first + 1);
    if (second == token.npos) return {};
    const auto header = pool.read(decode_base64url(token.substr(0, first), memory), 48 * 1024);
    const auto key_id = json::text(header, "kid");
    if (json::text(header, "alg") != "RS256" || !opaque(key_id, 256) || json::member(header, "crit")) return {};
    // Keep only the validated key ID across the next read of the shared arena.
    char key_id_copy[256];
    std::ranges::copy(key_id, key_id_copy);
    const std::string_view kid(key_id_copy, key_id.size());
    const auto signature = decode_base64url(token.substr(second + 1), memory);
    if (signature.empty()) return {};
    const auto keys = json::member(pool.read(key_document, max_control_response), "keys");
    if (!keys.is_array()) return {};
    json::Value jwk;
    for (const auto candidate : json::Array{keys}) {
        if (json::text(candidate, "kid") != kid || json::text(candidate, "kty") != "RSA") continue;
        if (jwk) return {};
        jwk = candidate;
    }
    if (!jwk) return {};
    const auto use = json::member(jwk, "use");
    const auto alg = json::member(jwk, "alg");
    if ((use && json::string(use) != "sig") || (alg && json::string(alg) != "RS256")) return {};
    const auto modulus = decode_base64url(json::text(jwk, "n"), memory);
    const auto exponent = decode_base64url(json::text(jwk, "e"), memory);
    if (modulus.size() < 256 || modulus.size() > 1024 || exponent.empty() || exponent.size() > 8) return {};
    const harness::OwnedHandle<BIGNUM, BN_free> n(
        BN_bin2bn(reinterpret_cast<const unsigned char *>(modulus.data()), modulus.size(), nullptr));
    const harness::OwnedHandle<BIGNUM, BN_free> e(
        BN_bin2bn(reinterpret_cast<const unsigned char *>(exponent.data()), exponent.size(), nullptr));
    const harness::OwnedHandle<OSSL_PARAM_BLD, OSSL_PARAM_BLD_free> builder(OSSL_PARAM_BLD_new());
    if (!n || !e || !builder || BN_num_bits(n.get()) < 2048 || !BN_is_odd(e.get()) || BN_is_one(e.get()) ||
        OSSL_PARAM_BLD_push_BN(builder.get(), OSSL_PKEY_PARAM_RSA_N, n.get()) != 1 ||
        OSSL_PARAM_BLD_push_BN(builder.get(), OSSL_PKEY_PARAM_RSA_E, e.get()) != 1) return {};
    const harness::OwnedHandle<OSSL_PARAM, OSSL_PARAM_free> params(OSSL_PARAM_BLD_to_param(builder.get()));
    const harness::OwnedHandle<EVP_PKEY_CTX, EVP_PKEY_CTX_free> rsa(
        EVP_PKEY_CTX_new_from_name(nullptr, "RSA", nullptr));
    EVP_PKEY *raw = nullptr;
    if (!params || !rsa || EVP_PKEY_fromdata_init(rsa.get()) != 1 ||
        EVP_PKEY_fromdata(rsa.get(), &raw, EVP_PKEY_PUBLIC_KEY, params.get()) != 1) return {};
    const harness::OwnedHandle<EVP_PKEY, EVP_PKEY_free> pkey(raw);
    const harness::OwnedHandle<EVP_MD_CTX, EVP_MD_CTX_free> digest(EVP_MD_CTX_new());
    EVP_PKEY_CTX *verify = nullptr;
    if (!digest || EVP_DigestVerifyInit(digest.get(), &verify, EVP_sha256(), nullptr, pkey.get()) != 1 ||
        EVP_PKEY_CTX_set_rsa_padding(verify, RSA_PKCS1_PADDING) != 1 ||
        EVP_DigestVerify(digest.get(), reinterpret_cast<const unsigned char *>(signature.data()), signature.size(),
                         reinterpret_cast<const unsigned char *>(token.data()), second) != 1) return {};
    const auto claims = pool.read(decode_base64url(token.substr(first + 1, second - first - 1), memory), 48 * 1024);
    if (!claims.is_object()) return {};
    const auto azp_field = json::member(claims, "azp");
    const auto azp = json::string(azp_field).value_or(std::string_view{});
    const auto aud = json::member(claims, "aud");
    if (aud.is_array()) {
        const json::Array audience{aud};
        unsigned matches = 0;
        for (const auto item : audience)
            matches += json::string(item) == client;
        if (matches != 1 || (audience.size() != 1 && azp != client)) return {};
    } else if (json::string(aud) != client) return {};
    const auto now = unix_time();
    const auto subject = json::text(claims, "sub");
    const auto issued = json::integer<std::uint64_t>(claims, "iat").value_or(0);
    if (const auto nbf = json::member(claims, "nbf")) {
        const auto nbf_text = json::number(nbf);
        if (nbf_text.empty() || !provider_validation::not_before(nbf_text, now)) return {};
    }
    if (json::text(claims, "iss") != issuer || (azp_field && azp != client) ||
        json::integer<std::uint64_t>(claims, "exp").value_or(0) <= now || issued == 0 || issued > now + 5 ||
        !equal_secret(nonce, json::text(claims, "nonce")) || !opaque(subject, 1024)) return {};
    const auto email = json::text(claims, "email");
    return Identity{subject, json::boolean(claims, "email_verified").value_or(false) && displayable(email, 254)
        ? email : std::string_view{}};
}

} // namespace harness::provider_internal
