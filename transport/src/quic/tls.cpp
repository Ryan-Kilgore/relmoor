#include "quic/tls.hpp"

#include <openssl/pem.h>
#include <openssl/rand.h>
#include <openssl/x509v3.h>

#include <cstdlib>
#include <cstring>
#include <limits>
#include <memory>

namespace harness {
namespace {
// Never override a failed chain verification. Picotls configures the OpenSSL
// IP SAN/hostname check from the verification identity, with IP SNI omitted.
int verify_san(ptls_openssl_override_verify_certificate_t *, ptls_t *tls, int result, int verify_error,
               X509 *leaf, STACK_OF(X509) *) noexcept
{
    if (result != 0)
        return verify_error == X509_V_ERR_IP_ADDRESS_MISMATCH ? PTLS_ALERT_BAD_CERTIFICATE : result;
    const auto *host = ptls_get_server_name(tls);
    if (!host || !leaf) return PTLS_ALERT_BAD_CERTIFICATE;
    if (ptls_server_name_is_ipaddr(host))
        return X509_check_ip_asc(leaf, host, 0) == 1 ? 0 : PTLS_ALERT_BAD_CERTIFICATE;
    constexpr auto flags = X509_CHECK_FLAG_NEVER_CHECK_SUBJECT | X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS;
    return X509_check_host(leaf, host, 0, flags, nullptr) == 1 ? 0 : PTLS_ALERT_BAD_CERTIFICATE;
}

ptls_openssl_override_verify_certificate_t require_san{verify_san};

int new_id(ngtcp2_conn *, ngtcp2_cid *cid, ngtcp2_stateless_reset_token *token, std::size_t size, void *) noexcept
{
    return quic_random_cid(*cid, size) && quic_random_bytes(token->data) ? 0 : NGTCP2_ERR_CALLBACK_FAILURE;
}

void random_for_quic(std::uint8_t *out, std::size_t size, const ngtcp2_rand_ctx *) noexcept
{
    ptls_openssl_random_bytes(out, size);
}
} // namespace

int QuicTlsContext::select_alpn(ptls_on_client_hello_t *callback, ptls_t *tls,
                                ptls_on_client_hello_parameters_t *hello) noexcept
{
    const auto &choice = *reinterpret_cast<const Alpn *>(callback);
    for (std::size_t i = 0; i < hello->negotiated_protocols.count; ++i) {
        const auto &offer = hello->negotiated_protocols.list[i];
        if (offer.len == choice.length && std::memcmp(offer.base, choice.bytes.data(), offer.len) == 0)
            return ptls_set_negotiated_protocol(tls, choice.bytes.data(), choice.length) == 0 ?
                0 : PTLS_ALERT_INTERNAL_ERROR;
    }
    return PTLS_ALERT_NO_APPLICATION_PROTOCOL;
}

QuicTlsContext::QuicTlsContext(std::string_view alpn) noexcept
{
    if (!alpn.empty() && alpn.size() <= alpn_.bytes.size() && alpn.find('\0') == std::string_view::npos) {
        std::memcpy(alpn_.bytes.data(), alpn.data(), alpn.size());
        alpn_.length = alpn.size();
    }
    context_.random_bytes = ptls_openssl_random_bytes;
    context_.get_time = &ptls_get_time;
    context_.key_exchanges = ptls_openssl_key_exchanges;
    context_.cipher_suites = ptls_openssl_cipher_suites;
    context_.use_exporter = 1;
}

QuicTlsContext::~QuicTlsContext()
{
    if (signing_.key) ptls_openssl_dispose_sign_certificate(&signing_);
    if (verification_.cert_store) ptls_openssl_dispose_verify_certificate(&verification_);
    for (std::size_t i = 0; i < context_.certificates.count; ++i)
        std::free(context_.certificates.list[i].base);
    std::free(context_.certificates.list);
}

const char *QuicTlsContext::listen(const char *chain, const char *key) noexcept
{
    if (alpn().empty()) return "Invalid QUIC ALPN";
    if (ngtcp2_crypto_picotls_configure_server_context(&context_) != 0)
        return "Configuring QUIC server TLS failed";
    // The ngtcp2 context helper sets this to UINT32_MAX. Product contexts
    // do not issue tickets or install any session/PSK callbacks either.
    context_.max_early_data_size = 0;
    context_.on_client_hello = &alpn_.callback;
    if (ptls_load_certificates(&context_, chain) != 0 || !context_.certificates.count)
        return "Loading QUIC TLS certificate chain failed";
    const std::unique_ptr<BIO, decltype(&BIO_free)> input(BIO_new_file(key, "rb"), BIO_free);
    const std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> private_key(
        input ? PEM_read_bio_PrivateKey(input.get(), nullptr, [](char *, int, int, void *) { return 0; }, nullptr) : nullptr,
        EVP_PKEY_free);
    if (!private_key) return "Loading QUIC TLS private key failed";
    const auto &certificate = context_.certificates.list[0];
    const unsigned char *cursor = certificate.base;
    const std::unique_ptr<X509, decltype(&X509_free)> leaf(d2i_X509(nullptr, &cursor, certificate.len), X509_free);
    if (!leaf || X509_check_private_key(leaf.get(), private_key.get()) != 1)
        return "QUIC TLS private key does not match the certificate";
    if (ptls_openssl_init_sign_certificate(&signing_, private_key.get()) != 0)
        return "Initializing QUIC TLS signing failed";
    context_.sign_certificate = &signing_.super;
    return nullptr;
}

const char *QuicTlsContext::dial(const char *ca) noexcept
{
    if (alpn().empty()) return "Invalid QUIC ALPN";
    if (ngtcp2_crypto_picotls_configure_client_context(&context_) != 0)
        return "Configuring QUIC client TLS failed";
    const std::unique_ptr<X509_STORE, decltype(&X509_STORE_free)> trust(X509_STORE_new(), X509_STORE_free);
    if (!trust || X509_STORE_load_file(trust.get(), ca) != 1 ||
        ptls_openssl_init_verify_certificate(&verification_, trust.get()) != 0)
        return "Loading the supplied QUIC TLS CA failed";
    verification_.override_callback = &require_san;
    context_.verify_certificate = &verification_.super;
    return nullptr;
}

QuicTlsSession::QuicTlsSession() noexcept
{
    ngtcp2_crypto_picotls_ctx_init(&session_);
}

QuicTlsSession::~QuicTlsSession()
{
    if (session_.ptls) {
        // The pinned deconfigure helper unconditionally frees a client-union
        // field. On a resuming server that slot holds a borrowed PSK binder.
        if (ptls_is_server(session_.ptls)) std::free(extensions_[0].data.base);
        else ngtcp2_crypto_picotls_deconfigure_session(&session_);
        ptls_free(session_.ptls);
    }
}

const char *QuicTlsSession::attach(QuicTlsContext &context, ngtcp2_conn *conn, const char *host) noexcept
{
    conn_ = conn;
    expected_alpn_ = context.alpn();
    session_.ptls = host ? ptls_client_new(&context.native()) : ptls_server_new(&context.native());
    if (!session_.ptls) return "Creating QUIC TLS session failed";
    reference_.get_conn = [](ngtcp2_crypto_conn_ref *ref) { return static_cast<QuicTlsSession *>(ref->user_data)->conn_; };
    reference_.user_data = this;
    *ptls_get_data_ptr(session_.ptls) = &reference_;
    auto &props = session_.handshake_properties;
    extensions_[0].type = extensions_[1].type = UINT16_MAX;
    props.additional_extensions = extensions_.data();
    if (host) {
        if (!*host || ptls_set_server_name(session_.ptls, host, std::strlen(host)) != 0 ||
            ngtcp2_crypto_picotls_configure_client_session(&session_, conn) != 0)
            return "Preparing QUIC TLS client identity failed";
        offer_ = ptls_iovec_init(expected_alpn_.data(), expected_alpn_.size());
        props.client.negotiated_protocols.list = &offer_;
        props.client.negotiated_protocols.count = 1;
    } else if (ngtcp2_crypto_picotls_configure_server_session(&session_) != 0) {
        return "Preparing QUIC TLS server identity failed";
    }
    ngtcp2_conn_set_tls_native_handle(conn, &session_);
    return nullptr;
}

bool QuicTlsSession::negotiated() const noexcept
{
    const char *value = ptls_get_negotiated_protocol(session_.ptls);
    return value && expected_alpn_ == value;
}

bool QuicTlsSession::exporter(const char *label, std::span<const std::uint8_t> context,
                              std::span<std::uint8_t> output) const noexcept
{
    return session_.ptls && ptls_handshake_is_complete(session_.ptls) && negotiated() &&
           ptls_export_secret(session_.ptls, output.data(), output.size(), label,
                              ptls_iovec_init(context.data(), context.size()), 0) == 0;
}

ngtcp2_callbacks quic_crypto_callbacks(bool server) noexcept
{
    ngtcp2_callbacks callbacks{};
    if (server) callbacks.recv_client_initial = ngtcp2_crypto_recv_client_initial_cb;
    else {
        callbacks.client_initial = ngtcp2_crypto_client_initial_cb;
        callbacks.recv_retry = ngtcp2_crypto_recv_retry_cb;
    }
    callbacks.recv_crypto_data = ngtcp2_crypto_recv_crypto_data_cb;
    callbacks.encrypt = ngtcp2_crypto_encrypt_cb;
    callbacks.decrypt = ngtcp2_crypto_decrypt_cb;
    callbacks.hp_mask = ngtcp2_crypto_hp_mask_cb;
    callbacks.rand = random_for_quic;
    callbacks.get_new_connection_id2 = new_id;
    callbacks.update_key = ngtcp2_crypto_update_key_cb;
    callbacks.delete_crypto_aead_ctx = ngtcp2_crypto_delete_crypto_aead_ctx_cb;
    callbacks.delete_crypto_cipher_ctx = ngtcp2_crypto_delete_crypto_cipher_ctx_cb;
    callbacks.get_path_challenge_data2 = ngtcp2_crypto_get_path_challenge_data2_cb;
    callbacks.version_negotiation = ngtcp2_crypto_version_negotiation_cb;
    return callbacks;
}

bool quic_random_bytes(std::span<std::uint8_t> bytes) noexcept
{
    return bytes.size() <= static_cast<std::size_t>(std::numeric_limits<int>::max()) &&
        RAND_bytes(bytes.data(), static_cast<int>(bytes.size())) == 1;
}

bool quic_random_cid(ngtcp2_cid &cid, std::size_t size) noexcept
{
    if (size > sizeof(cid.data) || !quic_random_bytes(std::span(cid.data).first(size))) return false;
    cid.datalen = size;
    return true;
}
} // namespace harness
