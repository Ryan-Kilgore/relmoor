#pragma once

#include <ngtcp2/ngtcp2_crypto.h>
#include <ngtcp2/ngtcp2_crypto_picotls.h>
#include <picotls/openssl.h>

#include <array>
#include <cstdint>
#include <span>
#include <string_view>

namespace harness {
inline constexpr std::size_t quic_cid_length = 16;
inline constexpr std::uint32_t quic_version = NGTCP2_PROTO_VER_V1;

// These types never cross the PostgreSQL or application protocol APIs.
class QuicTlsContext {
public:
    explicit QuicTlsContext(std::string_view alpn) noexcept;
    ~QuicTlsContext();
    QuicTlsContext(const QuicTlsContext &) = delete;
    QuicTlsContext &operator=(const QuicTlsContext &) = delete;

    const char *listen(const char *chain, const char *key) noexcept;
    const char *dial(const char *ca) noexcept;
    ptls_context_t &native() noexcept { return context_; }
    std::string_view alpn() const noexcept { return {alpn_.bytes.data(), alpn_.length}; }

private:
    struct Alpn {
        ptls_on_client_hello_t callback;
        std::array<char, 255> bytes;
        std::size_t length = 0;
    };
    static int select_alpn(ptls_on_client_hello_t *, ptls_t *, ptls_on_client_hello_parameters_t *) noexcept;
    Alpn alpn_{{select_alpn}, {}, 0};
    ptls_context_t context_{};
    ptls_openssl_sign_certificate_t signing_{};
    ptls_openssl_verify_certificate_t verification_{};
};

class QuicTlsSession {
public:
    QuicTlsSession() noexcept;
    ~QuicTlsSession();
    QuicTlsSession(const QuicTlsSession &) = delete;
    QuicTlsSession &operator=(const QuicTlsSession &) = delete;

    // A null host creates a server session. The caller owns conn; delete it
    // before the session, so crypto callback references stay valid.
    const char *attach(QuicTlsContext &, ngtcp2_conn *, const char *host) noexcept;
    bool negotiated() const noexcept;
    bool exporter(const char *label, std::span<const std::uint8_t> context,
                  std::span<std::uint8_t> output) const noexcept;
    ngtcp2_crypto_picotls_ctx &native() noexcept { return session_; }

private:
    ngtcp2_conn *conn_ = nullptr;
    ngtcp2_crypto_conn_ref reference_{};
    ngtcp2_crypto_picotls_ctx session_{};
    std::array<ptls_raw_extension_t, 2> extensions_{};
    ptls_iovec_t offer_{};
    std::string_view expected_alpn_;
};

ngtcp2_callbacks quic_crypto_callbacks(bool server) noexcept;
bool quic_random_bytes(std::span<std::uint8_t>) noexcept;
bool quic_random_cid(ngtcp2_cid &, std::size_t = quic_cid_length) noexcept;
} // namespace harness
