#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/eventfd.h>
#include <unistd.h>
#include <curl/curl.h>
#include <liburing.h>
#include <ngtcp2/ngtcp2.h>
#include <ngtcp2/ngtcp2_crypto_picotls.h>
#include <openssl/crypto.h>
#include <picotls/openssl.h>

static int failure(const char *what, int code)
{
    if (code)
        fprintf(stderr, "%s: %s (%d)\n", what, strerror(code), code);
    else
        fprintf(stderr, "%s\n", what);
    return 1;
}

static int tls_probe(void)
{
    const ngtcp2_info *version = ngtcp2_version(0);
    ptls_context_t tls = {.random_bytes = ptls_openssl_random_bytes};
    unsigned char random;
    tls.random_bytes(&random, sizeof(random));
    if (!version || strcmp(version->version_str, "1.22.1") || OPENSSL_version_major() != 3 ||
        ngtcp2_crypto_picotls_configure_server_context(&tls) != 0 || !tls.update_traffic_key)
        return failure("expected ngtcp2 1.22.1 crypto-picotls with host OpenSSL 3", 0);
    tls.max_early_data_size = 0;
    printf("ngtcp2 %s with Picotls and %s\n", version->version_str, OpenSSL_version(OPENSSL_VERSION));
    return 0;
}

static int curl_probe(void)
{
    const CURLcode rc = curl_global_init(CURL_GLOBAL_DEFAULT);
    if (rc != CURLE_OK)
        return failure(curl_easy_strerror(rc), 0);
    const curl_version_info_data *v = curl_version_info(CURLVERSION_NOW);
    int https = 0;
    if (v && v->protocols) {
        for (const char *const *p = v->protocols; *p; ++p)
            https |= strcmp(*p, "https") == 0;
    }
    const unsigned need = CURL_VERSION_SSL | CURL_VERSION_HTTP2 | CURL_VERSION_ASYNCHDNS;
    int bad = !v || v->version_num != 0x081200 || !v->ssl_version || strncmp(v->ssl_version, "OpenSSL/3.", 10) ||
        !https || ((unsigned)v->features & need) != need;
    if (!bad) {
        CURLM *multi = curl_multi_init();
        int running;
        bad = !multi || curl_multi_socket_action(multi, CURL_SOCKET_TIMEOUT, 0, &running) != CURLM_OK;
        if (multi)
            curl_multi_cleanup(multi);
        printf("curl %s %s: HTTPS, HTTP2, AsynchDNS; ares=%s\n", v->version, v->ssl_version, v->ares ? v->ares : "(null)");
    }
    curl_global_cleanup();
    return bad ? failure("expected working curl 8.18.0/OpenSSL 3 multi-socket with HTTPS, HTTP2 and AsynchDNS", 0) : 0;
}

static int ring_probe(void)
{
    if (io_uring_major_version() != 2 || io_uring_minor_version() != 13)
        return failure("expected liburing 2.13", 0);
    struct io_uring ring;
    struct io_uring_params params = {.flags = IORING_SETUP_CQSIZE, .cq_entries = 256};
    int rc = io_uring_queue_init_params(128, &ring, &params);
    if (rc < 0)
        return failure("io_uring_queue_init_params", -rc);
    int bad = !(params.features & IORING_FEAT_NODROP) || params.cq_entries < 256;
    if (bad)
        failure("requires an io_uring CQ of 256 entries with NODROP", 0);
    struct io_uring_probe *probe = io_uring_get_probe_ring(&ring);
    if (!probe)
        bad |= failure("io_uring_get_probe_ring returned no probe", 0);
    else {
        static const struct { int code; const char *name; } operations[] = {
            {IORING_OP_RECVMSG, "RECVMSG"}, {IORING_OP_SENDMSG, "SENDMSG"},
            {IORING_OP_POLL_ADD, "POLL_ADD"}, {IORING_OP_TIMEOUT, "TIMEOUT"},
            {IORING_OP_ASYNC_CANCEL, "ASYNC_CANCEL"},
        };
        for (unsigned i = 0; i < sizeof(operations) / sizeof(operations[0]); ++i) {
            if (!io_uring_opcode_supported(probe, operations[i].code)) {
                fprintf(stderr, "io_uring opcode %s (%d) unsupported\n", operations[i].name, operations[i].code);
                bad = 1;
            }
        }
        io_uring_free_probe(probe);
    }
    const int fd = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    if (fd < 0)
        bad |= failure("eventfd", errno);
    else {
        rc = io_uring_register_eventfd(&ring, fd);
        if (rc < 0)
            bad |= failure("io_uring_register_eventfd", -rc);
    }
    io_uring_queue_exit(&ring);
    if (fd >= 0)
        close(fd);
    if (!bad)
        printf("liburing 2.13: SQ=%u CQ=%u NODROP, eventfd and five required opcodes\n", params.sq_entries, params.cq_entries);
    return bad;
}

int core3_network_probe(void)
{
    return tls_probe() || curl_probe() || ring_probe();
}
