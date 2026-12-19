#pragma once

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    HARNESS_CREDENTIAL_JOB_MAX = 256 * 1024,
    HARNESS_CA_MAX = 80 * 1024,
    HARNESS_TOKEN_MAX = 48 * 1024,
    HARNESS_BEARER_MAX = 8 * 1024,
    HARNESS_BASE_URL_MAX = 2048,
    HARNESS_SCOPE_TEXT_MAX = 4096,
    HARNESS_SUBJECT_MAX = 1024,
    HARNESS_EMAIL_MAX = 1024,
    HARNESS_OAUTH_CLIENT_MAX = 1024,
    HARNESS_CREDENTIAL_OAUTH_CODEX = 1,
    HARNESS_CREDENTIAL_OPENAI_COMPATIBLE = 2,
};

/* Fixed, caller-owned transfer, including the referenced immutable CA PEM.
 * NUL-terminated fields: the provider passes the verified OAuth subject,
 * signed ID token and scoped material, not an unverified wire credential.
 * OAuth timestamps are Unix seconds (zero when absent). */
struct HarnessCredential {
    uint8_t owner[16], credential_id[16], ca_bundle_id[16];
    uint64_t credential_version, expires, earliest_refresh;
    uint32_t provider_kind;
    char base_url[HARNESS_BASE_URL_MAX + 1];
    char ca_pem[HARNESS_CA_MAX + 1];
    char subject[HARNESS_SUBJECT_MAX + 1];
    char email[HARNESS_EMAIL_MAX + 1];
    char oauth_client[HARNESS_OAUTH_CLIENT_MAX + 1];
    char scope[HARNESS_SCOPE_TEXT_MAX + 1];
    char id_token[HARNESS_TOKEN_MAX + 1];
    char access_token[HARNESS_TOKEN_MAX + 1];
    char refresh_token[HARNESS_TOKEN_MAX + 1];
    char bearer[HARNESS_BEARER_MAX + 1];
};

enum HarnessCredentialResult {
    HARNESS_CREDENTIAL_UNUSABLE = -1,
    HARNESS_CREDENTIAL_OK = 0,
    HARNESS_CREDENTIAL_MISSING = 1,
    HARNESS_CREDENTIAL_STALE = 2,
    HARNESS_CREDENTIAL_ABORTED = 3,
    HARNESS_CREDENTIAL_INVALID = 4,
};

/* Leased DB endpoint only, outside a transaction. NULL/all-zero ID requests
 * the owner's default; an explicit missing ID never falls back. out is zeroed
 * on failure. Runtime update CAS changes only OAuth material; provision static
 * Bearer, kind, endpoint, CA and default policy through the operator API.
 * No PostgreSQL storage or input pointer escapes. Clear a successful owned
 * transfer, including any IPC copy, on retirement. */
int harness_credential_load(const uint8_t owner[16], const uint8_t credential_id[16],
                             struct HarnessCredential *out);
int harness_credential_update(const struct HarnessCredential *value, uint64_t expected_version,
                               uint64_t *out_version);
void harness_credential_cleanse(struct HarnessCredential *value);

#if defined(RELMOOR_PROVIDER_TEST_FIXTURE) && !defined(__cplusplus)
void harness_credential_fixture_verify_plans(void);
#endif

#ifdef __cplusplus
}
#endif
