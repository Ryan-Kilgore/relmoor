#pragma once

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    HARNESS_BINDINGS_MAX = 64,
    HARNESS_BINDING_PRIMITIVES_MAX = 64,
    HARNESS_ACTION_MAX = 64,
    HARNESS_ROLE_CLIENT = 1,
    HARNESS_ROLE_RUNNER = 2,
    HARNESS_SCOPE_WORKSPACE = 1,
    HARNESS_SCOPE_OWNER = 2,
    HARNESS_SCOPE_HUB = 3,
};

struct HarnessBindingPrimitive {
    char action[HARNESS_ACTION_MAX + 1];
    uint32_t version;
};

/* Public verifier only. UUIDs are canonical octets; all-zero optional IDs
 * are absent. Primitives are sorted by (ASCII action, version). */
struct HarnessBinding {
    uint8_t binding_id[16], owner[16], workspace[16];
    uint8_t runner_id[16], observer_id[16], credential_id[16];
    uint8_t pairing_key[32], observer_key[32];
    uint64_t binding_version, runner_incarnation, observer_key_version;
    uint32_t role_mask, visibility_scope, primitive_count;
    struct HarnessBindingPrimitive primitives[HARNESS_BINDING_PRIMITIVES_MAX];
};

struct HarnessIdentityLimits {
    uint32_t active_associations, draining_associations, attachments, tool_exchanges;
};

/* Register once under shared_preload_libraries. */
void harness_identity_shmem_init(void);
void harness_identity_define_gucs(void);
void harness_identity_limits(struct HarnessIdentityLimits *out);

/* The DB endpoint must hold the application lease before going online and
 * withdraw before releasing it. Register the I/O endpoint in both modes.
 * A nonzero generation belongs to the caller's lease/IPC incarnation. */
void harness_identity_db_online(uint64_t generation);
void harness_identity_db_offline(uint64_t generation);
void harness_identity_io_online(void);
void harness_identity_io_offline(void);

/* Call outside a transaction on the leased DB endpoint. False means there is
 * no usable snapshot yet; service the latch and retry on a bounded timer too
 * (abnormal operator exit may release the advisory lock without a wake). */
bool harness_identity_refresh(uint64_t generation);
/* Check before sleeping, even if an unrelated DB lock consumed the wake. */
bool harness_identity_needs_refresh(uint64_t generation);
bool harness_identity_recovery_failed(void);
/* I/O can sample a usable publication even when it has zero rows. False
 * clears stamp. To classify a failed lookup as absent, verify that this
 * sampled stamp is still current after the lookup. */
bool harness_identity_stamp(uint64_t generation, uint64_t *stamp);
/* On success, copy one immutable public row and its independent publication
 * stamp. Test current() immediately before acting on borrowed authority;
 * reacquire the row and compare its binding version across publication changes. */
bool harness_identity_lookup(uint64_t generation, const uint8_t binding_id[16],
                              struct HarnessBinding *out, uint64_t *stamp);
bool harness_identity_current(uint64_t generation, uint64_t stamp);

#ifndef __cplusplus
/* Internal PG C only. Own an active SPI transaction and PG_TRY boundary.
 * Take this lock before any session/attempt row lock; transaction retains it.
 * NULL action with version=0 checks ingress; non-NULL checks an exact allowed
 * external-runner primitive. PG ERROR propagates to the caller's C boundary. */
bool harness_binding_lock(const struct HarnessBinding *expected, uint32_t required_roles,
                           const char *action, uint32_t version);
/* Reuse the transaction's registry lock. */
bool harness_binding_primitive_locked(const struct HarnessBinding *, const char *, uint32_t);
/* A view is borrowed only while the transaction holds the registry share lock. */
struct VerifierBank;
bool harness_registry_try_share(void);
const struct VerifierBank *harness_registry_scope_view(uint64_t *stamp);
size_t harness_registry_scope_rows(const struct VerifierBank *, const uint8_t owner[16],
                                   const uint8_t workspace[16], const struct HarnessBinding **);
#endif

#ifdef __cplusplus
}
#endif
