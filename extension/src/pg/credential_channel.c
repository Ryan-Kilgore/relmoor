#include "pg/channel_internal.h"

void
channel_scrub_credentials(void)
{
    /* Caller has established that the other generation endpoint is unable
     * to access either credential metadata or borrowed payload. */
    pg_read_barrier();
    if (shared->state.credentials_dirty)
    {
        for (unsigned i = 0; i < HARNESS_SPLIT_CREDENTIALS; ++i)
            OPENSSL_cleanse(shared->credential_bytes[i], shared->state.credentials[i].size);
        shared->state.credentials_dirty = false;
    }
}

static bool
credential_key_valid(const HarnessSplitCredential *key)
{
    return key && key->generation == generation && key->token && channel_uuid_valid(key->owner);
}

static bool
same_credential(const HarnessSplitCredential *a, const HarnessSplitCredential *b)
{
    return a->generation == b->generation && a->version == b->version && a->token == b->token &&
        memcmp(a->owner, b->owner, 16) == 0 && memcmp(a->credential, b->credential, 16) == 0;
}

static CredentialState *
find_credential(const HarnessSplitCredential *key)
{
    for (unsigned i = 0; i < HARNESS_SPLIT_CREDENTIALS; ++i)
    {
        CredentialState *c = &shared->state.credentials[i];

        if (c->phase != C_FREE && same_credential(&c->key, key))
            return c;
    }
    return NULL;
}

static char *
credential_data(const CredentialState *c)
{
    return shared->credential_bytes[c - shared->state.credentials];
}

static bool
credential_part_valid(HarnessSplitPart part)
{
    return part.size <= HARNESS_SPLIT_CREDENTIAL_MAX && (!part.size || part.data);
}

/* C_CLEARING grants this endpoint exclusive ownership of the secret storage
 * but retains the owner reservation until all old bytes have been erased. */
static void
clear_credential(CredentialState *c)
{
    OPENSSL_cleanse(credential_data(c), c->size);
    SpinLockAcquire(&shared->lock);
    Assert(c->phase == C_CLEARING);
    *c = (CredentialState) {0};
    SpinLockRelease(&shared->lock);
    harness_split_notify(HARNESS_SPLIT_IO);
}

int
harness_split_credential_send(const HarnessSplitCredential *key, HarnessSplitPart data)
{
    CredentialState *available = NULL;
    bool live;

    if (!channel_is_role(HARNESS_SPLIT_IO) || !credential_key_valid(key) || !credential_part_valid(data))
        return HARNESS_SPLIT_ERROR;
    SpinLockAcquire(&shared->lock);
    if (!harness_split_live())
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_GONE;
    }
    for (unsigned i = 0; i < HARNESS_SPLIT_CREDENTIALS; ++i)
    {
        CredentialState *c = &shared->state.credentials[i];

        if (c->phase == C_FREE)
        {
            if (!available)
                available = c;
        }
        else if (memcmp(c->key.owner, key->owner, 16) == 0)
        {
            available = NULL;
            break;
        }
    }
    if (!available)
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_WAIT;
    }
    *available = (CredentialState) {.key = *key, .order = ++shared->state.credential_order,
                                   .size = data.size, .phase = C_IO_WRITING};
    shared->state.credentials_dirty = true;
    SpinLockRelease(&shared->lock);
    if (data.size)
        memcpy(credential_data(available), data.data, data.size);
    SpinLockAcquire(&shared->lock);
    live = harness_split_live();
    available->phase = live ? C_REQUEST : C_CLEARING;
    SpinLockRelease(&shared->lock);
    if (!live)
    {
        clear_credential(available);
        return HARNESS_SPLIT_GONE;
    }
    harness_split_notify(HARNESS_SPLIT_DB);
    return HARNESS_SPLIT_OK;
}

int
harness_split_credential_peek(HarnessSplitCredential *key, HarnessSplitPart *data)
{
    CredentialState *first = NULL;
    enum CredentialPhase phase, borrowed;

    if (!token || !key || !data)
        return HARNESS_SPLIT_ERROR;
    phase = role == HARNESS_SPLIT_DB ? C_REQUEST : C_REPLY;
    borrowed = role == HARNESS_SPLIT_DB ? C_DB_BORROWED : C_IO_BORROWED;
    SpinLockAcquire(&shared->lock);
    if (!harness_split_live())
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_GONE;
    }
    for (unsigned i = 0; i < HARNESS_SPLIT_CREDENTIALS; ++i)
    {
        CredentialState *c = &shared->state.credentials[i];

        if (c->phase == phase && (!first || c->order < first->order))
            first = c;
    }
    if (first)
    {
        first->phase = borrowed;
        *key = first->key;
        *data = (HarnessSplitPart) {credential_data(first), first->size};
    }
    SpinLockRelease(&shared->lock);
    return first ? HARNESS_SPLIT_OK : HARNESS_SPLIT_WAIT;
}

int
harness_split_credential_reply(const HarnessSplitCredential *key, HarnessSplitPart reply)
{
    CredentialState *c;
    bool publish;
    size_t old_size;

    if (!channel_is_role(HARNESS_SPLIT_DB) || !credential_key_valid(key) || !credential_part_valid(reply))
        return HARNESS_SPLIT_ERROR;
    SpinLockAcquire(&shared->lock);
    c = harness_split_live() ? find_credential(key) : NULL;
    if (!c || c->phase != C_DB_BORROWED)
    {
        SpinLockRelease(&shared->lock);
        return HARNESS_SPLIT_GONE;
    }
    if (c->canceled)
    {
        c->phase = C_CLEARING;
        SpinLockRelease(&shared->lock);
        clear_credential(c);
        return HARNESS_SPLIT_GONE;
    }
    old_size = c->size;
    c->size = Max(old_size, reply.size);
    c->phase = C_DB_WRITING;
    SpinLockRelease(&shared->lock);

    /* Reply bytes are caller-owned, not an alias of the borrowed request. */
    OPENSSL_cleanse(credential_data(c), old_size);
    if (reply.size)
        memcpy(credential_data(c), reply.data, reply.size);

    SpinLockAcquire(&shared->lock);
    publish = harness_split_live() && !c->canceled;
    c->size = reply.size;
    c->phase = publish ? C_REPLY : C_CLEARING;
    SpinLockRelease(&shared->lock);
    if (!publish)
    {
        clear_credential(c);
        return HARNESS_SPLIT_GONE;
    }
    harness_split_notify(HARNESS_SPLIT_IO);
    return HARNESS_SPLIT_OK;
}

void
harness_split_credential_consume(const HarnessSplitCredential *key)
{
    CredentialState *c = NULL;
    enum CredentialPhase phase;

    if (!token || !credential_key_valid(key))
        return;
    phase = role == HARNESS_SPLIT_DB ? C_DB_BORROWED : C_IO_BORROWED;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && (c = find_credential(key)) && c->phase == phase)
        c->phase = C_CLEARING;
    else
        c = NULL;
    SpinLockRelease(&shared->lock);
    if (c)
        clear_credential(c);
}

void
harness_split_credential_cancel(const HarnessSplitCredential *key)
{
    CredentialState *clear = NULL;

    if (!channel_is_role(HARNESS_SPLIT_IO) || !credential_key_valid(key))
        return;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live())
    {
        CredentialState *c = find_credential(key);

        if (c)
            switch (c->phase)
            {
                case C_REQUEST:
                case C_REPLY:
                case C_IO_BORROWED:
                    c->phase = C_CLEARING;
                    clear = c;
                    break;
                case C_DB_BORROWED:
                case C_DB_WRITING:
                    c->canceled = true;
                    break;
                default:
                    break;
            }
    }
    SpinLockRelease(&shared->lock);
    if (clear)
        clear_credential(clear);
}
