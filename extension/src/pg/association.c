#include "pg/channel_internal.h"

static Association *
find_association(uint64 id)
{
    for (unsigned i = 0; i < HARNESS_SPLIT_ASSOCIATIONS; ++i)
        if (shared->state.associations[i].id == id)
            return &shared->state.associations[i];
    return NULL;
}

bool
channel_same_scope(const HarnessSplitRoute *a, const HarnessSplitRoute *b)
{
    return a->generation == b->generation && a->association == b->association &&
        a->binding_epoch == b->binding_epoch && a->slot == b->slot &&
        a->slot_generation == b->slot_generation && memcmp(a->attachment, b->attachment, 16) == 0;
}

Attachment *
channel_find_attachment(const HarnessSplitRoute *route)
{
    Attachment *a;

    if (!route->slot || route->slot > HARNESS_SPLIT_ATTACHMENTS)
        return NULL;
    a = &shared->state.attachments[route->slot - 1];
    return a->route.slot && channel_same_scope(&a->route, route) ? a : NULL;
}

/* Caller holds lock and has already established endpoint liveness. */
bool
channel_route_current(const HarnessSplitRoute *route, unsigned required)
{
    Association *a;
    Attachment *slot;

    if (!route || route->generation != generation)
        return false;
    if (!route->association)
        return !required && !route->binding_epoch && !route->slot &&
            !route->slot_generation && !channel_uuid_valid(route->attachment);
    a = find_association(route->association);
    if (!a || a->revoked || a->binding_epoch != route->binding_epoch || (a->roles & required) != required)
        return false;
    if (!route->slot)
        return !route->slot_generation && !channel_uuid_valid(route->attachment);
    slot = channel_find_attachment(route);
    return (a->roles & HARNESS_SPLIT_CLIENT) && slot && !slot->retiring;
}

bool
harness_split_route_live(const HarnessSplitRoute *route, unsigned roles)
{
    bool ok;

    if (!token)
        return false;
    SpinLockAcquire(&shared->lock);
    ok = harness_split_live() && channel_route_current(route, roles);
    SpinLockRelease(&shared->lock);
    return ok;
}

bool
harness_split_association_matches(const HarnessSplitRoute *route, const unsigned char binding[16], unsigned roles)
{
    bool ok = false;
    if (!token || !route || !route->association || route->slot || !binding)
        return false;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(route, roles))
    {
        const Association *a = find_association(route->association);
        ok = a && a->roles == roles && memcmp(a->binding, binding, sizeof(a->binding)) == 0;
    }
    SpinLockRelease(&shared->lock);
    return ok;
}

bool
harness_split_association_add(uint64_t gen, uint64_t id, const unsigned char binding[16],
                               uint64_t binding_epoch, unsigned roles)
{
    bool ok = false;

    if (!token || role != HARNESS_SPLIT_IO || !id || !binding_epoch || !channel_uuid_valid(binding) ||
        !roles || (roles & ~(HARNESS_SPLIT_CLIENT | HARNESS_SPLIT_RUNNER)))
        return false;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && gen == generation && id > shared->state.association_high)
    {
        Association *a = find_association(0);

        if (a)
        {
            *a = (Association) {.id = id, .binding_epoch = binding_epoch, .roles = roles};
            memcpy(a->binding, binding, sizeof(a->binding));
            shared->state.association_high = id;
            ok = true;
        }
    }
    SpinLockRelease(&shared->lock);
    if (ok)
        harness_split_notify(HARNESS_SPLIT_DB);
    return ok;
}

static void
revoke_association(SplitMemory *channel, Association *a)
{
    a->revoked = true;
    for (unsigned i = 0; i < HARNESS_SPLIT_ATTACHMENTS; ++i)
    {
        Attachment *slot = &channel->state.attachments[i];

        if (slot->route.association == a->id)
            channel_retire_attachment(channel, slot);
    }
    for (unsigned i = 0; i < HARNESS_SPLIT_DISPATCHES; ++i)
    {
        DispatchPermit *permit = &channel->state.dispatches[i];

        if (permit->key.route.association == a->id)
            permit->key.token = 0;
    }
}

void
harness_split_association_retire(uint64_t gen, uint64_t id)
{
    Association *a = NULL;

    if (!token || role != HARNESS_SPLIT_IO || !id)
        return;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && gen == generation && (a = find_association(id)))
    {
        revoke_association(shared, a);
        a->id = 0;
    }
    SpinLockRelease(&shared->lock);
    if (a)
        harness_split_notify(HARNESS_SPLIT_DB);
}

static unsigned
invalidate_binding(SplitMemory *channel, const void *arg)
{
    const unsigned char *binding = arg;
    bool affected = false;
    if (channel_active_generation(channel) && channel->state.database == MyDatabaseId)
        for (unsigned j = 0; j < HARNESS_SPLIT_ASSOCIATIONS; ++j)
        {
            Association *a = &channel->state.associations[j];
            if (a->id && !a->revoked && memcmp(a->binding, binding, 16) == 0)
            {
                revoke_association(channel, a);
                affected = true;
            }
        }
    return affected ? WAKE_BOTH : WAKE_NONE;
}

void
harness_split_binding_invalidate(const unsigned char binding[16])
{
    if (!channels || !channel_uuid_valid(binding))
        return;
    channel_visit(0, WAKE_NONE, invalidate_binding, binding);
}

bool
channel_is_role(enum HarnessSplitRole needed)
{
    return token && role == needed;
}
