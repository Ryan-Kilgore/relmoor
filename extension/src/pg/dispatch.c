#include "pg/channel_internal.h"

static bool
same_dispatch(const HarnessSplitDispatch *a, const HarnessSplitDispatch *b)
{
    return a->token == b->token && a->slot == b->slot && a->operation == b->operation &&
        a->operation_generation == b->operation_generation && a->route.sequence == b->route.sequence &&
        channel_same_scope(&a->route, &b->route);
}

static bool
valid_dispatch(const HarnessSplitDispatch *key)
{
    return key && key->slot < HARNESS_SPLIT_DISPATCHES && key->token &&
        key->operation && key->operation_generation && !key->route.slot;
}

bool
harness_split_dispatch_prepare(const HarnessSplitDispatch *key)
{
    bool ok = false;

    if (!channel_is_role(HARNESS_SPLIT_DB) || !valid_dispatch(key))
        return false;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(&key->route, HARNESS_SPLIT_RUNNER))
    {
        DispatchPermit *p = &shared->state.dispatches[key->slot];

        if (!p->key.token && key->token > p->last_token)
        {
            p->key = *key;
            p->last_token = key->token;
            p->published = false;
            ok = true;
        }
    }
    SpinLockRelease(&shared->lock);
    return ok;
}

bool
harness_split_dispatch_publish(const HarnessSplitDispatch *key)
{
    bool ok = false;

    if (!channel_is_role(HARNESS_SPLIT_DB) || !valid_dispatch(key))
        return false;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(&key->route, HARNESS_SPLIT_RUNNER))
    {
        DispatchPermit *p = &shared->state.dispatches[key->slot];

        if (same_dispatch(&p->key, key))
        {
            p->published = true;
            ok = true;
        }
    }
    SpinLockRelease(&shared->lock);
    return ok;
}

bool
harness_split_dispatch_claim(const HarnessSplitDispatch *key)
{
    bool ok = false;

    if (!channel_is_role(HARNESS_SPLIT_IO) || !valid_dispatch(key))
        return false;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && channel_route_current(&key->route, HARNESS_SPLIT_RUNNER))
    {
        DispatchPermit *p = &shared->state.dispatches[key->slot];

        if (p->published && same_dispatch(&p->key, key))
        {
            p->key.token = 0;
            ok = true;
        }
    }
    SpinLockRelease(&shared->lock);
    return ok;
}

void
harness_split_dispatch_withdraw(const HarnessSplitDispatch *key)
{
    if (!token || !valid_dispatch(key))
        return;
    SpinLockAcquire(&shared->lock);
    if (harness_split_live() && same_dispatch(&shared->state.dispatches[key->slot].key, key))
        shared->state.dispatches[key->slot].key.token = 0;
    SpinLockRelease(&shared->lock);
}

static unsigned
invalidate_dispatch(SplitMemory *channel, const void *arg)
{
    const uint64 *key = arg;
    bool affected = false;
    if (channel_active_generation(channel) && channel->state.database == MyDatabaseId)
        for (unsigned i = 0; i < HARNESS_SPLIT_DISPATCHES; ++i)
        {
            DispatchPermit *p = &channel->state.dispatches[i];

            if (p->key.token && p->key.operation == key[0] && p->key.operation_generation == key[1])
            {
                p->key.token = 0;
                affected = true;
            }
        }
    return affected ? WAKE_BOTH : WAKE_NONE;
}

void
harness_split_dispatch_invalidate(uint64 operation, uint64 operation_generation)
{
    const uint64 key[] = {operation, operation_generation};
    if (!channels || !operation || !operation_generation)
        return;
    channel_visit(0, WAKE_NONE, invalidate_dispatch, key);
}

Datum
harness_app_fence_dispatch(PG_FUNCTION_ARGS)
{
    TriggerData *trigger;
    TupleDesc desc;
    AttrNumber operation_att = 0, generation_att = 0;
    int64 operation, fence_generation;
    Datum value;
    bool isnull;

    if (!CALLED_AS_TRIGGER(fcinfo))
        elog(ERROR, "RELMOOR dispatch fence must be called as a trigger");
    trigger = (TriggerData *) fcinfo->context;
    if (!TRIGGER_FIRED_BY_UPDATE(trigger->tg_event) ||
        !TRIGGER_FIRED_BEFORE(trigger->tg_event) || !TRIGGER_FIRED_FOR_ROW(trigger->tg_event))
        elog(ERROR, "RELMOOR dispatch fence requires a BEFORE UPDATE row trigger");

    desc = RelationGetDescr(trigger->tg_relation);
    /* Resolve against the executor's live descriptor, including DDL changes. */
    for (int i = 0; i < desc->natts; ++i)
    {
        const FormData_pg_attribute *attr = TupleDescAttr(desc, i);
        const char *name = NameStr(attr->attname);

        if (attr->attisdropped)
            continue;
        if (attr->atttypid == INT8OID)
        {
            if (strcmp(name, "id") == 0)
                operation_att = i + 1;
            else if (strcmp(name, "generation") == 0)
                generation_att = i + 1;
        }
        if (operation_att && generation_att)
            break;
    }
    if (!operation_att || !generation_att)
        ereport(ERROR, (errcode(ERRCODE_DATA_CORRUPTED), errmsg("invalid RELMOOR dispatch fence relation")));
    value = heap_getattr(trigger->tg_trigtuple, operation_att, desc, &isnull);
    if (isnull || (operation = DatumGetInt64(value)) <= 0)
        ereport(ERROR, (errcode(ERRCODE_DATA_CORRUPTED), errmsg("invalid RELMOOR dispatch fence operation")));
    value = heap_getattr(trigger->tg_trigtuple, generation_att, desc, &isnull);
    if (isnull || (fence_generation = DatumGetInt64(value)) <= 0)
        ereport(ERROR, (errcode(ERRCODE_DATA_CORRUPTED), errmsg("invalid RELMOOR dispatch fence generation")));
    harness_split_dispatch_invalidate(operation, fence_generation);
    return PointerGetDatum(trigger->tg_newtuple);
}
