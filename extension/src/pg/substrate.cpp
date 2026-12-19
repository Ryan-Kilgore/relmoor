extern "C" {
#include "postgres.h"
#include "fmgr.h"
#include "miscadmin.h"
#include "utils/jsonb.h"

#ifndef RELMOOR_MODULE_VERSION
#define RELMOOR_MODULE_VERSION "1.0"
#endif
PG_MODULE_MAGIC_EXT(.name = "harness", .version = RELMOOR_MODULE_VERSION);
PG_FUNCTION_INFO_V1(harness_authorize_claim);
PG_FUNCTION_INFO_V1(harness_validate_definition);
}

namespace {

// Validation uses only POD locals: PostgreSQL ERROR can unwind via longjmp.
[[noreturn]] void invalid_definition(const char *detail)
{
    ereport(ERROR, (errcode(ERRCODE_INVALID_PARAMETER_VALUE),
                    errmsg("invalid harness definition"), errdetail("%s", detail)));
}

template <size_t N>
const JsonbValue *field(JsonbContainer *object, const char (&key)[N], JsonbValue &storage)
{
    return getKeyJsonValueFromContainer(object, key, N - 1, &storage);
}

bool nonempty_string(const JsonbValue *value)
{
    return value && value->type == jbvString && value->val.string.len > 0;
}

template <size_t N>
bool string_is(const JsonbValue *value, const char (&literal)[N])
{
    return value && value->type == jbvString && value->val.string.len == N - 1 &&
           memcmp(value->val.string.val, literal, N - 1) == 0;
}

JsonbContainer *as_object(const JsonbValue *value)
{
    if (value && value->type == jbvBinary && JsonContainerIsObject(value->val.binary.data))
        return value->val.binary.data;
    return nullptr;
}

JsonbContainer *as_array(const JsonbValue *value)
{
    if (value && value->type == jbvBinary && JsonContainerIsArray(value->val.binary.data) &&
        !JsonContainerIsScalar(value->val.binary.data))
        return value->val.binary.data;
    return nullptr;
}

template <size_t N>
bool boolean_field(JsonbContainer *object, const char (&key)[N])
{
    JsonbValue storage;
    const auto *value = field(object, key, storage);
    return value && value->type == jbvBool;
}

void validate_effect(JsonbContainer *edge)
{
    JsonbValue storage;
    if (!nonempty_string(field(edge, "recipient", storage)) || !field(edge, "payload", storage))
        invalid_definition("An effect requires a nonempty recipient and a JSON payload.");

    auto *caps = as_object(field(edge, "capabilities", storage));
    if (!caps || JsonContainerSize(caps) != 6 || !boolean_field(caps, "fenced") || !boolean_field(caps, "idempotent") ||
        !boolean_field(caps, "readback") || !boolean_field(caps, "quiescence") ||
        !boolean_field(caps, "cancellation") || !boolean_field(caps, "attribution"))
        invalid_definition("An effect requires all six recipient capabilities as booleans.");

    const auto *key = field(edge, "key", storage);
    constexpr char reserved[] = "@harness/";
    if (key && (!nonempty_string(key) ||
                (key->val.string.len >= (int) sizeof(reserved) - 1 &&
                 memcmp(key->val.string.val, reserved, sizeof(reserved) - 1) == 0)))
        invalid_definition("An explicit effect key must be a nonempty string outside @harness/.");
}

void validate_fork(JsonbContainer *edge)
{
    JsonbValue value;
    auto *children = as_array(field(edge, "children", value));
    if (!children || JsonContainerSize(children) == 0)
        invalid_definition("A fork requires a nonempty children array.");

    auto *iter = JsonbIteratorInit(children);
    JsonbIteratorToken token;
    while ((token = JsonbIteratorNext(&iter, &value, true)) != WJB_DONE) {
        if (token != WJB_ELEM)
            continue;
        auto *child = as_object(&value);
        JsonbValue storage;
        const auto *revision = child ? field(child, "revision", storage) : nullptr;
        if (!revision || (revision->type != jbvNumeric && !string_is(revision, "self")) ||
            !field(child, "input", storage))
            invalid_definition("Each fork child requires a revision number or 'self', and JSON input.");
    }
}

void validate_edge(const JsonbValue &value)
{
    auto *edge = as_object(&value);
    JsonbValue storage;
    if (!edge || !nonempty_string(field(edge, "from", storage)) ||
        !nonempty_string(field(edge, "command", storage)) ||
        !nonempty_string(field(edge, "to", storage)))
        invalid_definition("Each edge must be an object with nonempty from, command and to strings.");

    const auto *guard = field(edge, "when", storage);
    if (guard && guard->type != jbvString)
        invalid_definition("An edge's when predicate must be a string.");

    const auto *kind = field(edge, "kind", storage);
    if (string_is(kind, "effect"))
        validate_effect(edge);
    else if (string_is(kind, "fork"))
        validate_fork(edge);
    else if (!string_is(kind, "move") && !string_is(kind, "join") && !string_is(kind, "finish"))
        invalid_definition("Each edge requires a kind of move, effect, fork, join or finish.");
}

} // namespace

extern "C" Datum harness_authorize_claim(PG_FUNCTION_ARGS)
{
    if (PG_ARGISNULL(0) || PG_ARGISNULL(1) || PG_ARGISNULL(2) ||
        PG_GETARG_INT64(0) != PG_GETARG_INT64(1) || !OidIsValid(PG_GETARG_OID(2)))
        ereport(ERROR, (errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
                        errmsg("stale harness claim")));
    if (PG_GETARG_OID(2) != GetSessionUserId())
        ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
                        errmsg("harness claim is owned by another session role")));
    PG_RETURN_VOID();
}

extern "C" Datum harness_validate_definition(PG_FUNCTION_ARGS)
{
    auto *definition = PG_GETARG_JSONB_P(0);
    if (!JB_ROOT_IS_OBJECT(definition))
        invalid_definition("The definition must be an object.");

    JsonbValue storage;
    if (!nonempty_string(field(&definition->root, "start", storage)))
        invalid_definition("The definition requires a nonempty start string.");
    auto *edges = as_array(field(&definition->root, "edges", storage));
    if (!edges)
        invalid_definition("The definition requires an edges array.");

    if (JsonContainerSize(edges) != 0) {
        auto *iter = JsonbIteratorInit(edges);
        JsonbIteratorToken token;
        while ((token = JsonbIteratorNext(&iter, &storage, true)) != WJB_DONE) {
            if (token == WJB_ELEM)
                validate_edge(storage);
        }
    }
    PG_FREE_IF_COPY(definition, 0);
    PG_RETURN_VOID();
}
