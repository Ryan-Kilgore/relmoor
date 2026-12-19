-- Run as the extension owner on a disposable, fresh v2 catalog.
\set ON_ERROR_STOP on
BEGIN;
SET LOCAL plan_cache_mode = force_custom_plan;
CREATE FUNCTION pg_temp.probe_credential_plans() RETURNS void
AS '$libdir/harness', 'harness_fixture_credential_plans' LANGUAGE C;
SELECT pg_temp.probe_credential_plans();
CREATE ROLE harness_identity_probe NOLOGIN;
GRANT USAGE ON SCHEMA harness TO harness_identity_probe;
DO $$
DECLARE
    owner_a uuid := '9a000000-0000-0000-0000-000000000001';
    owner_b uuid := '9a000000-0000-0000-0000-000000000002';
    workspace_a uuid := '9b000000-0000-0000-0000-000000000001';
    workspace_b uuid := '9b000000-0000-0000-0000-000000000002';
    profile_a uuid := '9c000000-0000-0000-0000-000000000001';
    profile_b uuid := '9c000000-0000-0000-0000-000000000002';
    bundle uuid := '9d000000-0000-0000-0000-000000000001';
    observer uuid := '9e000000-0000-0000-0000-000000000001';
    runner uuid := '9e000000-0000-0000-0000-000000000002';
    binding uuid := '9f000000-0000-0000-0000-000000000001';
    hub uuid := '9f000000-0000-0000-0000-000000000002';
    witness_key bytea := decode('d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a', 'hex');
    pairing_key bytea := decode('3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c', 'hex');
    hub_key bytea := decode('fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025', 'hex');
    version bigint;
    revision_id bigint;
    schemas jsonb;
BEGIN
    IF has_table_privilege('harness_identity_probe', 'harness.app_v2_binding', 'SELECT,INSERT') OR
       has_table_privilege('harness_identity_probe', 'harness.app_v2_credential', 'SELECT,UPDATE') OR
       has_table_privilege('harness_identity_probe', 'harness.app_v2_ca_bundle', 'SELECT') OR
       has_function_privilege('harness_identity_probe',
           'harness.app_v2_put_credential(uuid,uuid,bigint,text,text,uuid,text,boolean)', 'EXECUTE') OR
       has_function_privilege('harness_identity_probe', 'harness.app_v2_revoke_binding(uuid,bigint)', 'EXECUTE') THEN
        RAISE EXCEPTION 'identity registry or credential API has ambient privileges';
    END IF;

    PERFORM harness.app_v2_add_ca(owner_a, bundle, 'fixture certificate bytes');
    version := harness.app_v2_put_credential(owner_a, profile_a, 0, 'openai_compatible',
        'https://potion.local:8443/v1', bundle, 'fixture-bearer', true);
    IF version <> 1 OR harness._app_v2_credential_resolve(owner_a, NULL) IS DISTINCT FROM profile_a THEN
        RAISE EXCEPTION 'profile creation/default did not commit inside transaction';
    END IF;
    BEGIN
        PERFORM harness.app_v2_put_credential(owner_b, profile_b, 0, 'openai_compatible',
            'https://potion.local/v1', bundle, 'different-fixture-bearer', true);
        RAISE EXCEPTION 'cross-owner CA reference passed';
    EXCEPTION WHEN invalid_parameter_value THEN NULL;
    END;
    PERFORM harness.app_v2_put_credential(owner_b, profile_b, 0, 'oauth_codex',
        'https://api.openai.com/v1', NULL, NULL, true);
    IF harness._app_v2_credential_resolve(owner_b, profile_a) IS NOT NULL OR
       harness._app_v2_credential_resolve(owner_b, NULL) IS DISTINCT FROM profile_b THEN
        RAISE EXCEPTION 'explicit missing credential fell back or crossed owners';
    END IF;
    version := harness.app_v2_put_credential(owner_a, profile_a, 1, 'openai_compatible',
        'https://potion.local/v1', bundle, 'rotated-fixture-bearer', true);
    IF version <> 2 THEN RAISE EXCEPTION 'credential version did not increase'; END IF;
    BEGIN
        PERFORM harness.app_v2_put_credential(owner_a, profile_a, 1, 'openai_compatible',
            'https://potion.local/v1', bundle, 'stale-fixture-bearer', false);
        RAISE EXCEPTION 'stale credential CAS passed';
    EXCEPTION WHEN serialization_failure THEN NULL;
    END;
    IF harness._app_v2_credential_resolve(owner_a, NULL) IS DISTINCT FROM profile_a THEN
        RAISE EXCEPTION 'stale CAS cleared the default profile';
    END IF;

    BEGIN
        INSERT INTO harness.app_v2_observer(observer_id, key_version, public_key) VALUES (observer, 1, witness_key);
        RAISE EXCEPTION 'direct registry write without operator lock passed';
    EXCEPTION WHEN insufficient_privilege THEN NULL;
    END;
    PERFORM harness.app_v2_add_observer(observer, 1, witness_key);
    BEGIN
        PERFORM harness.app_v2_put_binding(binding, 1, owner_a, workspace_a, 3, 'workspace', witness_key,
            runner, 1, observer, 1, profile_a, ARRAY['read_file'], ARRAY[1]);
        RAISE EXCEPTION 'evidence key was accepted as pairing authority';
    EXCEPTION WHEN invalid_parameter_value THEN NULL;
    END;
    BEGIN
        PERFORM harness.app_v2_put_binding(binding, 1, owner_a, workspace_a, 3, 'workspace', pairing_key,
            runner, 1, observer, 1, profile_b, ARRAY['read_file'], ARRAY[1]);
        RAISE EXCEPTION 'binding pin crossed owners';
    EXCEPTION WHEN foreign_key_violation THEN NULL;
    END;
    PERFORM harness.app_v2_put_binding(binding, 1, owner_a, workspace_a, 3, 'workspace', pairing_key,
        runner, 1, observer, 1, profile_a, ARRAY['read_file'], ARRAY[1]);
    PERFORM harness.app_v2_put_binding(hub, 1, owner_a, workspace_a, 1, 'hub', hub_key,
        NULL, NULL, NULL, NULL, NULL, ARRAY[]::text[], ARRAY[]::integer[]);
    IF (harness._app_v2_binding_client(binding, 1, owner_a, workspace_a, true)).binding_id IS DISTINCT FROM binding OR
       (harness._app_v2_binding_client(binding, 1, owner_a, workspace_b, true)).binding_id IS NOT NULL OR
       (harness._app_v2_binding_client(binding, 1, owner_b, workspace_a, true)).binding_id IS NOT NULL OR
       (harness._app_v2_binding_client(hub, 1, owner_a, workspace_a, true)).binding_id IS NOT NULL OR
       (harness._app_v2_binding_client(hub, 1, owner_a, workspace_a, false)).binding_id IS DISTINCT FROM hub THEN
        RAISE EXCEPTION 'binding failed committed CLIENT scope checks';
    END IF;
    SELECT revision INTO STRICT revision_id FROM harness.definition_alias WHERE name='harness.application';
    schemas := harness._app_v2_tool_schemas(revision_id, owner_a, workspace_a)::jsonb;
    IF schemas #>> '{0,tools,0,name}' IS DISTINCT FROM 'read_file' OR
       jsonb_array_length(schemas #> '{0,tools}') IS DISTINCT FROM 1 OR
       harness._app_v2_tool_schemas(revision_id, owner_a, workspace_b) <> '[]' THEN
        RAISE EXCEPTION 'schema eligibility did not follow the exact workspace and primitive';
    END IF;
    BEGIN
        PERFORM harness.app_v2_put_binding(binding, 2, owner_a, workspace_a, 3, 'workspace', pairing_key,
            runner, 1, observer, 1, profile_a, ARRAY['list_files'], ARRAY[1]);
        schemas := harness._app_v2_tool_schemas(revision_id, owner_a, workspace_a)::jsonb;
        IF schemas #>> '{0,tools,0,name}' IS DISTINCT FROM 'list_files' OR
           jsonb_array_length(schemas #> '{0,tools}') IS DISTINCT FROM 1 THEN
            RAISE EXCEPTION 'schema eligibility shared a cache across same-capability primitives';
        END IF;
        RAISE SQLSTATE 'P4321';
    EXCEPTION WHEN SQLSTATE 'P4321' THEN NULL;
    END;
    schemas := harness._app_v2_tool_schemas(revision_id, owner_a, workspace_a)::jsonb;
    IF schemas #>> '{0,tools,0,name}' IS DISTINCT FROM 'read_file' THEN
        RAISE EXCEPTION 'schema eligibility retained the rolled-back binding';
    END IF;
    IF NOT harness.app_v2_revoke_observer(observer, 1) THEN
        RAISE EXCEPTION 'observer revoke did not apply';
    END IF;
    IF (harness._app_v2_binding_client(binding, 1, owner_a, workspace_a, true)).binding_id IS NOT NULL THEN
        RAISE EXCEPTION 'revoked observer retained combined binding authority';
    END IF;
    IF harness._app_v2_tool_schemas(revision_id, owner_a, workspace_a) <> '[]' THEN
        RAISE EXCEPTION 'revoked observer retained primitive schema eligibility';
    END IF;
    IF NOT harness.app_v2_revoke_binding(hub, 1) THEN RAISE EXCEPTION 'hub revoke did not apply'; END IF;
    BEGIN
        PERFORM harness.app_v2_put_binding(hub, 1, owner_a, workspace_a, 1, 'workspace', hub_key,
            NULL, NULL, NULL, NULL, NULL, ARRAY[]::text[], ARRAY[]::integer[]);
        RAISE EXCEPTION 'revocation allowed stale binding version reuse';
    EXCEPTION WHEN invalid_parameter_value THEN NULL;
    END;
    -- Observer revocation does not recycle a binding slot. The explicit hub
    -- revoke did, so 63 new fixture rows and the combined binding fill it.
    FOR i IN 1..63 LOOP
        PERFORM harness.app_v2_put_binding(gen_random_uuid(), 1, owner_a, workspace_a, 1, 'workspace',
            sha256(int4send(i)), NULL, NULL, NULL, NULL, NULL, ARRAY[]::text[], ARRAY[]::integer[]);
    END LOOP;
    BEGIN
        PERFORM harness.app_v2_put_binding(gen_random_uuid(), 1, owner_a, workspace_a, 1, 'workspace',
            sha256(int4send(64)), NULL, NULL, NULL, NULL, NULL, ARRAY[]::text[], ARRAY[]::integer[]);
        RAISE EXCEPTION 'registry accepted a 65th active binding row';
    EXCEPTION WHEN program_limit_exceeded THEN NULL;
    END;
END
$$;
ROLLBACK;
