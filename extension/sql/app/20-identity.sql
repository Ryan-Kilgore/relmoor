-- The three registry tables share the advisory key used in native rebuilds.
CREATE TABLE harness.app_v2_ca_bundle (
    owner uuid NOT NULL CHECK (owner <> '00000000-0000-0000-0000-000000000000'),
    ca_bundle_id uuid NOT NULL CHECK (ca_bundle_id <> '00000000-0000-0000-0000-000000000000'),
    pem text NOT NULL CHECK (octet_length(pem) BETWEEN 1 AND 81920),
    PRIMARY KEY (owner, ca_bundle_id)
);

CREATE TABLE harness.app_v2_credential (
    owner uuid NOT NULL CHECK (owner <> '00000000-0000-0000-0000-000000000000'),
    credential_id uuid NOT NULL CHECK (credential_id <> '00000000-0000-0000-0000-000000000000'),
    credential_version bigint NOT NULL CHECK (credential_version > 0),
    is_default boolean NOT NULL,
    provider_kind text NOT NULL CHECK (provider_kind IN ('oauth_codex', 'openai_compatible')),
    base_url text NOT NULL CHECK (octet_length(base_url) <= 2048 AND
        base_url COLLATE "C" ~ $re$^https://([A-Za-z0-9.-]+|\[[0-9A-Fa-f:.]+\])(:[0-9]{1,5})?(/[!-~]*)?$$re$ AND
        base_url COLLATE "C" !~ $re$[?#\\]$re$),
    ca_bundle_id uuid,
    bearer text NOT NULL DEFAULT '' CHECK (octet_length(bearer) <= 8192 AND bearer COLLATE "C" ~ '^[!-~]*$'),
    subject text NOT NULL DEFAULT '' CHECK (octet_length(subject) <= 1024 AND subject COLLATE "C" !~ '[[:cntrl:]]'),
    email text NOT NULL DEFAULT '' CHECK (octet_length(email) <= 1024 AND email COLLATE "C" !~ '[[:cntrl:]]'),
    oauth_client text NOT NULL DEFAULT '' CHECK (octet_length(oauth_client) <= 1024 AND oauth_client COLLATE "C" ~ '^[!-~]*$'),
    scope text NOT NULL DEFAULT '' CHECK (octet_length(scope) <= 4096 AND scope COLLATE "C" ~ '^[ -~]*$'),
    id_token text NOT NULL DEFAULT '' CHECK (octet_length(id_token) <= 49152 AND id_token COLLATE "C" ~ '^[!-~]*$'),
    access_token text NOT NULL DEFAULT '' CHECK (octet_length(access_token) <= 49152 AND access_token COLLATE "C" ~ '^[!-~]*$'),
    refresh_token text NOT NULL DEFAULT '' CHECK (octet_length(refresh_token) <= 49152 AND refresh_token COLLATE "C" ~ '^[!-~]*$'),
    expires bigint NOT NULL DEFAULT 0 CHECK (expires >= 0),
    earliest_refresh bigint NOT NULL DEFAULT 0 CHECK (earliest_refresh >= 0),
    PRIMARY KEY (owner, credential_id),
    FOREIGN KEY (owner, ca_bundle_id) REFERENCES harness.app_v2_ca_bundle(owner, ca_bundle_id),
    CHECK ((subject = '' AND email = '' AND oauth_client = '') OR (subject <> '' AND oauth_client <> '')),
    CHECK ((id_token = '' AND scope = '' AND access_token = '' AND refresh_token = '' AND
            expires = 0 AND earliest_refresh = 0) OR
           (id_token <> '' AND scope <> '' AND subject <> '' AND
            ((access_token = '' AND refresh_token = '' AND expires = 0 AND earliest_refresh = 0) OR
             (access_token <> '' AND expires > 0)))),
    CHECK ((provider_kind = 'oauth_codex' AND base_url = 'https://api.openai.com/v1' AND bearer = '') OR
           (provider_kind = 'openai_compatible' AND bearer <> '' AND subject = '' AND id_token = ''))
);
CREATE UNIQUE INDEX app_v2_owner_credential_default ON harness.app_v2_credential(owner) WHERE is_default;

CREATE TABLE harness.app_v2_observer (
    observer_id uuid NOT NULL CHECK (observer_id <> '00000000-0000-0000-0000-000000000000'),
    key_version bigint NOT NULL CHECK (key_version > 0),
    public_key bytea NOT NULL CHECK (octet_length(public_key) = 32 AND public_key <> decode(repeat('00', 32), 'hex')),
    revoked boolean NOT NULL DEFAULT false,
    PRIMARY KEY (observer_id, key_version)
);

CREATE TABLE harness.app_v2_binding (
    binding_id uuid PRIMARY KEY CHECK (binding_id <> '00000000-0000-0000-0000-000000000000'),
    binding_version bigint NOT NULL CHECK (binding_version > 0),
    owner uuid NOT NULL CHECK (owner <> '00000000-0000-0000-0000-000000000000'),
    workspace uuid NOT NULL CHECK (workspace <> '00000000-0000-0000-0000-000000000000'),
    role_mask integer NOT NULL CHECK (role_mask IN (1, 2, 3)),
    visibility_scope text NOT NULL CHECK (visibility_scope IN ('workspace', 'owner', 'hub')),
    pairing_key bytea NOT NULL CHECK (octet_length(pairing_key) = 32 AND pairing_key <> decode(repeat('00', 32), 'hex')),
    runner_id uuid,
    runner_incarnation bigint,
    observer_id uuid,
    observer_key_version bigint,
    credential_id uuid,
    revoked boolean NOT NULL DEFAULT false,
    registry_slot smallint UNIQUE CHECK (registry_slot BETWEEN 1 AND 64),
    FOREIGN KEY (observer_id, observer_key_version) REFERENCES harness.app_v2_observer(observer_id, key_version),
    FOREIGN KEY (owner, credential_id) REFERENCES harness.app_v2_credential(owner, credential_id),
    CHECK (revoked = (registry_slot IS NULL)),
    CHECK ((role_mask & 2 = 0 AND runner_id IS NULL AND runner_incarnation IS NULL AND
            observer_id IS NULL AND observer_key_version IS NULL) OR
           (role_mask & 2 = 2 AND runner_id IS NOT NULL AND runner_id <> '00000000-0000-0000-0000-000000000000' AND
            runner_incarnation IS NOT NULL AND runner_incarnation > 0 AND
            observer_id IS NOT NULL AND observer_key_version IS NOT NULL)),
    CHECK (role_mask & 1 = 1 OR (visibility_scope = 'workspace' AND credential_id IS NULL)),
    CHECK (visibility_scope <> 'hub' OR (role_mask = 1 AND credential_id IS NULL))
);
CREATE UNIQUE INDEX app_v2_binding_active_key ON harness.app_v2_binding(pairing_key) WHERE NOT revoked;

CREATE TABLE harness.app_v2_binding_primitive (
    binding_id uuid NOT NULL REFERENCES harness.app_v2_binding(binding_id),
    slot smallint NOT NULL CHECK (slot BETWEEN 1 AND 64),
    action text NOT NULL CHECK (octet_length(action) BETWEEN 1 AND 64 AND action COLLATE "C" ~ '^[!-~]+$'),
    version integer NOT NULL CHECK (version > 0),
    PRIMARY KEY (binding_id, action, version),
    UNIQUE (binding_id, slot),
    FOREIGN KEY (action, version) REFERENCES harness.app_primitive(action, version)
);

-- Even an owner issuing ordinary DML must first take the operator lock.
-- TRUNCATE is forbidden; a revoked binding keeps its version tombstone.
CREATE FUNCTION harness._app_v2_identity_invalidate() RETURNS trigger
    AS 'MODULE_PATHNAME', 'harness_app_v2_identity_invalidate' LANGUAGE C;
CREATE TRIGGER app_v2_binding_invalidate BEFORE INSERT OR UPDATE OR DELETE OR TRUNCATE ON harness.app_v2_binding
    FOR EACH STATEMENT EXECUTE FUNCTION harness._app_v2_identity_invalidate();
CREATE TRIGGER app_v2_binding_primitive_invalidate BEFORE INSERT OR UPDATE OR DELETE OR TRUNCATE ON harness.app_v2_binding_primitive
    FOR EACH STATEMENT EXECUTE FUNCTION harness._app_v2_identity_invalidate();
CREATE TRIGGER app_v2_observer_invalidate BEFORE INSERT OR UPDATE OR DELETE OR TRUNCATE ON harness.app_v2_observer
    FOR EACH STATEMENT EXECUTE FUNCTION harness._app_v2_identity_invalidate();
ALTER TABLE harness.app_v2_binding ENABLE ALWAYS TRIGGER app_v2_binding_invalidate;
ALTER TABLE harness.app_v2_binding_primitive ENABLE ALWAYS TRIGGER app_v2_binding_primitive_invalidate;
ALTER TABLE harness.app_v2_observer ENABLE ALWAYS TRIGGER app_v2_observer_invalidate;

CREATE FUNCTION harness._app_v2_identity_write_lock() RETURNS void
    AS 'MODULE_PATHNAME', 'harness_app_v2_identity_write_lock' LANGUAGE C;

CREATE FUNCTION harness._app_v2_identity_sync_commit() RETURNS void
    AS 'MODULE_PATHNAME', 'harness_app_v2_identity_sync_commit' LANGUAGE C;

-- Operator entrypoints deliberately have no ambient/public grants. Create a
-- new CA ID to rotate a bundle; the old ID remains immutable. Never put
-- credentials in SQL text: bind secret values with parameter logging disabled.
CREATE FUNCTION harness.app_v2_add_ca(p_owner uuid, p_ca_bundle_id uuid, p_pem text) RETURNS void
LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $$
BEGIN
    PERFORM harness._app_v2_identity_sync_commit();
    INSERT INTO harness.app_v2_ca_bundle(owner, ca_bundle_id, pem) VALUES (p_owner, p_ca_bundle_id, p_pem);
END
$$;

-- expected_version=0 creates only. Replacing a profile clears OAuth material
-- and requires fresh OAuth consent; runtime refresh has a narrower typed CAS.
CREATE FUNCTION harness.app_v2_put_credential(p_owner uuid, p_id uuid, p_expected_version bigint,
    p_kind text, p_base_url text, p_ca uuid, p_bearer text, p_default boolean) RETURNS bigint
LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $$
DECLARE result bigint;
BEGIN
    IF p_expected_version IS NULL OR p_expected_version < 0 OR p_expected_version = 9223372036854775807 THEN
        RAISE EXCEPTION 'invalid RELMOOR credential version' USING ERRCODE = '22023';
    END IF;
    PERFORM harness._app_v2_identity_sync_commit();
    -- Lock the old owner default first, before the target row. All changes
    -- roll back together if the below credential CAS refuses the operation.
    IF p_default THEN
        UPDATE harness.app_v2_credential SET is_default = false, credential_version = credential_version + 1
        WHERE owner = p_owner AND is_default AND credential_id <> p_id;
    END IF;
    IF p_expected_version = 0 THEN
        INSERT INTO harness.app_v2_credential(owner, credential_id, credential_version, is_default,
            provider_kind, base_url, ca_bundle_id, bearer)
        VALUES (p_owner, p_id, 1, p_default, p_kind, p_base_url, p_ca, coalesce(p_bearer, ''))
        ON CONFLICT (owner, credential_id) DO NOTHING RETURNING credential_version INTO result;
    ELSE
        UPDATE harness.app_v2_credential SET credential_version = credential_version + 1,
            is_default = p_default, provider_kind = p_kind, base_url = p_base_url, ca_bundle_id = p_ca,
            bearer = coalesce(p_bearer, ''), subject = '', email = '', oauth_client = '', scope = '',
            id_token = '', access_token = '', refresh_token = '', expires = 0, earliest_refresh = 0
        WHERE owner = p_owner AND credential_id = p_id AND credential_version = p_expected_version
        RETURNING credential_version INTO result;
    END IF;
    IF result IS NULL THEN
        RAISE EXCEPTION 'RELMOOR credential compare/version refused' USING ERRCODE = '40001';
    END IF;
    RETURN result;
EXCEPTION WHEN data_exception OR integrity_constraint_violation THEN
    -- Do not propagate table details containing private row contents.
    RAISE EXCEPTION 'invalid RELMOOR credential profile' USING ERRCODE = '22023';
END
$$;

CREATE FUNCTION harness._app_v2_credential_resolve(p_owner uuid, p_requested uuid) RETURNS uuid
LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $$
DECLARE result uuid;
BEGIN
    IF p_requested IS NULL THEN
        SELECT credential_id INTO result FROM harness.app_v2_credential
        WHERE owner = p_owner AND is_default FOR SHARE;
    ELSE
        SELECT credential_id INTO result FROM harness.app_v2_credential
        WHERE owner = p_owner AND credential_id = p_requested FOR SHARE;
    END IF;
    RETURN result;
END
$$;

CREATE FUNCTION harness.app_v2_add_observer(p_observer uuid, p_version bigint, p_key bytea) RETURNS void
LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $$
BEGIN
    PERFORM harness._app_v2_identity_write_lock();
    IF EXISTS (SELECT FROM harness.app_v2_binding WHERE pairing_key = p_key) OR
       EXISTS (SELECT FROM harness.app_v2_observer WHERE observer_id = p_observer AND key_version >= p_version) OR
       EXISTS (SELECT FROM harness.app_v2_observer WHERE public_key = p_key) THEN
        RAISE EXCEPTION 'RELMOOR observer requires a fresh key and a greater version' USING ERRCODE = '22023';
    END IF;
    INSERT INTO harness.app_v2_observer(observer_id, key_version, public_key) VALUES (p_observer, p_version, p_key);
END
$$;

CREATE FUNCTION harness.app_v2_revoke_observer(p_observer uuid, p_version bigint) RETURNS boolean
LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $$
BEGIN
    PERFORM harness._app_v2_identity_write_lock();
    UPDATE harness.app_v2_observer SET revoked = true
        WHERE observer_id = p_observer AND key_version = p_version AND NOT revoked;
    RETURN FOUND;
END
$$;

CREATE FUNCTION harness.app_v2_put_binding(p_binding uuid, p_version bigint, p_owner uuid, p_workspace uuid,
    p_roles integer, p_scope text, p_pairing_key bytea, p_runner uuid, p_incarnation bigint,
    p_observer uuid, p_observer_version bigint, p_credential uuid, p_actions text[], p_versions integer[])
RETURNS void LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $$
DECLARE prior_version bigint;
        free_slot smallint;
BEGIN
    PERFORM harness._app_v2_identity_write_lock();
    IF cardinality(p_actions) IS NULL OR cardinality(p_versions) IS NULL OR
       cardinality(p_actions) <> cardinality(p_versions) OR cardinality(p_actions) > 64 OR
       ((p_roles & 2) = 0 AND cardinality(p_actions) <> 0) THEN
        RAISE EXCEPTION 'invalid RELMOOR binding primitive list' USING ERRCODE = '22023';
    END IF;
    IF EXISTS (SELECT FROM harness.app_v2_observer WHERE public_key = p_pairing_key) OR
       ((p_roles & 2) = 2 AND NOT EXISTS (SELECT FROM harness.app_v2_observer
           WHERE observer_id = p_observer AND key_version = p_observer_version AND NOT revoked)) THEN
        RAISE EXCEPTION 'RELMOOR binding requires separate pairing and active observer keys' USING ERRCODE = '22023';
    END IF;
    SELECT binding_version, registry_slot INTO prior_version, free_slot
        FROM harness.app_v2_binding WHERE binding_id = p_binding FOR UPDATE;
    IF prior_version IS NOT NULL AND (p_version IS NULL OR prior_version >= p_version) THEN
        RAISE EXCEPTION 'RELMOOR binding version must increase' USING ERRCODE = '22023';
    END IF;
    IF free_slot IS NULL THEN
        SELECT candidate INTO free_slot FROM generate_series(1, 64) AS slots(candidate)
        WHERE NOT EXISTS (SELECT FROM harness.app_v2_binding WHERE registry_slot = candidate)
        ORDER BY candidate LIMIT 1;
        IF free_slot IS NULL THEN
            RAISE EXCEPTION 'RELMOOR active binding registry is full' USING ERRCODE = '54000';
        END IF;
    END IF;
    INSERT INTO harness.app_v2_binding(binding_id, binding_version, owner, workspace, role_mask,
        visibility_scope, pairing_key, runner_id, runner_incarnation, observer_id, observer_key_version,
        credential_id, registry_slot)
    VALUES (p_binding, p_version, p_owner, p_workspace, p_roles, p_scope, p_pairing_key, p_runner,
        p_incarnation, p_observer, p_observer_version, p_credential, free_slot)
    ON CONFLICT (binding_id) DO UPDATE SET binding_version = excluded.binding_version,
        owner = excluded.owner, workspace = excluded.workspace, role_mask = excluded.role_mask,
        visibility_scope = excluded.visibility_scope, pairing_key = excluded.pairing_key,
        runner_id = excluded.runner_id, runner_incarnation = excluded.runner_incarnation,
        observer_id = excluded.observer_id, observer_key_version = excluded.observer_key_version,
        credential_id = excluded.credential_id, revoked = false, registry_slot = excluded.registry_slot;
    DELETE FROM harness.app_v2_binding_primitive WHERE binding_id = p_binding;
    INSERT INTO harness.app_v2_binding_primitive(binding_id, slot, action, version)
    SELECT p_binding, ordinal, action, version
    FROM unnest(p_actions, p_versions) WITH ORDINALITY AS allowed(action, version, ordinal);
END
$$;

CREATE FUNCTION harness.app_v2_revoke_binding(p_binding uuid, p_version bigint) RETURNS boolean
LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $$
BEGIN
    PERFORM harness._app_v2_identity_write_lock();
    UPDATE harness.app_v2_binding SET revoked = true, registry_slot = NULL
        WHERE binding_id = p_binding AND binding_version = p_version AND NOT revoked;
    IF NOT FOUND THEN RETURN false; END IF;
    DELETE FROM harness.app_v2_binding_primitive WHERE binding_id = p_binding;
    RETURN true;
END
$$;

CREATE FUNCTION harness._app_v2_binding_client(p_binding_id uuid, p_binding_version bigint,
    p_owner uuid, p_workspace uuid, p_write boolean) RETURNS harness.app_v2_binding
LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $$
DECLARE result harness.app_v2_binding%ROWTYPE;
BEGIN
    PERFORM pg_advisory_xact_lock_shared(4859972357858807::bigint);
    SELECT b.* INTO result FROM harness.app_v2_binding b
    WHERE b.binding_id = p_binding_id AND b.binding_version = p_binding_version
      AND b.owner = p_owner AND b.workspace = p_workspace AND NOT b.revoked AND (b.role_mask & 1) = 1
      AND (p_write IS FALSE OR (p_write IS TRUE AND b.visibility_scope <> 'hub'))
      AND ((b.role_mask & 2) = 0 OR EXISTS (SELECT FROM harness.app_v2_observer o
          WHERE o.observer_id = b.observer_id AND o.key_version = b.observer_key_version AND NOT o.revoked FOR SHARE))
    FOR SHARE OF b;
    IF NOT FOUND THEN RETURN NULL; END IF;
    RETURN result;
END
$$;

REVOKE ALL ON harness.app_v2_ca_bundle, harness.app_v2_credential, harness.app_v2_observer,
    harness.app_v2_binding, harness.app_v2_binding_primitive FROM PUBLIC;
REVOKE ALL ON FUNCTION harness._app_v2_identity_invalidate(), harness._app_v2_identity_write_lock(),
    harness._app_v2_identity_sync_commit(),
    harness.app_v2_add_ca(uuid, uuid, text),
    harness.app_v2_put_credential(uuid, uuid, bigint, text, text, uuid, text, boolean),
    harness._app_v2_credential_resolve(uuid, uuid), harness.app_v2_add_observer(uuid, bigint, bytea),
    harness.app_v2_revoke_observer(uuid, bigint),
    harness.app_v2_put_binding(uuid, bigint, uuid, uuid, integer, text, bytea, uuid, bigint, uuid, bigint, uuid, text[], integer[]),
    harness.app_v2_revoke_binding(uuid, bigint), harness._app_v2_binding_client(uuid, bigint, uuid, uuid, boolean)
    FROM PUBLIC;

-- A customized ALTER DEFAULT PRIVILEGES must not silently expose identity or
-- secrets in either installation path.
DO $$
BEGIN
    IF EXISTS (SELECT FROM pg_catalog.pg_class c CROSS JOIN LATERAL pg_catalog.aclexplode(c.relacl) a
        WHERE c.relnamespace = 'harness'::regnamespace AND starts_with(c.relname::text, 'app_v2_')
          AND a.grantee <> c.relowner) OR
       EXISTS (SELECT FROM pg_catalog.pg_proc p CROSS JOIN LATERAL
          pg_catalog.aclexplode(coalesce(p.proacl, pg_catalog.acldefault('f', p.proowner))) a
        WHERE p.pronamespace = 'harness'::regnamespace AND
          (starts_with(p.proname::text, 'app_v2_') OR starts_with(p.proname::text, '_app_v2_'))
          AND a.grantee <> p.proowner) THEN
        RAISE EXCEPTION 'unexpected RELMOOR identity catalog grants' USING ERRCODE = '42501';
    END IF;
END
$$;
