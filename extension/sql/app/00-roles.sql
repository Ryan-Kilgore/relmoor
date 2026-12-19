-- Application v1 is private to the native worker. These principals cannot log in
-- or be reached through SET ROLE. access() intentionally registers only logins;
-- the worker temporarily assumes these NOLOGIN principals for substrate calls.
DO $$
DECLARE capability text;
        role_name name;
        r pg_roles%ROWTYPE;
        stored_kind text;
BEGIN
    IF current_setting('server_encoding') <> 'UTF8' THEN
        RAISE EXCEPTION 'RELMOOR requires a UTF8 database';
    END IF;
    FOREACH capability IN ARRAY ARRAY['controller', 'worker', 'recipient'] LOOP
        role_name := 'harness_app_' || capability;
        IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = role_name) THEN
            BEGIN
                EXECUTE format('CREATE ROLE %I NOLOGIN NOINHERIT', role_name);
            EXCEPTION WHEN duplicate_object THEN
                NULL; -- another database in this cluster provisioned it
            END;
        END IF;
        SELECT * INTO STRICT r FROM pg_roles WHERE rolname = role_name;
        IF r.rolcanlogin OR r.rolsuper OR r.rolinherit OR r.rolcreaterole OR r.rolcreatedb
            OR r.rolreplication OR r.rolbypassrls OR EXISTS (
                SELECT 1 FROM pg_auth_members WHERE roleid = r.oid OR member = r.oid
            ) THEN
            RAISE EXCEPTION 'application principal % is not private', role_name;
        END IF;
        INSERT INTO harness.principal (role_id, kind) VALUES (r.oid, capability)
            ON CONFLICT (role_id) DO SELECT RETURNING kind INTO STRICT stored_kind;
        IF stored_kind IS DISTINCT FROM capability THEN
            RAISE EXCEPTION 'application principal % has an incompatible capability', role_name;
        END IF;
        EXECUTE format('GRANT USAGE ON SCHEMA harness TO %I', role_name);
    END LOOP;
END
$$;

CREATE FUNCTION harness._app_transition(text, jsonb) RETURNS jsonb
    AS 'MODULE_PATHNAME', 'harness_app_transition' LANGUAGE C STRICT;
REVOKE ALL ON FUNCTION harness._app_transition(text, jsonb) FROM PUBLIC;

