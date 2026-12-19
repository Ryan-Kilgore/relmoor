CREATE FUNCTION harness.access(args jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE target text := args->>'role';
        capability text := args->>'kind';
        target_id oid;
        stored_kind text;
BEGIN
    IF NOT EXISTS (SELECT FROM pg_roles WHERE rolname = session_user AND rolsuper) THEN
        RAISE EXCEPTION 'harness access requires a superuser login' USING ERRCODE = '42501';
    END IF;
    SELECT oid INTO target_id FROM pg_roles WHERE rolname = target AND rolcanlogin AND NOT rolsuper;
    IF NOT FOUND OR capability IS NULL OR capability NOT IN ('controller', 'worker', 'auditor', 'recipient') THEN
        RAISE EXCEPTION 'expected a non-superuser login and harness capability' USING ERRCODE = '22023';
    END IF;
    INSERT INTO harness.principal(role_id, kind) VALUES (target_id, capability)
        ON CONFLICT (role_id) DO SELECT RETURNING kind INTO STRICT stored_kind;
    IF stored_kind IS DISTINCT FROM capability THEN
        RAISE EXCEPTION 'harness capability is fixed for a registered login' USING ERRCODE = '55000';
    END IF;
    EXECUTE format('GRANT USAGE ON SCHEMA harness TO %I', target);
    RETURN jsonb_build_object('role', target, 'kind', capability);
END
$$;

REVOKE ALL ON SCHEMA harness FROM PUBLIC;
REVOKE ALL ON ALL TABLES IN SCHEMA harness FROM PUBLIC;
REVOKE ALL ON ALL SEQUENCES IN SCHEMA harness FROM PUBLIC;
REVOKE ALL ON ALL FUNCTIONS IN SCHEMA harness FROM PUBLIC;

-- Granting schema usage admits a login to the API, not to every capability.
-- Each entrypoint checks the original login before reading protected state.
GRANT EXECUTE ON FUNCTION harness.publish(jsonb), harness.admit(jsonb), harness.step(jsonb),
    harness.view_run(jsonb), harness.claim(jsonb), harness.dispatch(jsonb), harness.revoke(jsonb),
    harness.transfer(jsonb), harness.settle(jsonb), harness.record_evidence(jsonb), harness.report(jsonb),
    harness.reserve(jsonb), harness.refund(jsonb), harness.inspect(jsonb), harness.replay(jsonb),
    harness.mail_open(jsonb), harness.mail(jsonb), harness.mail_view(jsonb) TO PUBLIC;
