-- Work updates lock the operation first. _append then locks its run to serialize
-- history; graph steps only insert new operations, never lock existing ones.

CREATE FUNCTION harness._lock_operation(p_id bigint) RETURNS harness.operation
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE o harness.operation%ROWTYPE;
BEGIN
    SELECT op.* INTO o FROM harness.operation AS op WHERE op.id = p_id FOR NO KEY UPDATE;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'unknown operation %', p_id USING ERRCODE = '22023';
    END IF;
    RETURN o;
END
$$;

CREATE FUNCTION harness._check_work_claim(p_operation harness.operation, p_token bigint) RETURNS void
LANGUAGE plpgsql STABLE SET search_path = pg_catalog, harness, pg_temp AS $$
BEGIN
    IF p_operation.worker IS NULL OR p_operation.obligation = 'discharged' THEN
        RAISE EXCEPTION 'operation has no live claim' USING ERRCODE = '55000';
    END IF;
    PERFORM harness._authorize_claim(p_operation.generation, p_token, p_operation.worker);
END
$$;

-- A retired reservation stops new execution, not bookkeeping for a sent attempt.
CREATE FUNCTION harness._work_credit(p_run bigint) RETURNS bigint
LANGUAGE sql SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT harness._incoming_credit(r.parent, r.id) FROM harness.run AS r WHERE r.id = p_run
$$;

CREATE FUNCTION harness.claim(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    caller oid;
    operation_id bigint;
    o harness.operation%ROWTYPE;
BEGIN
    caller := harness._require('worker');
    IF jsonb_typeof(p_request) IS DISTINCT FROM 'object' THEN
        RAISE EXCEPTION 'claim requires an object' USING ERRCODE = '22023';
    END IF;
    IF p_request ? 'operation' THEN
        operation_id := harness._uint(p_request->'operation', 'operation');
        SELECT op.* INTO o FROM harness.operation AS op
        WHERE op.id = operation_id AND op.worker IS NULL AND op.status IN ('queued', 'reconciling')
        FOR NO KEY UPDATE SKIP LOCKED;
    ELSE
        -- Do not let a suspended child block scheduling of subsequent eligible work.
        SELECT op.* INTO o FROM harness.operation AS op JOIN harness.run AS r ON r.id = op.run
        WHERE op.worker IS NULL AND op.status IN ('queued', 'reconciling')
          AND (r.parent IS NULL OR EXISTS (SELECT 1 FROM harness.reservation AS s
               WHERE s.parent = r.parent AND s.child = r.id AND s.held))
        ORDER BY op.id LIMIT 1 FOR NO KEY UPDATE OF op SKIP LOCKED;
    END IF;
    IF NOT FOUND THEN
        RETURN 'null'::jsonb;
    END IF;
    o.credit_generation := harness._work_credit(o.run);
    IF o.credit_generation = 0 THEN
        RETURN 'null'::jsonb;
    END IF;

    -- Fresh work starts at 1; revoke already advanced the next claim's generation.
    o.generation := greatest(o.generation, 1);
    UPDATE harness.operation
    SET worker = caller, generation = o.generation, status = 'claimed', credit_generation = o.credit_generation
    WHERE id = o.id;
    PERFORM harness._append(p_run => o.run, p_kind => 'claim', p_command => 'claim',
        p_operation => o.id, p_generation => o.generation, p_credit_generation => o.credit_generation);
    RETURN jsonb_build_object('operation', o.id, 'generation', o.generation, 'worker', session_user);
END
$$;

CREATE FUNCTION harness.dispatch(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    o harness.operation%ROWTYPE;
    token bigint;
    attempt_id bigint;
BEGIN
    PERFORM harness._require('worker');
    token := harness._uint(p_request->'generation', 'generation');
    o := harness._lock_operation(harness._uint(p_request->'operation', 'operation'));
    PERFORM harness._check_work_claim(o, token);
    IF o.status <> 'claimed' THEN
        RAISE EXCEPTION 'claim has already dispatched' USING ERRCODE = '55000';
    END IF;
    IF harness._work_credit(o.run) IS DISTINCT FROM o.credit_generation THEN
        RAISE EXCEPTION 'claim does not hold the current child reservation' USING ERRCODE = '55000';
    END IF;

    INSERT INTO harness.attempt (operation, generation, worker)
    VALUES (o.id, o.generation, o.worker) RETURNING id INTO attempt_id;
    UPDATE harness.operation SET status = 'dispatched' WHERE id = o.id;
    PERFORM harness._append(p_run => o.run, p_kind => 'dispatch', p_command => 'dispatch',
        p_operation => o.id, p_attempt => attempt_id, p_generation => o.generation,
        p_credit_generation => o.credit_generation);
    RETURN jsonb_build_object('operation', o.id, 'attempt', attempt_id, 'generation', o.generation,
        'key', o.key, 'recipient', o.recipient, 'payload', o.payload);
END
$$;

CREATE FUNCTION harness.revoke(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE o harness.operation%ROWTYPE;
BEGIN
    PERFORM harness._require('controller');
    o := harness._lock_operation(harness._uint(p_request->'operation', 'operation'));
    IF o.obligation = 'discharged' THEN
        RAISE EXCEPTION 'cannot revoke a discharged operation' USING ERRCODE = '55000';
    END IF;

    o.generation := o.generation + 1;
    UPDATE harness.operation
    SET generation = o.generation, worker = NULL, status = 'reconciling', credit_generation = NULL
    WHERE id = o.id;
    PERFORM harness._append(p_run => o.run, p_kind => 'revoke', p_command => 'revoke',
        p_operation => o.id, p_generation => o.generation);
    RETURN jsonb_build_object('operation', o.id, 'generation', o.generation);
END
$$;

CREATE FUNCTION harness.transfer(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    o harness.operation%ROWTYPE;
    target_name text := p_request->>'worker';
    target_oid oid;
BEGIN
    PERFORM harness._require('controller');
    SELECT p.role_id INTO target_oid FROM harness.principal AS p
    JOIN pg_roles AS r ON r.oid = p.role_id
    WHERE p.kind = 'worker' AND r.rolname = target_name AND r.rolcanlogin;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'transfer requires a registered worker login' USING ERRCODE = '42501';
    END IF;
    o := harness._lock_operation(harness._uint(p_request->'operation', 'operation'));
    IF o.worker IS NULL OR o.worker = target_oid OR o.obligation <> 'open' THEN
        RAISE EXCEPTION 'transfer requires open work owned by another worker' USING ERRCODE = '55000';
    END IF;
    o.credit_generation := harness._work_credit(o.run);
    IF o.credit_generation = 0 THEN
        RAISE EXCEPTION 'child run has no active reservation' USING ERRCODE = '55000';
    END IF;

    o.generation := o.generation + 1;
    UPDATE harness.operation
    SET generation = o.generation, worker = target_oid, status = 'claimed', credit_generation = o.credit_generation
    WHERE id = o.id;
    PERFORM harness._append(p_run => o.run, p_kind => 'transfer', p_command => 'transfer',
        p_operation => o.id, p_generation => o.generation, p_authority_to => target_oid,
        p_credit_generation => o.credit_generation);
    RETURN jsonb_build_object('operation', o.id, 'generation', o.generation, 'worker', target_name);
END
$$;

CREATE FUNCTION harness.report(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql STABLE SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    operation_id bigint;
    result jsonb;
BEGIN
    PERFORM harness._require('controller');
    operation_id := harness._uint(p_request->'operation', 'operation');
    SELECT jsonb_build_object('operation', o.id, 'report', o.report, 'obligation', o.obligation)
    INTO result FROM harness.operation AS o WHERE o.id = operation_id;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'unknown operation %', operation_id USING ERRCODE = '22023';
    END IF;
    RETURN result;
END
$$;

CREATE FUNCTION harness.record_evidence(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    o harness.operation%ROWTYPE;
    attempt_id bigint;
    attempt_generation bigint;
    first_id bigint;
    evidence_id bigint;
    body jsonb;
    evidence_kind text;
BEGIN
    PERFORM harness._require('recipient');
    attempt_id := harness._uint(p_request->'attempt', 'attempt');
    body := p_request -> 'evidence';
    evidence_kind := body ->> 'kind';
    IF jsonb_typeof(body) IS DISTINCT FROM 'object'
        OR jsonb_typeof(body -> 'kind') IS DISTINCT FROM 'string'
        OR evidence_kind NOT IN ('applied', 'deduplicated', 'rejected', 'readbackPresent',
            'readbackAbsent', 'joinedCommitted', 'joinedNotCommitted')
        OR NOT (body ? 'value') OR NOT (body ? 'firstAttempt')
        OR jsonb_typeof(body -> 'fence') IS DISTINCT FROM 'boolean'
        OR jsonb_typeof(body -> 'drained') IS DISTINCT FROM 'boolean'
    THEN
        RAISE EXCEPTION 'invalid recipient evidence' USING ERRCODE = '22023';
    END IF;

    o := harness._lock_operation(harness._uint(p_request->'operation', 'operation'));
    SELECT a.generation INTO attempt_generation FROM harness.attempt AS a
    WHERE a.operation = o.id AND a.id = attempt_id;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'attempt does not belong to operation' USING ERRCODE = '22023';
    END IF;
    IF body -> 'firstAttempt' <> 'null'::jsonb THEN
        first_id := harness._uint(body->'firstAttempt', 'firstAttempt');
        IF NOT (o.capabilities @> '{"attribution":true}'::jsonb)
            OR evidence_kind IN ('rejected', 'readbackAbsent', 'joinedNotCommitted')
            OR (evidence_kind = 'deduplicated' AND first_id = attempt_id)
            OR (evidence_kind = 'applied' AND first_id <> attempt_id
                AND o.capabilities @> '{"idempotent":true}'::jsonb)
            OR NOT EXISTS (SELECT 1 FROM harness.attempt AS a WHERE a.operation = o.id AND a.id = first_id)
        THEN
            RAISE EXCEPTION 'invalid first-applier attribution' USING ERRCODE = '22023';
        END IF;
    END IF;

    -- Receipts can arrive for retired attempts; ingestion does not confer authority.
    INSERT INTO harness.receipt (operation, attempt, body) VALUES (o.id, attempt_id, body)
    RETURNING id INTO evidence_id;
    PERFORM harness._append(p_run => o.run, p_kind => 'evidence', p_command => 'record_evidence',
        p_operation => o.id, p_attempt => attempt_id, p_generation => attempt_generation,
        p_evidence => evidence_id);
    RETURN jsonb_build_object('evidence', evidence_id);
END
$$;

CREATE FUNCTION harness.settle(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    o harness.operation%ROWTYPE;
    token bigint;
    attempt_id bigint;
    evidence_id bigint;
    body jsonb;
    evidence_kind text;
    verified_report text;
    verified_first bigint;
    quiescent boolean;
    observation jsonb;
BEGIN
    PERFORM harness._require('worker');
    token := harness._uint(p_request->'generation', 'generation');
    o := harness._lock_operation(harness._uint(p_request->'operation', 'operation'));
    PERFORM harness._check_work_claim(o, token);

    attempt_id := harness._uint(p_request->'attempt', 'attempt');
    evidence_id := harness._uint(p_request->'evidence', 'evidence');
    SELECT r.body INTO body
    FROM harness.receipt AS r JOIN harness.attempt AS a ON (a.operation, a.id) = (r.operation, r.attempt)
    WHERE r.operation = o.id AND r.id = evidence_id AND r.attempt = attempt_id
        AND a.generation = token AND a.worker = o.worker;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'evidence does not belong to the current attempt' USING ERRCODE = '22023';
    END IF;

    evidence_kind := body ->> 'kind';
    quiescent := evidence_kind IN ('joinedCommitted', 'joinedNotCommitted')
        AND o.capabilities @> '{"fenced":true,"quiescence":true}'::jsonb
        AND body @> '{"fence":true,"drained":true}'::jsonb;
    IF quiescent THEN
        verified_report := CASE evidence_kind WHEN 'joinedCommitted' THEN 'committed' ELSE 'notCommitted' END;
    ELSIF evidence_kind = 'applied'
        OR (evidence_kind = 'deduplicated' AND o.capabilities @> '{"idempotent":true}'::jsonb)
        OR (evidence_kind = 'readbackPresent' AND o.capabilities @> '{"readback":true}'::jsonb)
    THEN
        verified_report := 'committed';
    END IF;

    IF verified_report IS NOT NULL THEN
        IF o.report <> 'unknown' AND o.report <> verified_report THEN
            RAISE EXCEPTION 'recipient evidence conflicts with the established report' USING ERRCODE = '22023';
        END IF;
        IF o.report = 'unknown' THEN
            observation := jsonb_build_object('operation', o.id, 'report', verified_report, 'value', body -> 'value');
            o.report := verified_report;
        END IF;
        IF verified_report = 'committed' THEN
            -- Ingestion already authenticated any supplied attribution against the operation.
            verified_first := (body ->> 'firstAttempt')::numeric::bigint;
            IF o.first_attempt IS NOT NULL AND verified_first IS NOT NULL AND o.first_attempt <> verified_first THEN
                RAISE EXCEPTION 'recipient evidence conflicts with the established first applier' USING ERRCODE = '22023';
            END IF;
            o.first_attempt := coalesce(o.first_attempt, verified_first);
        END IF;
    END IF;

    -- Keep the live claim while open so later receipts for this attempt can discharge it.
    IF quiescent THEN
        o.status := 'settled';
        o.obligation := 'discharged';
    ELSE
        o.status := 'reconciling';
    END IF;
    UPDATE harness.operation
    SET status = o.status, report = o.report, obligation = o.obligation, first_attempt = o.first_attempt
    WHERE id = o.id;
    PERFORM harness._append(p_run => o.run, p_kind => 'settle', p_command => 'settle',
        p_operation => o.id, p_attempt => attempt_id, p_generation => o.generation,
        p_evidence => evidence_id, p_observation => observation, p_credit_generation => o.credit_generation);
    RETURN jsonb_build_object('operation', o.id, 'report', o.report, 'obligation', o.obligation,
        'firstAttempt', o.first_attempt);
END
$$;
