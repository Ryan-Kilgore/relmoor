CREATE FUNCTION harness.view_run(args jsonb) RETURNS jsonb
LANGUAGE plpgsql STABLE SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE result jsonb;
BEGIN
    PERFORM harness._require('controller');
    result := harness._public(harness._uint(args->'run', 'run'));
    IF result IS NULL THEN
        RAISE EXCEPTION 'run does not exist' USING ERRCODE = '55000';
    END IF;
    RETURN result;
END
$$;

CREATE FUNCTION harness.inspect(args jsonb) RETURNS jsonb
LANGUAGE plpgsql STABLE SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE run_id bigint;
        mailbox_id bigint;
        result jsonb;
BEGIN
    PERFORM harness._require('auditor');
    IF args ? 'mailbox' AND NOT args ? 'run' THEN
        mailbox_id := harness._uint(args->'mailbox', 'mailbox');
        SELECT jsonb_build_object('mailbox', m.id, 'store', harness._mail_store(m.id),
                'capacity', m.capacity, 'reserve', m.reserve,
                'history', (SELECT coalesce(jsonb_agg(jsonb_build_object(
                    'event', e.id, 'actor', e.actor_name, 'actorId', e.actor,
                    'command', e.command, 'target', e.target_id, 'observation', e.observation) ORDER BY e.id), '[]')
                    FROM harness.mail_event AS e WHERE e.mailbox = m.id))
        INTO result FROM harness.mailbox AS m WHERE m.id = mailbox_id;
        IF result IS NULL THEN
            RAISE EXCEPTION 'mailbox does not exist' USING ERRCODE = '55000';
        END IF;
        RETURN result;
    END IF;
    run_id := harness._uint(args->'run', 'run');
    SELECT harness._public(r.id) || jsonb_build_object(
        'budget', r.budget, 'free', r.free,
        'parent', r.parent,
        'definition', jsonb_build_object('name', d.name, 'start', d.start_node,
            'edges', (SELECT coalesce(jsonb_agg(e.spec || jsonb_build_object(
                          'ordinal', e.ordinal, 'from', e.from_node, 'command', e.command,
                          'to', e.to_node, 'kind', e.kind, 'when', e.guard::text) ORDER BY e.ordinal), '[]')
                      FROM harness.edge AS e WHERE e.revision = r.revision)),
        'operations', (SELECT coalesce(jsonb_agg(jsonb_build_object(
            'operation', o.id, 'generation', o.generation,
            'claimCreditGeneration', o.credit_generation,
            'worker', CASE WHEN o.worker IS NOT NULL THEN pg_get_userbyid(o.worker) END,
            'status', o.status, 'key', o.key, 'recipient', o.recipient,
            'report', o.report, 'obligation', o.obligation, 'firstAttempt', o.first_attempt,
            'attempts', (SELECT coalesce(jsonb_agg(jsonb_build_object(
                'attempt', a.id, 'generation', a.generation, 'worker', pg_get_userbyid(a.worker))
                ORDER BY a.id), '[]') FROM harness.attempt AS a WHERE a.operation = o.id)) ORDER BY o.id), '[]')
            FROM harness.operation AS o WHERE o.run = r.id),
        'reservations', (SELECT coalesce(jsonb_agg(jsonb_build_object(
            'parent', s.parent, 'child', s.child, 'generation', s.generation, 'held', s.held)
            ORDER BY s.child, s.generation), '[]') FROM harness.reservation AS s WHERE s.parent = r.id),
        'evidenceRecords', (SELECT coalesce(jsonb_agg(jsonb_build_object(
            'operation', e.operation, 'attempt', e.attempt, 'evidence', e.id, 'body', e.body)
            ORDER BY e.id), '[]') FROM harness.operation AS o JOIN harness.receipt AS e ON e.operation = o.id
            WHERE o.run = r.id),
        'history', (SELECT coalesce(jsonb_agg(jsonb_build_object(
            'event', h.id, 'prior', h.prior, 'kind', h.kind, 'actor', h.actor_name, 'actorId', h.actor,
            'authorityTo', h.authority_to,
            'run', h.run, 'revision', r.revision, 'command', h.command, 'edge', h.edge,
            'nodeAfter', h.node_after, 'valueAfter', h.value_after, 'observation', h.observation,
            'statusAfter', h.status_after, 'childBasis', h.child_basis,
            'incomingCreditGeneration', h.credit_generation,
            'operation', h.operation, 'attempt', h.attempt, 'generation', h.generation,
            'obligation', h.operation, 'evidence', h.evidence,
            'reservation', CASE WHEN h.reservation_child IS NOT NULL THEN
                jsonb_build_object('child', h.reservation_child, 'generation', h.reservation_generation) END)
            ORDER BY h.id), '[]') FROM harness.history AS h WHERE h.run = r.id))
    INTO result FROM harness.run AS r JOIN harness.definition AS d ON d.id = r.revision
    WHERE r.id = run_id;
    IF result IS NULL THEN
        RAISE EXCEPTION 'run does not exist' USING ERRCODE = '55000';
    END IF;
    RETURN result;
END
$$;

CREATE FUNCTION harness.replay(args jsonb) RETURNS jsonb
LANGUAGE plpgsql STABLE SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE result jsonb;
BEGIN
    PERFORM harness._require('auditor');
    SELECT jsonb_build_object('run', r.id, 'revision', r.revision,
        'observations', harness._observations(r.id),
        'value', coalesce((SELECT h.value_after FROM harness.history AS h
            WHERE h.run = r.id AND h.value_after IS NOT NULL ORDER BY h.id DESC LIMIT 1), 'null'))
    INTO result FROM harness.run AS r WHERE r.id = harness._uint(args->'run', 'run');
    IF result IS NULL THEN
        RAISE EXCEPTION 'run does not exist' USING ERRCODE = '55000';
    END IF;
    RETURN result;
END
$$;
