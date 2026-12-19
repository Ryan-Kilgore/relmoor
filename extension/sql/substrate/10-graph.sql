CREATE OR REPLACE FUNCTION harness._graph_name(p_value jsonb) RETURNS text
LANGUAGE plpgsql IMMUTABLE SET search_path = pg_catalog, harness, pg_temp AS $$
BEGIN
    IF jsonb_typeof(p_value) IS DISTINCT FROM 'string' OR p_value = '""'::jsonb THEN
        RAISE EXCEPTION 'harness name must be a nonempty string' USING ERRCODE = '22023';
    END IF;
    RETURN p_value #>> '{}';
END
$$;

CREATE OR REPLACE FUNCTION harness.publish(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    alias_name text;
    body jsonb;
    new_revision bigint;
    child_revision bigint;
BEGIN
    PERFORM harness._require('controller');
    alias_name := harness._graph_name(p_request->'name');
    body := p_request->'definition';
    IF body IS NULL THEN
        RAISE EXCEPTION 'harness definition is required' USING ERRCODE = '22023';
    END IF;
    PERFORM harness._validate_definition(body);

    -- A numeric pin must already exist; only "self" can refer to the new revision.
    FOR child_revision IN
        SELECT harness._uint(f.child->'revision', 'child revision')
        FROM jsonb_array_elements(body->'edges') AS e(spec)
        CROSS JOIN LATERAL jsonb_array_elements(CASE WHEN e.spec->>'kind' = 'fork'
            THEN e.spec->'children' ELSE '[]'::jsonb END) AS f(child)
        WHERE f.child->'revision' <> '"self"'::jsonb
    LOOP
        PERFORM 1 FROM harness.definition AS d WHERE d.id = child_revision;
        IF NOT FOUND THEN
            RAISE EXCEPTION 'unknown harness child revision %', child_revision USING ERRCODE = '22023';
        END IF;
    END LOOP;

    INSERT INTO harness.definition (name, start_node)
    VALUES (alias_name, body->>'start') RETURNING id INTO new_revision;
    INSERT INTO harness.edge (revision, ordinal, from_node, command, to_node, kind, guard, spec)
    SELECT new_revision, e.ordinal, e.spec->>'from', e.spec->>'command', e.spec->>'to', e.spec->>'kind',
           (e.spec->>'when')::jsonpath, e.spec - ARRAY['from', 'command', 'to', 'kind', 'when']
    FROM jsonb_array_elements(body->'edges') WITH ORDINALITY AS e(spec, ordinal);

    INSERT INTO harness.definition_alias (name, revision) VALUES (alias_name, new_revision)
    ON CONFLICT (name) DO UPDATE SET revision = excluded.revision;
    RETURN jsonb_build_object('revision', new_revision, 'name', alias_name);
END
$$;

CREATE OR REPLACE FUNCTION harness._graph_insert_run(p_revision bigint, p_parent bigint, p_input jsonb, p_budget bigint)
RETURNS bigint LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    new_run bigint;
    start_node text;
BEGIN
    INSERT INTO harness.run (revision, parent, node, input, budget, free)
    SELECT d.id, p_parent, d.start_node, p_input, p_budget, p_budget
    FROM harness.definition AS d WHERE d.id = p_revision
    RETURNING id, node INTO new_run, start_node;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'unknown harness revision %', p_revision USING ERRCODE = '22023';
    END IF;
    PERFORM harness._append(p_run => new_run, p_kind => 'admit', p_command => 'admit',
        p_node => start_node, p_status => 'running');
    RETURN new_run;
END
$$;

CREATE OR REPLACE FUNCTION harness._admit(p_request jsonb, p_public boolean) RETURNS jsonb
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    alias_name text;
    caller oid;
    managed oid;
    pinned_revision bigint;
    initial_input jsonb;
    initial_budget bigint;
    new_run bigint;
BEGIN
    caller := harness._require('controller');
    alias_name := harness._graph_name(p_request->'name');
    initial_input := p_request->'input';
    IF initial_input IS NULL THEN
        RAISE EXCEPTION 'harness input is required' USING ERRCODE = '22023';
    END IF;
    initial_budget := harness._uint(p_request->'budget', 'budget', 0);
    SELECT a.revision, d.managed_controller INTO pinned_revision, managed
    FROM harness.definition_alias AS a JOIN harness.definition AS d ON d.id = a.revision
    WHERE a.name = alias_name;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'unknown harness definition %', alias_name USING ERRCODE = '22023';
    END IF;
    IF p_public IS NULL OR (p_public AND managed IS NOT NULL)
        OR (NOT p_public AND managed IS DISTINCT FROM caller) THEN
        RAISE EXCEPTION 'harness revision % requires its designated admission entrypoint', pinned_revision
            USING ERRCODE = '42501';
    END IF;
    new_run := harness._graph_insert_run(pinned_revision, NULL, initial_input, initial_budget);
    RETURN harness._public(new_run);
END
$$;
REVOKE ALL ON FUNCTION harness._admit(jsonb, boolean) FROM PUBLIC;

CREATE OR REPLACE FUNCTION harness.admit(p_request jsonb) RETURNS jsonb
LANGUAGE sql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT harness._admit(p_request, true)
$$;

-- The caller holds the parent run lock and debits one credit for this row.
CREATE OR REPLACE FUNCTION harness._graph_record_reservation(p_parent bigint, p_child bigint, p_generation bigint)
RETURNS void LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
BEGIN
    INSERT INTO harness.reservation (parent, child, generation) VALUES (p_parent, p_child, p_generation);
    PERFORM harness._append(p_run => p_parent, p_kind => 'reserve', p_command => 'reserve',
        p_reservation_child => p_child, p_reservation_generation => p_generation);
END
$$;

CREATE OR REPLACE FUNCTION harness._child_frame(p_parent bigint, OUT views jsonb, OUT basis jsonb, OUT all_done boolean)
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
BEGIN
    -- The parent lock prevents new children. Stabilize the existing public
    -- values before taking a fresh snapshot of values AND their event coordinates.
    -- A fixed-snapshot writer with a changed child gets serialization failure.
    PERFORM c.id FROM harness.run AS c WHERE c.parent = p_parent ORDER BY c.id FOR SHARE;
    SELECT coalesce(jsonb_agg(jsonb_build_object('run', c.id, 'status', c.status, 'value', c.value)
                             ORDER BY c.id), '[]'),
           coalesce(jsonb_agg(jsonb_build_object('run', c.id, 'event', (
               SELECT h.id FROM harness.history AS h WHERE h.run = c.id ORDER BY h.id DESC LIMIT 1))
               ORDER BY c.id), '[]'),
           coalesce(bool_and(c.status = 'done'), true)
    INTO views, basis, all_done FROM harness.run AS c WHERE c.parent = p_parent;
END
$$;

-- Credit and generation changes serialize only on the addressed parent run.
CREATE OR REPLACE FUNCTION harness._graph_lock_parent(p_parent bigint, p_child bigint) RETURNS bigint
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE remaining bigint;
BEGIN
    SELECT r.free INTO remaining FROM harness.run AS r
    WHERE r.id = p_parent AND EXISTS (SELECT 1 FROM harness.run AS c WHERE c.id = p_child AND c.parent = p_parent)
    FOR NO KEY UPDATE OF r;
    IF NOT FOUND THEN
        RAISE EXCEPTION 'harness run % is not a direct child of %', p_child, p_parent USING ERRCODE = '55000';
    END IF;
    RETURN remaining;
END
$$;

CREATE OR REPLACE FUNCTION harness.reserve(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    parent_id bigint;
    child_id bigint;
    remaining bigint;
    new_generation bigint;
BEGIN
    PERFORM harness._require('controller');
    parent_id := harness._uint(p_request->'parent', 'parent');
    child_id := harness._uint(p_request->'child', 'child');
    remaining := harness._graph_lock_parent(parent_id, child_id);
    IF remaining = 0 OR EXISTS (
        SELECT 1 FROM harness.reservation AS r WHERE r.parent = parent_id AND r.child = child_id AND r.held
    ) THEN
        RAISE EXCEPTION 'harness credit unavailable or already held for child % of %', child_id, parent_id
            USING ERRCODE = '55000';
    END IF;
    SELECT coalesce(max(r.generation), 0) + 1 INTO new_generation
    FROM harness.reservation AS r WHERE r.parent = parent_id AND r.child = child_id;
    UPDATE harness.run AS r SET free = r.free - 1 WHERE r.id = parent_id;
    PERFORM harness._graph_record_reservation(parent_id, child_id, new_generation);
    RETURN jsonb_build_object('parent', parent_id, 'child', child_id, 'generation', new_generation, 'held', true);
END
$$;

CREATE OR REPLACE FUNCTION harness.refund(p_request jsonb) RETURNS jsonb
LANGUAGE plpgsql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    parent_id bigint;
    child_id bigint;
    requested_generation bigint;
    still_held boolean;
BEGIN
    PERFORM harness._require('controller');
    parent_id := harness._uint(p_request->'parent', 'parent');
    child_id := harness._uint(p_request->'child', 'child');
    requested_generation := harness._uint(p_request->'generation', 'generation');
    PERFORM harness._graph_lock_parent(parent_id, child_id);
    UPDATE harness.reservation AS r SET held = false
    WHERE r.parent = parent_id AND r.child = child_id AND r.generation = requested_generation AND r.held;
    IF FOUND THEN
        UPDATE harness.run AS r SET free = r.free + 1 WHERE r.id = parent_id;
        PERFORM harness._append(p_run => parent_id, p_kind => 'refund', p_command => 'refund',
            p_reservation_child => child_id, p_reservation_generation => requested_generation);
        RETURN jsonb_build_object('released', true, 'held', false);
    END IF;
    SELECT EXISTS (SELECT 1 FROM harness.reservation AS r
        WHERE r.parent = parent_id AND r.child = child_id AND r.held) INTO still_held;
    RETURN jsonb_build_object('released', false, 'held', still_held);
END
$$;
