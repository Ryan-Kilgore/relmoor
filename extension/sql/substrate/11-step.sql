CREATE OR REPLACE FUNCTION harness._step(p_request jsonb, p_public boolean) RETURNS jsonb
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE
    run_id bigint;
    caller oid;
    managed oid;
    requested_command text;
    current_run harness.run%ROWTYPE;
    candidate harness.edge%ROWTYPE;
    selected harness.edge%ROWTYPE;
    child_views jsonb;
    child_basis jsonb;
    all_children_done boolean;
    projected jsonb;
    observed jsonb;
    next_value jsonb;
    next_status text;
    credit bigint;
    operation_id bigint;
    spent bigint := 0;
    child_spec jsonb;
    child_revision bigint;
    child_id bigint;
    snapshot jsonb;
BEGIN
    caller := harness._require('controller');
    run_id := harness._uint(p_request->'run', 'run');
    IF jsonb_typeof(p_request->'command') IS DISTINCT FROM 'string' THEN
        RAISE EXCEPTION 'harness command must be a string' USING ERRCODE = '22023';
    END IF;
    requested_command := p_request->>'command';
    SELECT r.* INTO current_run FROM harness.run AS r WHERE r.id = run_id FOR NO KEY UPDATE;
    IF NOT FOUND OR current_run.status <> 'running' THEN
        RAISE EXCEPTION 'harness run % is not running', run_id USING ERRCODE = '55000';
    END IF;
    SELECT d.managed_controller INTO STRICT managed FROM harness.definition AS d
    WHERE d.id = current_run.revision;
    IF p_public IS NULL OR (p_public AND managed IS NOT NULL)
        OR (NOT p_public AND managed IS DISTINCT FROM caller) THEN
        RAISE EXCEPTION 'harness run % requires its designated transition entrypoint', run_id USING ERRCODE = '42501';
    END IF;
    credit := harness._incoming_credit(current_run.parent, run_id);
    IF credit = 0 THEN
        RAISE EXCEPTION 'child run has no active reservation' USING ERRCODE = '55000';
    END IF;

    FOR candidate IN
        SELECT e.* FROM harness.edge AS e
        WHERE e.revision = current_run.revision AND e.from_node = current_run.node
          AND e.command = requested_command
    LOOP
        IF candidate.guard IS NOT NULL THEN
            IF projected IS NULL THEN
                SELECT f.views, f.basis, f.all_done INTO child_views, child_basis, all_children_done
                FROM harness._child_frame(run_id) AS f;
                observed := harness._observations(run_id);
                projected := jsonb_build_object('input', current_run.input, 'value', current_run.value,
                    'observations', observed, 'children', child_views);
            END IF;
            CONTINUE WHEN jsonb_path_match(projected, candidate.guard, '{}'::jsonb, true) IS NOT TRUE;
        END IF;
        IF selected.ordinal IS NOT NULL THEN
            RAISE EXCEPTION 'ambiguous harness command % on run %', requested_command, run_id USING ERRCODE = '55000';
        END IF;
        selected := candidate;
    END LOOP;
    IF selected.ordinal IS NULL THEN
        RAISE EXCEPTION 'no permitted harness edge for command % on run %', requested_command, run_id
            USING ERRCODE = '55000';
    END IF;

    next_value := current_run.value;
    CASE selected.kind
        WHEN 'move', 'finish' THEN
            next_value := coalesce(selected.spec->'value', next_value);
        WHEN 'effect' THEN
            operation_id := nextval('harness.operation_id_seq');
            INSERT INTO harness.operation (id, run, recipient, key, payload, capabilities)
            VALUES (operation_id, run_id, selected.spec->>'recipient',
                coalesce(selected.spec->>'key', '@harness/' || operation_id::text),
                selected.spec->'payload', selected.spec->'capabilities');
        WHEN 'fork' THEN
            spent := jsonb_array_length(selected.spec->'children');
            IF spent > current_run.free THEN
                RAISE EXCEPTION 'insufficient harness credits for fork on run %', run_id USING ERRCODE = '55000';
            END IF;
            -- Validate the entire selected fork before creating any children.
            IF EXISTS (
                SELECT 1
                FROM jsonb_array_elements(selected.spec->'children') AS f(child)
                JOIN harness.definition AS d ON d.id =
                    CASE WHEN f.child->'revision' = '"self"'::jsonb THEN current_run.revision
                         ELSE (f.child->'revision')::bigint END
                WHERE d.managed_controller IS NOT NULL
            ) THEN
                RAISE EXCEPTION 'harness fork cannot create a managed revision' USING ERRCODE = '42501';
            END IF;
            FOR child_spec IN
                SELECT f.child FROM jsonb_array_elements(selected.spec->'children')
                    WITH ORDINALITY AS f(child, ordinal) ORDER BY f.ordinal
            LOOP
                child_revision := CASE WHEN child_spec->'revision' = '"self"'::jsonb THEN current_run.revision
                    ELSE (child_spec->'revision')::bigint END;
                child_id := harness._graph_insert_run(child_revision, run_id, child_spec->'input', current_run.budget);
                PERFORM harness._graph_record_reservation(run_id, child_id, 1);
            END LOOP;
        WHEN 'join' THEN
            IF child_views IS NULL THEN
                SELECT f.views, f.basis, f.all_done INTO child_views, child_basis, all_children_done
                FROM harness._child_frame(run_id) AS f;
            END IF;
            IF NOT all_children_done THEN
                RAISE EXCEPTION 'harness run % has unfinished direct children', run_id USING ERRCODE = '55000';
            END IF;
            next_value := selected.spec->'value';
            IF next_value IS NULL THEN
                SELECT coalesce(jsonb_agg(v.child->'value' ORDER BY v.ordinal), '[]') INTO next_value
                FROM jsonb_array_elements(child_views) WITH ORDINALITY AS v(child, ordinal);
            END IF;
    END CASE;

    next_status := CASE WHEN selected.kind = 'finish' THEN 'done' ELSE 'running' END;
    UPDATE harness.run AS r
    SET node = selected.to_node, value = next_value,
        status = next_status,
        free = r.free - spent
    WHERE r.id = run_id;
    PERFORM harness._append(p_run => run_id, p_kind => 'step', p_command => requested_command,
        p_operation => operation_id, p_edge => selected.ordinal, p_node => selected.to_node,
        p_value => CASE WHEN next_value IS DISTINCT FROM current_run.value THEN next_value END,
        p_status => next_status, p_child_basis => child_basis, p_credit_generation => credit);

    IF NOT p_public THEN
        RETURN CASE WHEN operation_id IS NULL THEN '{}'::jsonb
            ELSE jsonb_build_object('operation', operation_id) END;
    END IF;
    snapshot := harness._public(run_id, observed);
    IF operation_id IS NOT NULL THEN
        snapshot := snapshot || jsonb_build_object('operation', operation_id);
    END IF;
    RETURN snapshot;
END
$$;
REVOKE ALL ON FUNCTION harness._step(jsonb, boolean) FROM PUBLIC;

CREATE OR REPLACE FUNCTION harness.step(p_request jsonb) RETURNS jsonb
LANGUAGE sql SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT harness._step(p_request, true)
$$;
