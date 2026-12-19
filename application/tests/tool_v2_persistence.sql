-- Run as the session superuser with psql -X -v ON_ERROR_STOP=1
-- -f application/tests/tool_v2_persistence.sql on an isolated fixture build.
-- The temporary C aliases exercise persistence below the native proof gate.
BEGIN;
CREATE TEMP TABLE harness_tool_fixture_namespace(x integer);
CREATE FUNCTION pg_temp._app_v2_issue_tool(uuid, bigint, integer, integer, text, bigint,
    uuid, uuid, uuid, bigint, uuid, bigint, uuid, bigint,
    OUT result integer, OUT operation bigint, OUT attempt bigint, OUT generation bigint, OUT nonce bytea,
    OUT arguments_json bytea, OUT arguments_sha256 bytea, OUT snapshot_sha256 bytea)
RETURNS record AS 'harness', 'harness_app_v2_fixture_issue_tool' LANGUAGE C STRICT
SET search_path = pg_catalog, harness, pg_temp;
CREATE FUNCTION pg_temp._app_v2_tool_finish(bigint, jsonb, jsonb, bytea, bytea, bytea) RETURNS integer
AS 'harness', 'harness_app_v2_fixture_tool_finish' LANGUAGE C
SET search_path = pg_catalog, harness, pg_temp;
DO $$
DECLARE
    owner_id constant uuid := gen_random_uuid();
    workspace_id constant uuid := gen_random_uuid();
    binding_id constant uuid := gen_random_uuid();
    runner_id constant uuid := gen_random_uuid();
    observer_id constant uuid := gen_random_uuid();
    sessions uuid[] := ARRAY[]::uuid[];
    executions bigint[] := ARRAY[]::bigint[];
    invocation constant text := '{ "content" : "marker", "path" : "cut.txt" }';
    opened record;
    prompted record;
    exec bigint;
    first_offer record;
    chunk_a constant bytea := decode('f09f', 'hex');
    chunk_b constant bytea := decode('00ff5c220a01', 'hex');
    chunk_c constant bytea := decode('99825c22090d' || repeat('61', 131058), 'hex');
    chunk_digest bytea;
    completion constant jsonb := '{"outcome":1,"final_sequence":3,"exit_code":0,"signal":null,"truncated":false,"detail":""}';
    verified_at_native_gate constant jsonb := '{"fixture_only":true}';
    reference_item jsonb;
    rendered_text text;
    expanded jsonb;
    expanded_bytes integer;
    latest_before bigint;
    archive_through bigint;
    summary_before bigint;
BEGIN
    PERFORM harness.app_v2_put_credential(owner_id, gen_random_uuid(), 0,
        'oauth_codex', 'https://api.openai.com/v1', NULL, NULL, true);
    FOR i IN 1..3 LOOP
        SELECT * INTO STRICT opened FROM harness._app_v2_session_command(1, owner_id, workspace_id,
            gen_random_uuid(), sha256('open'::bytea), NULL, 0, 'fixture-model', NULL, NULL, NULL, NULL, NULL);
        SELECT * INTO STRICT prompted FROM harness._app_v2_session_command(3, owner_id, workspace_id,
            gen_random_uuid(), sha256('prompt'::bytea), opened.session, 0, NULL, 'v2 tools persistence',
            NULL, NULL, NULL, NULL);
        exec := prompted.execution;
        IF i <= 2 THEN sessions := array_append(sessions, opened.session); END IF;
        PERFORM harness._app_v2_step(exec, 'infer');
        UPDATE harness.app_execution SET epoch=1 WHERE id=exec;
        INSERT INTO harness.app_inference(execution, epoch) VALUES (exec, 1);
        IF i = 3 THEN
            IF harness._app_v2_store_final(exec, 1,
                jsonb_build_array(jsonb_build_object('type', 'function_call', 'call_id', 'call-v2',
                    'name', 'write_file', 'arguments',
                    '{"path":"cut.txt","content":"marker","\u0070ath":"cut.txt"}'::text))::text,
                'text must not commit', 'oauth_codex', 'fixture-model', 0, 0, 0, 0, 0, false) <> 1
            THEN RAISE EXCEPTION 'duplicate decoded argument key was accepted'; END IF;
            IF EXISTS (SELECT FROM harness.app_tool WHERE execution = exec)
                OR EXISTS (SELECT FROM harness.app_inference WHERE execution = exec AND state <> 'failed')
                OR EXISTS (SELECT FROM harness.app_event WHERE execution = exec AND kind IN ('assistant_message', 'usage'))
            THEN RAISE EXCEPTION 'invalid calls partially committed their provider result'; END IF;
        ELSE
            IF harness._app_v2_store_final(exec, 1,
                jsonb_build_array(jsonb_build_object('type', 'function_call', 'call_id', 'call-v2',
                    'name', 'write_file', 'arguments', invocation))::text,
                '', 'oauth_codex', 'fixture-model', 0, 0, 0, 0, 0, false) <> 0
            THEN RAISE EXCEPTION 'valid provider result did not commit'; END IF;
            IF (SELECT state FROM harness.app_execution WHERE id = exec) <> 'waiting'
            THEN RAISE EXCEPTION 'valid call did not move its execution to waiting'; END IF;
            executions := array_append(executions, exec);
        END IF;
    END LOOP;

    -- Abort after claiming, dispatching and appending the offer. Neither the
    -- attempt nor its residual fencing row can escape the rollback boundary.
    SELECT latest INTO latest_before FROM harness.app_session WHERE id=sessions[1];
    BEGIN
        SELECT * INTO STRICT first_offer FROM pg_temp._app_v2_issue_tool(sessions[1], executions[1], 1, 1,
            'write_file', 1, owner_id, workspace_id, binding_id, 1, runner_id, 1, observer_id, 1);
        IF first_offer.result <> 2 THEN RAISE EXCEPTION 'first offer did not issue'; END IF;
        RAISE serialization_failure;
    EXCEPTION WHEN serialization_failure THEN NULL;
    END;
    IF EXISTS (SELECT FROM harness.operation WHERE run=executions[1]) OR
        EXISTS (SELECT FROM harness.app_event WHERE execution=executions[1] AND kind='tool_offered') OR
        EXISTS (SELECT FROM harness.app_v2_tool_grant WHERE session=sessions[1]) OR
        EXISTS (SELECT FROM harness.app_tool WHERE execution=executions[1] AND operation IS NOT NULL) OR
        EXISTS (SELECT FROM harness.app_residual WHERE workspace=workspace_id::text) OR
        (SELECT latest FROM harness.app_session WHERE id=sessions[1]) <> latest_before THEN
        RAISE EXCEPTION 'offer escaped rollback';
    END IF;
    SELECT * INTO STRICT first_offer FROM pg_temp._app_v2_issue_tool(sessions[1], executions[1], 1, 1,
        'write_file', 1, owner_id, workspace_id, binding_id, 1, runner_id, 1, observer_id, 1);
    IF first_offer.result <> 2 OR first_offer.arguments_json <> convert_to(invocation, 'UTF8') OR
        first_offer.arguments_sha256 <> sha256(convert_to(invocation, 'UTF8')) OR
        NOT EXISTS (SELECT FROM harness.app_event e JOIN harness.app_tool i USING (operation)
            WHERE e.execution=executions[1] AND e.kind='tool_offered' AND i.arguments_json=first_offer.arguments_json) THEN
        RAISE EXCEPTION 'offer did not preserve exact arguments';
    END IF;
    SELECT latest INTO latest_before FROM harness.app_session WHERE id=sessions[1];
    IF (SELECT result FROM pg_temp._app_v2_issue_tool(sessions[1], executions[1], 1, 1,
        'write_file', 1, owner_id, workspace_id, binding_id, 1, runner_id, 1, observer_id, 1)) <> 11 OR
        (SELECT latest FROM harness.app_session WHERE id=sessions[1]) <> latest_before THEN
        RAISE EXCEPTION 'retry minted another grant';
    END IF;
    IF (SELECT result FROM pg_temp._app_v2_issue_tool(sessions[2], executions[2], 1, 1,
        'write_file', 1, owner_id, workspace_id, binding_id, 1, runner_id, 1, observer_id, 1)) <> 9 THEN
        RAISE EXCEPTION 'unresolved workspace write did not block a sibling';
    END IF;
    -- A mapped legacy residual fences the workspace across resources, even
    -- when the ordinary v2 residual probe has no matching row.
    BEGIN
        PERFORM harness._app_v2_map_legacy_scope('tool-fixture-legacy', 'tool-fixture-workspace', owner_id, workspace_id);
        UPDATE harness.app_residual SET workspace='tool-fixture-workspace', resource='unrelated-resource'
        WHERE operation=first_offer.operation;
        IF (SELECT result FROM pg_temp._app_v2_issue_tool(sessions[2], executions[2], 1, 1,
            'write_file', 1, owner_id, workspace_id, binding_id, 1, runner_id, 1, observer_id, 1)) <> 9 THEN
            RAISE EXCEPTION 'mapped legacy residual no longer fences a v2 offer';
        END IF;
        RAISE serialization_failure;
    EXCEPTION WHEN serialization_failure THEN NULL;
    END;
    BEGIN
        UPDATE harness.app_v2_tool_grant SET runner_incarnation=2 WHERE operation=first_offer.operation;
        RAISE EXCEPTION 'grant unexpectedly mutable';
    EXCEPTION WHEN object_not_in_prerequisite_state THEN NULL;
    END;
    BEGIN
        UPDATE harness.app_tool SET arguments_json=convert_to('{}', 'UTF8') WHERE operation=first_offer.operation;
        RAISE EXCEPTION 'grant input unexpectedly mutable';
    EXCEPTION WHEN object_not_in_prerequisite_state THEN NULL;
    END;

    IF harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[1], ARRAY[chunk_a]) <> 12 THEN
        RAISE EXCEPTION 'chunk accepted before receipt';
    END IF;
    UPDATE harness.app_tool SET received=true WHERE operation=first_offer.operation;
    IF harness._app_v2_write_chunks(first_offer.operation, 2, ARRAY[1], ARRAY[chunk_a]) <> 12 OR
       harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[1, 2],
            ARRAY[chunk_a, decode(repeat('61', 131072), 'hex')]) <> 13 OR
       EXISTS (SELECT FROM harness.app_tool_chunk WHERE operation=first_offer.operation) THEN
        RAISE EXCEPTION 'gap or overflowing batch wrote output';
    END IF;
    IF harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[1], ARRAY[chunk_a]) <> 0 THEN
        RAISE EXCEPTION 'initial output chunk failed';
    END IF;
    SELECT latest INTO STRICT archive_through FROM harness.app_session WHERE id=sessions[1];
    PERFORM harness._app_v2_record_archive(sessions[1], 1, archive_through, 'fixture://tool-prefix', sha256('prefix'::bytea));
    SELECT summary_revision INTO STRICT summary_before FROM harness.app_v2_session WHERE session=sessions[1];
    IF harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[2, 2], ARRAY[chunk_a, NULL::bytea]) <> 12 OR
       harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[2, 2], ARRAY[NULL::bytea, chunk_b]) <> 13 THEN
        RAISE EXCEPTION 'chunk validation changed first-error precedence';
    END IF;
    BEGIN
        IF harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[1, 2, 1], ARRAY[chunk_a, chunk_b, chunk_c]) <> 0 THEN
            RAISE EXCEPTION 'valid mixed batch failed before the rollback cut';
        END IF;
        RAISE serialization_failure;
    EXCEPTION WHEN serialization_failure THEN NULL;
    END;
    IF (SELECT latest FROM harness.app_session WHERE id=sessions[1]) <> archive_through OR
       (SELECT summary_revision FROM harness.app_v2_session WHERE session=sessions[1]) <> summary_before OR
       EXISTS (SELECT FROM harness.app_tool_chunk WHERE operation=first_offer.operation AND sequence > 1) OR
       EXISTS (SELECT FROM harness.app_event WHERE session=sessions[1] AND sequence > archive_through) OR
       NOT EXISTS (SELECT FROM harness.app_tool WHERE operation=first_offer.operation AND (last_chunk, output_bytes)=(1,2)) THEN
        RAISE EXCEPTION 'rolled-back suffix leaked chunks, history, tool counts, or a watch revision';
    END IF;
    IF harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[1, 2, 1], ARRAY[chunk_a, chunk_b, chunk_c]) <> 0 THEN
        RAISE EXCEPTION 'ordered maximum aggregate with exact retry prefix failed';
    END IF;
    IF NOT EXISTS (
        SELECT FROM harness._app_v2_summaries(owner_id, workspace_id, 1, NULL, NULL, summary_before, 0, '{}', true, 4) s
        JOIN harness.app_event e ON (e.session,e.sequence)=(s.session,s.latest)
        JOIN harness.app_event p ON (p.session,p.sequence)=(s.session,s.latest-1)
        WHERE s.session=sessions[1] AND s.updated_ns=harness._app_v2_nanos(e.created_at)
            AND s.latest=archive_through+2 AND s.floor=archive_through+1
            AND (p.kind,p.operation,p.chunk_sequence,p.channel)=('tool_output',first_offer.operation,2,2)
            AND (e.kind,e.operation,e.chunk_sequence,e.channel)=('tool_output',first_offer.operation,3,1)
    ) THEN RAISE EXCEPTION 'chunk suffix lost contiguous history, archive floor, or final timestamp in watch'; END IF;
    SELECT summary_revision INTO STRICT summary_before FROM harness.app_v2_session WHERE session=sessions[1];
    SELECT latest INTO latest_before FROM harness.app_session WHERE id=sessions[1];
    IF harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[1, 2, 1], ARRAY[chunk_a, chunk_b, chunk_c]) <> 1 OR
       harness._app_v2_write_chunks(first_offer.operation, 1, ARRAY[2], ARRAY[chunk_a]) <> 12 OR
       (SELECT latest FROM harness.app_session WHERE id=sessions[1]) <> latest_before OR
       (SELECT summary_revision FROM harness.app_v2_session WHERE session=sessions[1]) <> summary_before THEN
        RAISE EXCEPTION 'chunk retry did not check byte/channel equality without writing';
    END IF;

    IF pg_temp._app_v2_tool_finish(first_offer.operation, completion, NULL, NULL, NULL, NULL) <> 6 OR
       EXISTS (SELECT FROM harness.receipt WHERE operation=first_offer.operation) OR
       NOT EXISTS (SELECT FROM harness.operation WHERE id=first_offer.operation AND obligation='open') THEN
        RAISE EXCEPTION 'unsigned observation discharged the effect';
    END IF;
    chunk_digest := sha256(int4send(1) || int4send(1) || int4send(octet_length(chunk_a)) || chunk_a ||
        int4send(2) || int4send(2) || int4send(octet_length(chunk_b)) || chunk_b ||
        int4send(3) || int4send(1) || int4send(octet_length(chunk_c)) || chunk_c);
    SELECT latest INTO latest_before FROM harness.app_session WHERE id=sessions[1];
    BEGIN
        IF pg_temp._app_v2_tool_finish(first_offer.operation, completion, verified_at_native_gate,
            chunk_digest, chunk_a || chunk_c, chunk_b) <> 4 THEN RAISE EXCEPTION 'valid join refused'; END IF;
        RAISE serialization_failure;
    EXCEPTION WHEN serialization_failure THEN NULL;
    END;
    IF EXISTS (SELECT FROM harness.receipt WHERE operation=first_offer.operation) OR
       EXISTS (SELECT FROM harness.history WHERE operation=first_offer.operation AND kind='settle') OR
       NOT EXISTS (SELECT FROM harness.app_tool t WHERE t.operation=first_offer.operation AND t.completion IS NULL
            AND t.runner_report IS NOT NULL AND t.joined_evidence IS NULL) OR
       NOT EXISTS (SELECT FROM harness.app_residual WHERE operation=first_offer.operation) OR
       EXISTS (SELECT FROM harness.app_context_item WHERE execution=executions[1] AND source='tool') OR
       (SELECT latest FROM harness.app_session WHERE id=sessions[1]) <> latest_before THEN
        RAISE EXCEPTION 'settlement components survived rollback';
    END IF;
    IF pg_temp._app_v2_tool_finish(first_offer.operation, completion, verified_at_native_gate,
        chunk_digest, chunk_a || chunk_c, chunk_b) <> 4 THEN RAISE EXCEPTION 'valid join retry refused'; END IF;
    SELECT item, byte_len INTO STRICT reference_item, expanded_bytes FROM harness.app_context_item
    WHERE execution=executions[1] AND source='tool';
    SELECT harness._app_v2_tool_context(t.operation, t.call_id, t.completion) INTO STRICT rendered_text
    FROM harness.app_tool t WHERE t.operation=first_offer.operation AND t.rendered_bytes=expanded_bytes;
    IF rendered_text IS DISTINCT FROM harness._app_v2_tool_render(
        (SELECT call_id FROM harness.app_tool WHERE operation=first_offer.operation),
        completion, chunk_a || chunk_c, chunk_b)::text THEN
        RAISE EXCEPTION 'native rendered tool context disagrees with canonical SQL';
    END IF;
    expanded := rendered_text::jsonb;
    IF harness._app_v2_write_chunks(first_offer.operation, 3, ARRAY[1], ARRAY[chunk_c]) <> 1 OR
       harness._app_v2_write_chunks(first_offer.operation, 3, ARRAY[1, 1], ARRAY[chunk_c, chunk_a]) <> 12 THEN
        RAISE EXCEPTION 'settled output refused an exact retry or admitted a fresh suffix';
    END IF;
    IF reference_item IS DISTINCT FROM jsonb_build_object('type','core3_tool_output_ref',
        'operation_id',first_offer.operation,'chunk_sha256',encode(chunk_digest,'hex'),'byte_len',131072) OR
       rendered_text IS NULL OR octet_length(rendered_text) <> expanded_bytes OR
       expanded->>'type' <> 'function_call_output' OR
       NOT EXISTS (SELECT FROM harness.app_execution e WHERE e.id=executions[1] AND
           (e.item_count,e.context_bytes) = (SELECT count(*),sum(c.byte_len+2)
               FROM harness.app_context_item c WHERE c.execution=e.id)) OR
       (expanded->>'output')::jsonb->>'stdout' <> '🙂' || chr(92) || chr(34) || chr(9) || chr(13) || repeat('a', 131058) OR
       (expanded->>'output')::jsonb->>'stderr' <> chr(92) || '000' || chr(92) || '377' || repeat(chr(92), 2) || chr(34) || chr(10) || chr(1) OR
       (SELECT count(*) FROM harness.receipt WHERE operation=first_offer.operation AND NOT (body->'value' ? 'stdout')) <> 1 OR
       (SELECT count(*) FROM harness.history WHERE operation=first_offer.operation AND kind='settle'
            AND NOT (observation->'value' ? 'stdout')) <> 1 OR
       EXISTS (SELECT FROM harness.app_residual WHERE operation=first_offer.operation) THEN
        RAISE EXCEPTION 'settled rows did not preserve one raw output and its exact reference projection';
    END IF;
    IF (SELECT result FROM pg_temp._app_v2_issue_tool(sessions[2], executions[2], 1, 1,
        'write_file', 1, owner_id, workspace_id, binding_id, 1, runner_id, 1, observer_id, 1)) <> 2 THEN
        RAISE EXCEPTION 'settlement did not unblock sibling ownership';
    END IF;
END
$$;
ROLLBACK;
