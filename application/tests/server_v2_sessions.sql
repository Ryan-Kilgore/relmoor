\set ON_ERROR_STOP on
-- Run against a fresh or upgraded disposable v2 catalog, worker disabled.
-- No network/provider credentials are used. ROLLBACK keeps the fixture isolated.
BEGIN;
SELECT pg_advisory_xact_lock(4859972357858806::bigint);

DO $fixture$
DECLARE
    owner_id uuid := gen_random_uuid();
    workspace_id uuid := gen_random_uuid();
    other_workspace uuid := gen_random_uuid();
    foreign_owner uuid := gen_random_uuid();
    credential uuid := gen_random_uuid();
    open_key uuid := gen_random_uuid();
    prompt_key uuid := gen_random_uuid();
    interrupt_key uuid := gen_random_uuid();
    trace uuid := '00000000-0000-0000-0000-000000000000';
    digest bytea := sha256('fixture-semantics'::bytea);
    changed_digest bytea := sha256('changed-semantics'::bytea);
    opened harness.app_v2_session_reply;
    prompted harness.app_v2_session_reply;
    repeated harness.app_v2_session_reply;
    other_scope harness.app_v2_session_reply;
    legacy_session uuid;
    prior_run bigint;
    prior_operation bigint;
    prior_grant harness.operation%ROWTYPE;
    prior_tool harness.app_tool%ROWTYPE;
    prior_cursor bigint;
    fixture_identity jsonb := '{"owner":"legacy-fixture-owner","workspace":"legacy-fixture-workspace","capabilities":31}';
    intent record;
    watch_position bigint;
    display text := repeat(chr(1), 1047549) || '雪';
    canonical_output text;
    seq bigint;
    n integer;
BEGIN
    IF EXISTS (SELECT FROM harness.app_execution WHERE state NOT IN ('completed','failed','canceled')) THEN
        RAISE EXCEPTION 'v2 session fixture requires a disposable idle catalog';
    END IF;
    PERFORM harness.app_v2_put_credential(owner_id, credential, 0, 'oauth_codex', 'https://api.openai.com/v1', NULL, NULL, true);
    IF has_function_privilege('harness_app_worker',
        'harness._app_v2_session_command(integer,uuid,uuid,uuid,bytea,uuid,bigint,text,text,text,uuid,uuid,uuid)', 'EXECUTE') THEN
        RAISE EXCEPTION 'substrate worker acquired direct session DML authority';
    END IF;

    -- An aborted synchronous Open loses its receipt, session and watch change.
    SELECT coalesce(max(summary_revision), 0) INTO STRICT watch_position FROM harness.app_v2_session;
    BEGIN
        opened := harness._app_v2_session_command(1, owner_id, workspace_id, open_key, digest,
            NULL, 0, NULL, NULL, NULL, NULL, NULL, trace);
        IF opened.outcome IS DISTINCT FROM 0 THEN RAISE EXCEPTION 'initial Open failed'; END IF;
        RAISE SQLSTATE 'P0002';
    EXCEPTION WHEN no_data_found THEN NULL;
    END;
    IF EXISTS (SELECT FROM harness.app_v2_request WHERE request_id = open_key) OR
        (SELECT coalesce(max(summary_revision), 0) FROM harness.app_v2_session) <> watch_position THEN
        RAISE EXCEPTION 'aborted Open leaked session authority or a watch revision';
    END IF;
    PERFORM set_config('synchronous_commit','off',true);
    opened := harness._app_v2_session_command(1, owner_id, workspace_id, open_key, digest,
        NULL, 0, 'fixture-model', NULL, '{"keep":"still","filter":"old"}', NULL, NULL, trace);
    repeated := harness._app_v2_session_command(1, owner_id, workspace_id, open_key, digest,
        NULL, 0, 'fixture-model', NULL, '{"keep":"still","filter":"old"}', NULL, NULL, trace);
    IF opened.outcome IS DISTINCT FROM 0 OR repeated.replayed IS DISTINCT FROM true OR
        (repeated.session, repeated.model, repeated.latest, repeated.min_retained_sequence) IS DISTINCT FROM
        (opened.session, 'fixture-model'::text, 0::bigint, 1::bigint) OR current_setting('synchronous_commit') <> 'on' THEN
        RAISE EXCEPTION 'Open lost durable correlation or synchronous commit';
    END IF;
    repeated := harness._app_v2_session_command(1, owner_id, workspace_id, open_key, changed_digest,
        NULL, 0, 'different-model', NULL, NULL, NULL, NULL, NULL);
    IF repeated.outcome IS DISTINCT FROM 4 THEN RAISE EXCEPTION 'changed Open reused key'; END IF;
    other_scope := harness._app_v2_session_command(1, owner_id, other_workspace, open_key, digest,
        NULL, 0, NULL, NULL, NULL, NULL, NULL, NULL);
    IF other_scope.outcome IS DISTINCT FROM 0 OR other_scope.session = opened.session OR
       (harness._app_v2_session_position(owner_id, other_workspace, opened.session, 0)).outcome <> 3 OR
       (harness._app_v2_session_position(foreign_owner, workspace_id, opened.session, 0)).outcome <> 3 THEN
        RAISE EXCEPTION 'binding scope failed to separate key or session authority';
    END IF;
    repeated := harness._app_v2_session_command(1, foreign_owner, workspace_id, open_key, digest,
        NULL, 0, 'fixture-model', NULL, NULL, credential, NULL, NULL);
    IF repeated.outcome IS DISTINCT FROM 2 OR EXISTS (
        SELECT FROM harness.app_v2_request WHERE (owner, request_id) = (foreign_owner, open_key)) THEN
        RAISE EXCEPTION 'transferred an owner credential or wrote a receipt for refused admission';
    END IF;
    IF harness._app_v2_parse_labels('{"a":"x","\u0061":"y"}') IS NOT NULL OR
        harness._app_v2_parse_labels('{"a":"\u0000"}') IS NOT NULL THEN
        RAISE EXCEPTION 'accepted invalid or duplicate decoded labels';
    END IF;
    SELECT summary_revision INTO STRICT watch_position FROM harness.app_v2_session WHERE session = opened.session;
    SELECT count(*) INTO n FROM harness._app_v2_summaries(owner_id, workspace_id, 1, NULL, NULL, 0, 0, '{}', false, 1);
    IF n <> 1 OR (SELECT count(*) FROM harness._app_v2_summaries(owner_id, workspace_id, 2, NULL, NULL, 0, 0, '{}', false, 4)) <> 2 OR
        EXISTS (SELECT FROM harness._app_v2_summaries(owner_id, workspace_id, 2, NULL, NULL, 0, 0, '{}', false, 4)
            WHERE workspace = other_workspace AND session <> other_scope.session) THEN
        RAISE EXCEPTION 'scope-filtered ListSessions disagrees with durable rows';
    END IF;

    prompted := harness._app_v2_session_command(3, owner_id, workspace_id, prompt_key, digest,
        opened.session, 0, NULL, 'headless fixture', '{"filter":"updated"}', NULL, NULL, NULL);
    repeated := harness._app_v2_session_command(3, owner_id, workspace_id, prompt_key, digest,
        opened.session, 0, NULL, 'headless fixture', '{"filter":"updated"}', NULL, NULL, NULL);
    IF prompted.outcome IS DISTINCT FROM 0 OR repeated.execution IS DISTINCT FROM prompted.execution OR
        repeated.replayed IS DISTINCT FROM true OR coalesce(repeated.event_appended,false) OR NOT EXISTS (
        SELECT FROM harness.app_execution x JOIN harness.run r ON r.id=x.id JOIN harness.definition d ON d.id=r.revision
        WHERE x.id=prompted.execution AND x.v2 AND x.credential_id=credential AND x.trace_id=trace AND d.name='harness.application'
        AND EXISTS (SELECT FROM harness.edge e WHERE e.revision=r.revision AND e.kind='effect'
            AND e.spec->>'recipient'='app-external-runner' AND e.spec->'payload'->>'protocol'='harness')) THEN
        RAISE EXCEPTION 'Prompt did not produce exactly one pinned v2 admission';
    END IF;
    IF (harness._app_v2_session_command(4, owner_id, workspace_id, prompt_key, digest,
        opened.session, prompted.execution, NULL, NULL, NULL, NULL, NULL, NULL)).outcome <> 4 THEN
        RAISE EXCEPTION 'cross-command idempotency collision was not refused';
    END IF;
    IF NOT EXISTS (SELECT FROM harness._app_v2_summaries(owner_id, workspace_id, 1, NULL, NULL, watch_position, 0,
        '{"filter":"old"}', true, 4) WHERE session=opened.session AND NOT matches AND phase=1 AND latest=2
        AND labels::jsonb = '{"keep":"still","filter":"updated"}') THEN
        RAISE EXCEPTION 'watch lost label-removal snapshot or Prompt changed unspecified labels';
    END IF;
    IF harness._app_v2_ack(owner_id, workspace_id, opened.session, 2, 1) <> 1 OR
       harness._app_v2_ack(owner_id, workspace_id, opened.session, 3, 3) <> 1 THEN
        RAISE EXCEPTION 'CursorAck crossed the sent or durable bound';
    END IF;
    IF harness._app_v2_ack(owner_id, workspace_id, opened.session, 2, 2) <> 0 THEN
        RAISE EXCEPTION 'CursorAck rejected a valid advance';
    END IF;
    IF current_setting('synchronous_commit') <> 'off' THEN
        RAISE EXCEPTION 'CursorAck did not select asynchronous commit';
    END IF;
    IF harness._app_v2_ack(owner_id, workspace_id, opened.session, 1, 2) <> 0 THEN
        RAISE EXCEPTION 'CursorAck rejected an already recorded sequence';
    END IF;
    IF (SELECT acknowledged FROM harness.app_session WHERE id=opened.session) <> 2 THEN
        RAISE EXCEPTION 'CursorAck lost the stored cursor or moved it backward';
    END IF;

    SELECT * INTO STRICT intent FROM harness._app_v2_begin(NULL::bigint, NULL::integer, NULL::bigint);
    IF (intent.disposition, intent.execution, intent.epoch, intent.tools) IS DISTINCT FROM
       (3, prompted.execution, 1, '[]'::text) THEN
        RAISE EXCEPTION 'tool-free CLIENT-only session failed to start a typed epoch';
    END IF;
    canonical_output := jsonb_build_array(
        jsonb_build_object('type','message','role','assistant','content',jsonb_build_array(
            jsonb_build_object('type','output_text','text',left(display, length(display) / 2)),
            jsonb_build_object('type','output_text','text',''))),
        jsonb_build_object('type','message','role','assistant','content',jsonb_build_array(
            jsonb_build_object('type','refusal','refusal',substr(display, length(display) / 2 + 1)))))::text;
    IF octet_length(display) <> 1047552 OR octet_length(canonical_output) <= 6000000 THEN
        RAISE EXCEPTION 'invalid escaped UTF-8 ceiling fixture';
    END IF;
    IF harness._app_v2_store_final(intent.execution, 1, canonical_output, display,
           'oauth_codex', 'fixture-model', 8, 5, 3, 2, 7, true) <> 0 THEN
        RAISE EXCEPTION 'typed final failed at the escaped UTF-8 ceiling';
    END IF;
    IF current_setting('synchronous_commit') <> 'on' THEN
        RAISE EXCEPTION 'typed final did not use synchronous commit';
    END IF;
    IF harness._app_v2_store_final(intent.execution, 1, canonical_output, display,
           'oauth_codex', 'fixture-model', 8, 5, 3, 2, 7, true) <> 13 OR
        NOT EXISTS (SELECT FROM harness.app_inference i WHERE (i.execution, i.epoch)=(intent.execution, 1)
            AND i.state='succeeded' AND i.provider_kind='oauth_codex'
            AND i.output IS NULL AND i.reasoning_tokens=2 AND i.duration_ms=7) OR
        (SELECT jsonb_agg(i.item ORDER BY i.ordinal) FROM harness.app_context_item i
            WHERE (i.execution,i.epoch,i.source)=(intent.execution,1,'provider')) IS DISTINCT FROM canonical_output::jsonb OR
        EXISTS (SELECT FROM harness.app_event WHERE execution=intent.execution AND kind='assistant_message'
            AND display_text IS NOT NULL) OR
        NOT EXISTS (SELECT FROM harness._app_v2_replay(opened.session, 3, 3) e WHERE e.sequence=4 AND e.kind=2 AND e.event_text=display) OR
        NOT EXISTS (SELECT FROM harness._app_v2_replay(opened.session, 3, 3) e WHERE e.sequence=5 AND e.kind=4 AND e.cached_input_tokens=3) OR
        NOT EXISTS (SELECT FROM harness._app_v2_replay(opened.session, 3, 3) e WHERE e.sequence=6 AND e.kind=3 AND e.phase=6) THEN
        RAISE EXCEPTION 'typed final/replay lost bytes, usage, sequence, or epoch guard';
    END IF;
    BEGIN
        UPDATE harness.app_context_item SET epoch = 2
            WHERE execution = intent.execution AND source = 'provider' AND ordinal = 2;
        IF EXISTS (SELECT FROM harness._app_v2_replay(opened.session, 3, 1) WHERE event_text IS NOT NULL) THEN
            RAISE EXCEPTION 'replay accepted an incomplete provider display range';
        END IF;
        RAISE SQLSTATE 'T0001';
    EXCEPTION WHEN SQLSTATE 'T0001' THEN
        NULL; -- Roll back the deliberately broken provider reference.
    END;
    PERFORM harness._app_v2_record_archive(opened.session, 1, 2, 'fixture://verified-prefix-attestation', digest);
    IF (harness._app_v2_session_position(owner_id, workspace_id, opened.session, 1)).outcome <> 9 OR
        (harness._app_v2_session_position(owner_id, workspace_id, opened.session, 1)).min_retained_sequence <> 3 OR
        (harness._app_v2_session_position(owner_id, workspace_id, opened.session, 1)).archived IS DISTINCT FROM true OR
        (harness._app_v2_session_position(owner_id, workspace_id, opened.session, 2)).outcome <> 0 OR
        (harness._app_v2_session_command(1, owner_id, workspace_id, open_key, digest,
            NULL, 0, 'fixture-model', NULL, '{"keep":"still","filter":"old"}', NULL, NULL, trace)).session <> opened.session THEN
        RAISE EXCEPTION 'archive boundary skipped history or expired a durable Open receipt';
    END IF;
    prompted := harness._app_v2_session_command(3, owner_id, workspace_id, gen_random_uuid(), digest,
        opened.session, 0, NULL, 'oversized fixture', NULL, NULL, NULL, NULL);
    SELECT * INTO STRICT intent FROM harness._app_v2_begin(NULL::bigint, NULL::integer, NULL::bigint);
    IF intent.execution IS DISTINCT FROM prompted.execution OR
       harness._app_v2_store_final(intent.execution, 1, '[]', display || 'x', 'oauth_codex', 'fixture-model', 0, 0, 0, 0, 0, true) <> 1 THEN
        RAISE EXCEPTION 'one-byte display overflow was not rejected';
    END IF;
    IF
       EXISTS (SELECT FROM harness.app_event WHERE execution=intent.execution AND kind IN ('assistant_message','usage','tool_offered')) OR
       (SELECT state FROM harness.app_inference WHERE execution=intent.execution AND epoch=1) <> 'failed' THEN
        RAISE EXCEPTION 'one-byte display overflow committed a partial successful result';
    END IF;
    prompted := harness._app_v2_session_command(3, owner_id, workspace_id, gen_random_uuid(), digest,
        opened.session, 0, NULL, 'oversized canonical fixture', NULL, NULL, NULL, NULL);
    SELECT * INTO STRICT intent FROM harness._app_v2_begin(NULL::bigint, NULL::integer, NULL::bigint);
    IF intent.execution IS DISTINCT FROM prompted.execution OR
       harness._app_v2_store_final(intent.execution, 1, '[' || repeat(' ', 8388607) || ']', '',
           'oauth_codex', 'fixture-model', 0, 0, 0, 0, 0, true) <> 1 THEN
        RAISE EXCEPTION 'oversized canonical output was not rejected';
    END IF;
    IF
       EXISTS (SELECT FROM harness.app_inference WHERE execution=intent.execution AND state='succeeded') THEN
        RAISE EXCEPTION 'canonical output ceiling was not independent of display';
    END IF;
    prompted := harness._app_v2_session_command(3, owner_id, workspace_id, gen_random_uuid(), digest,
        opened.session, 0, NULL, 'normalization growth fixture', NULL, NULL, NULL, NULL);
    SELECT * INTO STRICT intent FROM harness._app_v2_begin(NULL::bigint, NULL::integer, NULL::bigint);
    -- Compact numeric representations expand independently during relational
    -- normalization, despite both display and raw canonical size fitting.
    canonical_output := '[' || repeat('{"type":"message","n":1e10000},', 1000) || '{"type":"message","n":1e10000}]';
    IF harness._app_v2_store_final(intent.execution, 1, canonical_output, '',
           'oauth_codex', 'fixture-model', 0, 0, 0, 0, 0, true) <> 1 THEN
        RAISE EXCEPTION 'normalized context overflow was not rejected';
    END IF;
    IF
       EXISTS (SELECT FROM harness.app_context_item WHERE execution=intent.execution AND source='provider') THEN
        RAISE EXCEPTION 'normalized context overflow wrote partial context';
    END IF;
    prompted := harness._app_v2_session_command(3, owner_id, workspace_id, gen_random_uuid(), digest,
        opened.session, 0, NULL, 'cancellation fixture', NULL, NULL, NULL, NULL);
    SELECT * INTO STRICT intent FROM harness._app_v2_begin(NULL::bigint, NULL::integer, NULL::bigint);
    SELECT latest INTO STRICT seq FROM harness.app_session WHERE id = opened.session;
    repeated := harness._app_v2_session_command(4, owner_id, workspace_id, interrupt_key, digest,
        opened.session, prompted.execution, NULL, NULL, NULL, NULL, NULL, NULL);
    IF repeated.cancel_provider IS DISTINCT FROM true OR repeated.event_appended IS DISTINCT FROM true OR
       (harness._app_v2_session_command(4, owner_id, workspace_id, interrupt_key, digest,
        opened.session, prompted.execution, NULL, NULL, NULL, NULL, NULL, NULL)).replayed IS DISTINCT FROM true OR
       harness._app_v2_fail_inference(intent.execution, 1, 'late callback') <> 13 OR
       (SELECT latest FROM harness.app_session WHERE id = opened.session) <> seq+1 THEN
        RAISE EXCEPTION 'Interrupt reran cancellation or permitted a late provider callback';
    END IF;
    -- Targeted admission must not bypass an older ready execution.
    DECLARE
        first_session harness.app_v2_session_reply;
        second_session harness.app_v2_session_reply;
        first_prompt harness.app_v2_session_reply;
        second_prompt harness.app_v2_session_reply;
    BEGIN
        first_session := harness._app_v2_session_command(1, owner_id, workspace_id, gen_random_uuid(), digest,
            NULL, 0, 'fixture-model', NULL, NULL, NULL, NULL, NULL);
        second_session := harness._app_v2_session_command(1, owner_id, workspace_id, gen_random_uuid(), digest,
            NULL, 0, 'fixture-model', NULL, NULL, NULL, NULL, NULL);
        first_prompt := harness._app_v2_session_command(3, owner_id, workspace_id, gen_random_uuid(), digest,
            first_session.session, 0, NULL, 'first', NULL, NULL, NULL, NULL);
        second_prompt := harness._app_v2_session_command(3, owner_id, workspace_id, gen_random_uuid(), digest,
            second_session.session, 0, NULL, 'second', NULL, NULL, NULL, NULL);
        IF first_prompt.execution >= second_prompt.execution OR
           (SELECT disposition FROM harness._app_v2_begin(second_prompt.execution, NULL::integer, NULL::bigint)) <> 0 OR
           EXISTS (SELECT FROM harness.app_inference WHERE execution IN (first_prompt.execution, second_prompt.execution)) THEN
            RAISE EXCEPTION 'targeted Begin bypassed older ready work';
        END IF;
        SELECT * INTO STRICT intent FROM harness._app_v2_begin(NULL::bigint, NULL::integer, NULL::bigint);
        IF intent.disposition <> 3 OR intent.execution <> first_prompt.execution THEN
            RAISE EXCEPTION 'untargeted Begin did not select oldest ready work';
        END IF;
        SELECT * INTO STRICT intent FROM harness._app_v2_begin(second_prompt.execution, NULL::integer, NULL::bigint);
        IF intent.disposition <> 3 OR intent.execution <> second_prompt.execution THEN
            RAISE EXCEPTION 'targeted Begin did not select remaining ready work';
        END IF;
        RAISE SQLSTATE 'P1234';
    EXCEPTION WHEN SQLSTATE 'P1234' THEN NULL;
    END;


    -- Create an actual historical v1 operation using the original entrypoints.
    legacy_session := (harness._app_open(fixture_identity || '{"request":"legacy-open","create":true}')->>'session')::uuid;
    fixture_identity := fixture_identity || jsonb_build_object('session',legacy_session);
    prior_run := (harness._app_session_command('prompt', fixture_identity || '{"request":"legacy-prompt","text":"legacy user"}')->>'execution')::bigint;
    PERFORM harness._app_begin();
    PERFORM harness._app_append_deltas(prior_run, 1, ARRAY['legacy prose']);
    PERFORM harness._app_provider('success', jsonb_build_object('execution',prior_run,'epoch',1,'output','[]'::jsonb,
        'calls','[{"id":"call-1","action":"read_file","args":{"path":"example","offset":0,"limit":1}}]'::jsonb,
        'usage','{"input":1,"output":1,"cached":0}'::jsonb,'text',''));
    prior_operation := (harness._app_offer(fixture_identity)->'ref'->>'operation')::bigint;
    SELECT * INTO STRICT prior_grant FROM harness.operation WHERE id=prior_operation;
    SELECT * INTO STRICT prior_tool FROM harness.app_tool WHERE operation=prior_operation;
    SELECT acknowledged INTO STRICT prior_cursor FROM harness.app_session WHERE id=legacy_session;
    IF prior_grant.recipient <> 'app-external-runner' OR prior_grant.obligation <> 'open' OR
        harness._app_v2_map_legacy_scope('legacy-fixture-owner','legacy-fixture-workspace',owner_id,workspace_id) <> 1 OR
        harness._app_v2_map_legacy_scope('legacy-fixture-owner','legacy-fixture-workspace',owner_id,workspace_id) <> 0 THEN
        RAISE EXCEPTION 'legacy setup or mapping did not preserve original authority';
    END IF;
    BEGIN
        PERFORM harness._app_v2_map_legacy_scope('legacy-fixture-owner','legacy-fixture-workspace',foreign_owner,workspace_id);
        RAISE EXCEPTION 'remapped an existing legacy identity';
    EXCEPTION WHEN object_not_in_prerequisite_state THEN NULL;
    END;
    IF (harness._app_v2_session_position(owner_id,workspace_id,legacy_session,0)).outcome <> 0 OR
       (harness._app_v2_session_position(foreign_owner,workspace_id,legacy_session,0)).outcome <> 3 OR
       (harness._app_v2_session_command(4, owner_id, workspace_id, gen_random_uuid(), digest,
        legacy_session, prior_run, NULL, NULL, NULL, NULL, NULL, NULL)).outcome <> 3 OR
       (SELECT disposition FROM harness._app_v2_begin(NULL::bigint, NULL::integer, NULL::bigint)) <> 0 OR
       NOT EXISTS (SELECT FROM harness._app_v2_replay(legacy_session, 0, 4) e WHERE e.kind=8 AND e.event_text='legacy prose') OR
       NOT EXISTS (SELECT FROM harness._app_v2_replay(legacy_session, 5, 4) e WHERE e.kind=9 AND e.event_text='example'
          AND e.operation=prior_operation AND e.attempt=prior_tool.attempt AND e.generation=prior_tool.generation) OR
       harness._app_v2_ack(owner_id,workspace_id,legacy_session,2,2) <> 0 OR
       (SELECT acknowledged FROM harness.app_session WHERE id=legacy_session) IS DISTINCT FROM prior_cursor OR
       (SELECT o FROM harness.operation o WHERE id=prior_operation) IS DISTINCT FROM prior_grant OR
       (SELECT t FROM harness.app_tool t WHERE operation=prior_operation) IS DISTINCT FROM prior_tool THEN
        RAISE EXCEPTION 'legacy observation changed a cursor, grant, settlement, or v1 replay coordinate';
    END IF;
END
$fixture$;

ROLLBACK;
\echo PASS: v2 scoped session receipts, typed replay, archive floor, and immutable legacy authority
