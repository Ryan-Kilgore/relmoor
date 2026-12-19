CREATE FUNCTION harness._app_v2_valid_labels(p_labels jsonb) RETURNS boolean
LANGUAGE sql IMMUTABLE STRICT SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT CASE WHEN jsonb_typeof(p_labels) = 'object' AND octet_length(p_labels::text) <= 32768 THEN
        (SELECT count(*) <= 16 AND coalesce(bool_and(octet_length(key) BETWEEN 1 AND 64 AND
            jsonb_typeof(value) = 'string' AND octet_length(value #>> '{}') <= 256), true)
         FROM jsonb_each(p_labels)) ELSE false END
$$;

CREATE FUNCTION harness._app_v2_parse_labels(p_json text) RETURNS jsonb
LANGUAGE plpgsql IMMUTABLE SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE parsed jsonb;
BEGIN
    IF p_json IS NULL THEN RETURN '{}'::jsonb; END IF;
    IF octet_length(p_json) > 32768 OR p_json IS NOT JSON OBJECT WITH UNIQUE KEYS THEN RETURN NULL; END IF;
    BEGIN
        parsed := p_json::jsonb;
    EXCEPTION WHEN data_exception THEN
        RETURN NULL;
    END;
    RETURN CASE WHEN harness._app_v2_valid_labels(parsed) THEN parsed END;
END
$$;

CREATE OR REPLACE FUNCTION harness._app_v2_bump_summary() RETURNS bigint
LANGUAGE sql VOLATILE SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT nextval('harness.app_v2_summary_revision_seq')
$$;

CREATE FUNCTION harness._app_v2_queue_summary(uuid) RETURNS bigint
AS 'MODULE_PATHNAME', 'harness_app_v2_queue_summary' LANGUAGE C VOLATILE STRICT;

CREATE FUNCTION harness._app_v2_summary_published() RETURNS void
AS 'MODULE_PATHNAME', 'harness_app_v2_summary_published' LANGUAGE C VOLATILE;

CREATE FUNCTION harness._app_v2_publish_summaries(p_writer xid8 DEFAULT NULL) RETURNS integer
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE consumed integer;
BEGIN
    -- Coordinate a last in-flight batch with a catalog upgrade after lease release.
    PERFORM pg_advisory_xact_lock_shared(4859972357858807::bigint);
    -- This lock orders publishers only. An open transaction in any other
    -- backend can neither hide a committed outbox row nor lock its source.
    IF NOT pg_try_advisory_xact_lock(4859972357858808::bigint) THEN RETURN -1; END IF;
    -- Separate indexable paths: a worker takes the oldest visible rows,
    -- while an inline watch publishes only its own writer's rows. The
    -- publisher lock excludes concurrent deletes; writers only append.
    WITH candidates AS (
        (SELECT ctid FROM harness.app_v2_summary_outbox
         WHERE p_writer IS NULL ORDER BY writer, session LIMIT 128)
        UNION ALL
        (SELECT ctid FROM harness.app_v2_summary_outbox
         WHERE p_writer IS NOT NULL AND writer = p_writer ORDER BY session LIMIT 128)
    ), taken AS (
        DELETE FROM harness.app_v2_summary_outbox o
        WHERE o.ctid = ANY (ARRAY(SELECT ctid FROM candidates)) RETURNING o.session
    ), saved AS (
        INSERT INTO harness.app_v2_summary_publication(session,owner,workspace,revision)
        SELECT v.session,v.owner,v.workspace,nextval('harness.app_v2_summary_revision_seq')
        FROM (SELECT DISTINCT session FROM taken) t JOIN harness.app_v2_session v USING (session)
        ON CONFLICT (session) DO UPDATE SET revision=excluded.revision
    )
    SELECT count(*)::integer INTO consumed FROM taken;
    IF consumed > 0 THEN
        IF p_writer IS NOT NULL THEN
            PERFORM set_config('synchronous_commit', 'on', true);
        END IF;
        PERFORM pg_notify('harness_app_v2_sessions', '');
        PERFORM harness._app_v2_summary_published();
    END IF;
    RETURN consumed;
END
$$;
REVOKE ALL ON FUNCTION harness._app_v2_queue_summary(uuid), harness._app_v2_summary_published(),
    harness._app_v2_publish_summaries(xid8) FROM PUBLIC;

CREATE FUNCTION harness._app_v2_phase(p_phase text) RETURNS integer
LANGUAGE sql IMMUTABLE STRICT SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT CASE p_phase WHEN 'accepted' THEN 1 WHEN 'inferencing' THEN 2 WHEN 'awaiting' THEN 3
        WHEN 'dispatched' THEN 4 WHEN 'reconciling' THEN 5 WHEN 'completed' THEN 6 WHEN 'failed' THEN 7
        WHEN 'canceled' THEN 8 END
$$;

CREATE FUNCTION harness._app_v2_nanos(p_time timestamptz) RETURNS bigint
LANGUAGE sql IMMUTABLE STRICT SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT (extract(epoch FROM p_time) * 1000000000)::bigint
$$;

-- Keep the first UTF-8 prefix, not a partial byte sequence. The input to left
-- starts within a factor of four of the limit, including escaped control text.
CREATE FUNCTION harness._app_v2_prompt_summary(p_prompt text) RETURNS text
LANGUAGE plpgsql IMMUTABLE STRICT SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE prefix text := left(p_prompt, 256);
        lo integer := 0;
        hi integer;
        pivot integer;
BEGIN
    IF octet_length(prefix) <= 256 THEN RETURN prefix; END IF;
    hi := length(prefix);
    WHILE hi - lo > 1 LOOP
        pivot := (lo + hi) / 2;
        IF octet_length(left(prefix, pivot)) <= 256 THEN lo := pivot;
        ELSE hi := pivot; END IF;
    END LOOP;
    RETURN left(prefix, lo);
END
$$;

CREATE FUNCTION harness._app_v2_map_legacy_scope(p_old_owner text, p_old_workspace text, p_owner uuid, p_workspace uuid) RETURNS bigint
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE s record;
        mapped_owner uuid;
        mapped_workspace uuid;
        n bigint := 0;
BEGIN
    PERFORM pg_advisory_xact_lock_shared(4859972357858807::bigint);
    PERFORM set_config('synchronous_commit', 'on', true);
    -- Under v2 the old ledger is immutable. Mapping cannot retarget old UUIDs
    -- after an observer has used them, and an exact admin retry is harmless.
    INSERT INTO harness.app_v2_legacy_scope VALUES (p_old_owner, p_old_workspace, p_owner, p_workspace)
        ON CONFLICT (legacy_owner, legacy_workspace) DO SELECT
        RETURNING owner, workspace INTO STRICT mapped_owner, mapped_workspace;
    IF (mapped_owner, mapped_workspace) IS DISTINCT FROM (p_owner, p_workspace) THEN
        RAISE EXCEPTION 'legacy scope already mapped to a different v2 UUID scope' USING ERRCODE = '55000';
    END IF;
    FOR s IN SELECT a.id, a.acknowledged FROM harness.app_session AS a
        WHERE (a.owner, a.workspace) = (p_old_owner, p_old_workspace)
            AND NOT EXISTS (SELECT FROM harness.app_v2_session AS v WHERE v.session = a.id)
        ORDER BY a.id
    LOOP
        INSERT INTO harness.app_v2_session(session, owner, workspace, legacy, legacy_ack, summary_revision,
            phase, first_prompt_summary, total_input_tokens, total_output_tokens, total_tool_calls)
        SELECT s.id, p_owner, p_workspace, true, s.acknowledged, harness._app_v2_queue_summary(s.id),
            coalesce((SELECT CASE WHEN x.state IN ('doing', 'canceling') AND EXISTS (
                    SELECT FROM harness.operation o WHERE o.run = x.id AND o.obligation = 'open') THEN 5
                    ELSE coalesce((SELECT harness._app_v2_phase(e.body->>'phase') FROM harness.app_event e
                        WHERE e.session = s.id AND e.kind = 'status' ORDER BY e.sequence DESC LIMIT 1), 0) END
                FROM harness.app_execution x WHERE x.session = s.id ORDER BY x.id DESC LIMIT 1), 0),
            coalesce((SELECT harness._app_v2_prompt_summary(x.prompt) FROM harness.app_execution x
                WHERE x.session = s.id ORDER BY x.id LIMIT 1), ''),
            coalesce(sum((e.body->>'input')::bigint) FILTER (WHERE e.kind = 'usage'), 0),
            coalesce(sum((e.body->>'output')::bigint) FILTER (WHERE e.kind = 'usage'), 0),
            count(*) FILTER (WHERE e.kind = 'tool')
        FROM harness.app_event e WHERE e.session = s.id;
        PERFORM harness._app_v2_invalidate_frontier(s.id);
        n := n + 1;
    END LOOP;
    RETURN n;
END
$$;

-- C invalidates the split replay frontier before the first durable write.
-- The implementation is shared by SQL publishers, including admin callers.
CREATE FUNCTION harness._app_v2_invalidate_frontier(uuid) RETURNS void
AS 'MODULE_PATHNAME', 'harness_app_v2_invalidate_frontier' LANGUAGE C STRICT;

-- Reserve exactly the durable event interval written by this transaction.
-- The UPDATE leaves the retained floor and consumer bookmark untouched.
CREATE FUNCTION harness._app_v2_reserve_sequences(p_session uuid, p_count integer) RETURNS bigint
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE seq bigint;
BEGIN
    PERFORM set_config('synchronous_commit', 'on', true);
    PERFORM harness._app_v2_invalidate_frontier(p_session);
    UPDATE harness.app_session AS s SET latest = latest + p_count WHERE id = p_session AND EXISTS (
        SELECT FROM harness.app_v2_session v WHERE v.session = s.id AND NOT v.legacy)
        RETURNING latest INTO STRICT seq;
    RETURN seq;
END
$$;
REVOKE ALL ON FUNCTION harness._app_v2_reserve_sequences(uuid, integer) FROM PUBLIC;

CREATE OR REPLACE FUNCTION harness._app_v2_next_sequence(p_session uuid) RETURNS bigint
LANGUAGE sql AS $$
    SELECT harness._app_v2_reserve_sequences(p_session, 1)
$$;

CREATE OR REPLACE FUNCTION harness._app_v2_summary_event() RETURNS trigger
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE r record;
        has_usage boolean;
BEGIN
    SELECT bool_or(kind = 'usage') INTO has_usage FROM new_rows WHERE created_at IS NOT NULL AND kind <> 'tool_output';
    IF has_usage IS NULL THEN
        RETURN NULL;
    END IF;
    IF NOT has_usage THEN
        FOR r IN
            SELECT n.session,
                max(n.created_at) AS latest_at,
                (array_agg(n.phase ORDER BY n.sequence DESC) FILTER (WHERE n.phase IS NOT NULL))[1] AS latest_phase,
                (array_agg(n.event_text ORDER BY n.sequence ASC) FILTER (WHERE n.kind = 'user'))[1] AS first_user_text,
                count(*) FILTER (WHERE n.kind = 'tool_offered') AS added_tools
            FROM new_rows n
            WHERE n.created_at IS NOT NULL AND n.kind <> 'tool_output'
            GROUP BY n.session
        LOOP
            UPDATE harness.app_v2_session AS v SET
                updated_at = r.latest_at,
                summary_revision = harness._app_v2_queue_summary(r.session),
                phase = coalesce(r.latest_phase, phase),
                first_prompt_summary = CASE WHEN r.first_user_text IS NOT NULL AND first_prompt_summary = ''
                    THEN harness._app_v2_prompt_summary(r.first_user_text) ELSE first_prompt_summary END,
                total_tool_calls = total_tool_calls + r.added_tools
                WHERE v.session = r.session AND NOT v.legacy;
            IF NOT FOUND THEN RAISE EXCEPTION 'typed event requires a v2 session' USING ERRCODE = 'XX001'; END IF;
        END LOOP;
        RETURN NULL;
    END IF;
    FOR r IN
        WITH typed AS (
            SELECT n.session, n.sequence, n.execution, n.kind, n.created_at, n.phase, n.epoch, n.event_text
            FROM new_rows n
            WHERE n.created_at IS NOT NULL AND n.kind <> 'tool_output'
        ), usage_totals AS (
            SELECT t.session, sum(i.input_tokens) AS added_input, sum(i.output_tokens) AS added_output,
                   count(i.execution) AS found
            FROM typed t
            LEFT JOIN harness.app_inference i ON (i.execution, i.epoch) = (t.execution, t.epoch) AND i.provider_kind IS NOT NULL
            WHERE t.kind = 'usage'
            GROUP BY t.session
        ), agg AS (
            SELECT t.session,
                max(t.created_at) AS latest_at,
                (array_agg(t.phase ORDER BY t.sequence DESC) FILTER (WHERE t.phase IS NOT NULL))[1] AS latest_phase,
                (array_agg(t.event_text ORDER BY t.sequence ASC) FILTER (WHERE t.kind = 'user'))[1] AS first_user_text,
                count(*) FILTER (WHERE t.kind = 'tool_offered') AS added_tools,
                count(*) FILTER (WHERE t.kind = 'usage') AS expected_usage
            FROM typed t
            GROUP BY t.session
        )
        SELECT a.session, a.latest_at, a.latest_phase, a.first_user_text, a.added_tools,
            coalesce(u.added_input, 0) AS added_input, coalesce(u.added_output, 0) AS added_output,
            a.expected_usage <> coalesce(u.found, 0) AS missing_usage
        FROM agg a
        LEFT JOIN usage_totals u ON u.session = a.session
    LOOP
        IF r.missing_usage THEN
            RAISE EXCEPTION 'usage event missing succeeded inference' USING ERRCODE = 'P0002';
        END IF;
        UPDATE harness.app_v2_session AS v SET
            updated_at = r.latest_at,
            summary_revision = harness._app_v2_queue_summary(r.session),
            phase = coalesce(r.latest_phase, phase),
            first_prompt_summary = CASE WHEN r.first_user_text IS NOT NULL AND first_prompt_summary = ''
                THEN harness._app_v2_prompt_summary(r.first_user_text) ELSE first_prompt_summary END,
            total_input_tokens = total_input_tokens + r.added_input,
            total_output_tokens = total_output_tokens + r.added_output,
            total_tool_calls = total_tool_calls + r.added_tools
            WHERE v.session = r.session AND NOT v.legacy;
        IF NOT FOUND THEN RAISE EXCEPTION 'typed event requires a v2 session' USING ERRCODE = 'XX001'; END IF;
    END LOOP;
    RETURN NULL;
END
$$;

CREATE FUNCTION harness._app_v2_append_status(p_session uuid, p_execution bigint, p_phase integer, p_detail text DEFAULT '') RETURNS void
LANGUAGE sql SET search_path = pg_catalog, harness, pg_temp AS $$
    INSERT INTO harness.app_event(session, sequence, execution, kind, created_at, event_text, phase)
    VALUES (p_session, harness._app_v2_next_sequence(p_session), p_execution, 'status', clock_timestamp(), p_detail, p_phase)
$$;

-- Registration seam only: M3 does not export, detach or delete history.
-- An operator calls this only after independently verifying the archive.
CREATE FUNCTION harness._app_v2_record_archive(p_session uuid, p_first bigint, p_last bigint, p_uri text, p_sha bytea) RETURNS void
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE floor bigint;
        hi bigint;
BEGIN
    PERFORM pg_advisory_xact_lock_shared(4859972357858807::bigint);
    PERFORM set_config('synchronous_commit', 'on', true);
    SELECT s.min_retained_sequence, s.latest INTO STRICT floor, hi FROM harness.app_session s
        JOIN harness.app_v2_session v ON v.session = s.id AND NOT v.legacy
        WHERE s.id = p_session FOR NO KEY UPDATE OF s;
    IF EXISTS (SELECT FROM harness.app_v2_archive_manifest WHERE
        (session, first_sequence, last_sequence, archive_uri, sha256) = (p_session, p_first, p_last, p_uri, p_sha)) THEN
        RETURN;
    END IF;
    IF (p_first = floor AND p_last BETWEEN p_first AND least(hi, 9223372036854775806)) IS NOT TRUE THEN
        RAISE EXCEPTION 'archive must be a contiguous durable prefix' USING ERRCODE = '22023';
    END IF;
    PERFORM harness._app_v2_invalidate_frontier(p_session);
    INSERT INTO harness.app_v2_archive_manifest(session, first_sequence, last_sequence, archive_uri, sha256)
    VALUES (p_session, p_first, p_last, p_uri, p_sha);
    UPDATE harness.app_session SET min_retained_sequence = p_last + 1 WHERE id = p_session;
    UPDATE harness.app_v2_session SET summary_revision = harness._app_v2_queue_summary(p_session), updated_at = clock_timestamp()
        WHERE session = p_session;
END
$$;

-- Operator retention seam, not an archival job. Publish a verified archive
-- first; call this in bounded batches after the two-week hot TTL. The move
-- commits atomically, and never takes request-key locks in reverse order.
CREATE FUNCTION harness._app_v2_prune_requests(p_session uuid, p_limit integer) RETURNS integer
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE floor bigint;
        hi bigint;
        moved integer;
BEGIN
    IF (p_limit BETWEEN 1 AND 1024) IS NOT TRUE THEN
        RAISE EXCEPTION 'invalid request retention batch size' USING ERRCODE = '22023';
    END IF;
    PERFORM pg_advisory_xact_lock_shared(4859972357858807::bigint);
    PERFORM set_config('synchronous_commit', 'on', true);
    SELECT s.min_retained_sequence, s.latest INTO floor, hi FROM harness.app_session s
    WHERE s.id = p_session FOR NO KEY UPDATE;
    IF NOT FOUND OR floor <= 1 OR floor - 1 <> hi OR NOT EXISTS (
        SELECT FROM harness.app_v2_archive_manifest WHERE session = p_session AND last_sequence = hi
    ) OR EXISTS (
        SELECT FROM harness.app_execution WHERE session = p_session AND state NOT IN ('completed','failed','canceled')
    ) THEN RETURN 0; END IF;

    WITH expired AS MATERIALIZED (
        SELECT r.owner, r.workspace, r.request_id FROM harness.app_v2_request r
        WHERE r.session = p_session AND r.created_at <= statement_timestamp() - INTERVAL '14 days'
        ORDER BY r.created_at, r.owner, r.workspace, r.request_id LIMIT p_limit
    ), retired AS (
        DELETE FROM harness.app_v2_request r USING expired e
        WHERE (r.owner, r.workspace, r.request_id) = (e.owner, e.workspace, e.request_id)
        RETURNING r.*
    )
    INSERT INTO harness.app_v2_archived_request SELECT * FROM retired;
    GET DIAGNOSTICS moved = ROW_COUNT;
    RETURN moved;
END
$$;

CREATE TYPE harness.app_v2_session_reply AS (
    outcome integer, session uuid, execution bigint, latest bigint, min_retained_sequence bigint,
    archived boolean, replayed boolean, event_appended boolean, cancel_provider boolean, cancel_runner boolean, model text,
    epoch integer, parent_session_id uuid
);

CREATE FUNCTION harness._app_v2_session_position(p_owner uuid, p_workspace uuid, p_session uuid, p_after bigint)
RETURNS harness.app_v2_session_reply
LANGUAGE plpgsql STABLE SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE r harness.app_v2_session_reply;
BEGIN
    SELECT s.id, s.latest, s.min_retained_sequence, s.model, s.min_retained_sequence > 1, x.id, x.epoch, v.parent_session_id
        INTO r.session, r.latest, r.min_retained_sequence, r.model, r.archived, r.execution, r.epoch, r.parent_session_id
        FROM harness.app_v2_session v JOIN harness.app_session s ON s.id = v.session
        LEFT JOIN LATERAL (
            SELECT e.id, e.epoch FROM harness.app_execution e
            WHERE e.session = v.session AND e.v2 AND e.state = 'inferring' LIMIT 1
        ) x ON NOT v.legacy
        WHERE (v.session, v.owner, v.workspace) = (p_session, p_owner, p_workspace);
    r.outcome := CASE WHEN NOT FOUND THEN 3 WHEN p_after IS NULL OR p_after < 0 OR p_after > r.latest THEN 1
        WHEN p_after < r.min_retained_sequence - 1 THEN 9 ELSE 0 END;
    RETURN r;
END
$$;

-- Trusted SQL call sites (including fixtures) and the DB worker share native
-- Prompt admission. Only the worker can supply an authenticated live binding.
CREATE FUNCTION harness._app_v2_prompt(uuid, uuid, uuid, bytea, uuid, text, text, uuid, uuid, uuid)
RETURNS harness.app_v2_session_reply
AS 'MODULE_PATHNAME', 'harness_app_v2_prompt' LANGUAGE C SET search_path = pg_catalog, harness, pg_temp;
REVOKE ALL ON FUNCTION harness._app_v2_prompt(uuid, uuid, uuid, bytea, uuid, text, text, uuid, uuid, uuid) FROM PUBLIC;

-- Trusted native caller has already taken the identity lock. Scope coords in
-- this routine are always the binding's durable owner/workspace, not peer input.
CREATE FUNCTION harness._app_v2_session_command(p_kind integer, p_owner uuid, p_workspace uuid,
    p_request uuid, p_digest bytea, p_session uuid, p_execution bigint, p_model text, p_prompt text,
    p_labels_json text, p_credential uuid, p_binding_credential uuid, p_trace uuid)
RETURNS harness.app_v2_session_reply
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE r harness.app_v2_session_reply;
        prior harness.app_v2_request%ROWTYPE;
        v harness.app_v2_session%ROWTYPE;
        e harness.app_execution%ROWTYPE;
        labels_in jsonb := '{}';
        pin uuid;
        opened_at timestamptz;
BEGIN
    IF p_kind = 3 THEN
        RETURN harness._app_v2_prompt(p_owner, p_workspace, p_request, p_digest, p_session, p_prompt,
            p_labels_json, p_credential, p_binding_credential, p_trace);
    END IF;
    r.outcome := 1;
    IF p_kind NOT IN (1, 4) OR p_kind IS NULL OR p_request IS NULL OR
        p_request = '00000000-0000-0000-0000-000000000000' OR octet_length(p_digest) IS DISTINCT FROM 32 THEN
        RETURN r;
    END IF;
    PERFORM set_config('synchronous_commit', 'on', true);
    -- Two-int keyspace is separate from registry/lease locks. Hash collisions
    -- can only serialize two distinct keys; equality is checked by the PK.
    PERFORM pg_advisory_xact_lock(hashtext(p_owner::text || p_workspace::text), hashtext(p_request::text));
    SELECT * INTO prior FROM harness.app_v2_request WHERE (owner, workspace, request_id) = (p_owner, p_workspace, p_request);
    IF NOT FOUND THEN
        SELECT * INTO prior FROM harness.app_v2_archived_request
        WHERE (owner, workspace, request_id) = (p_owner, p_workspace, p_request);
    END IF;
    IF FOUND THEN
        IF (prior.kind, prior.semantic_sha256) IS DISTINCT FROM (p_kind, p_digest) THEN r.outcome := 4;
        ELSE
            r.outcome := 0; r.replayed := true; r.session := prior.session; r.execution := prior.execution;
            IF p_kind = 1 THEN r.model := prior.open_model; r.latest := 0; r.min_retained_sequence := 1; END IF;
        END IF;
        RETURN r;
    END IF;
    IF p_kind = 1 THEN
        labels_in := harness._app_v2_parse_labels(p_labels_json);
        IF labels_in IS NULL THEN RETURN r; END IF;
        r.model := coalesce(nullif(p_model, ''), (SELECT default_model FROM harness.app_config WHERE singleton));
        IF (r.model COLLATE "C" ~ '^[A-Za-z0-9_.:/-]{1,128}$') IS NOT TRUE THEN RETURN r; END IF;
        IF coalesce(p_credential, p_binding_credential) IS NOT NULL THEN
            pin := harness._app_v2_credential_resolve(p_owner, coalesce(p_credential, p_binding_credential));
            IF pin IS NULL THEN r.outcome := 2; RETURN r; END IF;
        END IF;
        opened_at := clock_timestamp();
        INSERT INTO harness.app_session(owner, workspace, open_request, model, capabilities)
        VALUES (p_owner::text, p_workspace::text, p_request::text, r.model, 31) RETURNING id INTO r.session;
        INSERT INTO harness.app_v2_session(session, owner, workspace, credential_id, trace_id, labels,
            created_at, updated_at, summary_revision)
        VALUES (r.session, p_owner, p_workspace, pin, p_trace, labels_in, opened_at, opened_at, harness._app_v2_queue_summary(r.session));
        PERFORM harness._app_v2_invalidate_frontier(r.session);
        r.latest := 0; r.min_retained_sequence := 1;
    ELSE
        SELECT * INTO v FROM harness.app_v2_session
        WHERE (session, owner, workspace) = (p_session, p_owner, p_workspace) AND NOT legacy;
        IF NOT FOUND THEN r.outcome := 3; RETURN r; END IF;
        r.session := v.session;
        SELECT * INTO e FROM harness.app_execution
            WHERE (id, session) = (p_execution, p_session) AND v2 FOR NO KEY UPDATE;
        IF NOT FOUND THEN r.outcome := 3; RETURN r; END IF;
        r.execution := e.id;
        IF e.state = 'doing' THEN
            PERFORM harness._app_v2_invalidate_frontier(p_session);
            PERFORM harness._app_v2_step(e.id, 'cancel_tool');
            PERFORM harness._app_v2_append_status(p_session, e.id, 9,
                'Cancellation requested; waiting for the addressed runner to fence and drain.');
            r.cancel_runner := true; r.event_appended := true;
        ELSIF e.state IN ('ready', 'inferring', 'waiting') THEN
            PERFORM harness._app_v2_invalidate_frontier(p_session);
            PERFORM harness._app_v2_step(e.id, 'cancel');
            UPDATE harness.app_inference SET state = 'canceled' WHERE execution = e.id AND epoch = e.epoch AND state = 'started';
            PERFORM harness._app_v2_append_status(p_session, e.id, 8);
            r.cancel_provider := e.state = 'inferring'; r.event_appended := true;
        END IF;
    END IF;
    INSERT INTO harness.app_v2_request(owner, workspace, request_id, kind, semantic_sha256, session, execution, open_model)
    VALUES (p_owner, p_workspace, p_request, p_kind, p_digest, r.session, r.execution, CASE WHEN p_kind = 1 THEN r.model END);
    r.outcome := 0;
    RETURN r;
END
$$;

CREATE FUNCTION harness._app_v2_ack(p_owner uuid, p_workspace uuid, p_session uuid, p_sequence bigint, p_sent bigint)
RETURNS integer LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE old_cursor bigint;
        hi bigint;
        legacy_mode boolean;
BEGIN
    IF (p_sequence BETWEEN 0 AND p_sent) IS NOT TRUE THEN RETURN 1; END IF;
    SELECT v.legacy, coalesce(v.legacy_ack, s.acknowledged), s.latest INTO legacy_mode, old_cursor, hi
        FROM harness.app_v2_session v JOIN harness.app_session s ON s.id = v.session
        WHERE (v.session, v.owner, v.workspace) = (p_session, p_owner, p_workspace);
    IF NOT FOUND THEN RETURN 3; END IF;
    IF p_sequence > hi THEN RETURN 1; END IF;
    IF p_sequence <= old_cursor THEN RETURN 0; END IF;
    PERFORM set_config('synchronous_commit', 'off', true);
    IF legacy_mode THEN
        UPDATE harness.app_v2_session SET legacy_ack = p_sequence WHERE session = p_session AND legacy_ack < p_sequence;
    ELSE
        UPDATE harness.app_session SET acknowledged = p_sequence WHERE id = p_session AND acknowledged < p_sequence;
    END IF;
    RETURN 0;
END
$$;

-- Only the binding's explicitly selected visibility is applied here. Hub
-- credentials may inspect summaries; no command, Attach, replay or ACK.
CREATE FUNCTION harness._app_v2_summaries(p_owner uuid, p_workspace uuid, p_scope integer,
    p_filter_workspace uuid, p_after_session uuid, p_after_revision bigint, p_phases integer,
    p_labels jsonb, p_watch boolean, p_limit integer)
RETURNS TABLE (session uuid, workspace uuid, revision bigint, latest bigint, floor bigint,
    created_ns bigint, updated_ns bigint, input_tokens bigint, output_tokens bigint, tool_calls bigint,
    phase integer, needs_input boolean, matches boolean, model text, labels text, first_prompt_summary text,
    parent_session_id uuid)
LANGUAGE plpgsql VOLATILE SET search_path = pg_catalog, harness, pg_temp AS $$
#variable_conflict use_column
DECLARE own_writer xid8 := pg_current_xact_id_if_assigned();
BEGIN
    -- SQL callers may read their own writes. Serialize publication only when
    -- a writer explicitly requests its watch cursor inside that transaction.
    IF p_watch AND own_writer IS NOT NULL AND EXISTS (
        SELECT FROM harness.app_v2_summary_outbox o WHERE o.writer=own_writer) THEN
        PERFORM pg_advisory_xact_lock(4859972357858808::bigint);
        WHILE harness._app_v2_publish_summaries(own_writer) = 128 LOOP END LOOP;
    END IF;
    RETURN QUERY WITH scoped AS NOT MATERIALIZED (
        SELECT v.*, CASE WHEN p_watch THEN pos.revision ELSE v.summary_revision END AS cursor_revision, v.labels @> p_labels AND (p_phases = 0 OR (p_phases & (1 << v.phase)) <> 0) AS matches
        FROM harness.app_v2_session v LEFT JOIN harness.app_v2_summary_publication pos ON p_watch AND pos.session=v.session
        WHERE CASE p_scope WHEN 1 THEN (v.owner, v.workspace) = (p_owner, p_workspace)
            WHEN 2 THEN v.owner = p_owner WHEN 3 THEN true ELSE false END
            AND (p_filter_workspace IS NULL OR v.workspace = p_filter_workspace)
    ), page AS MATERIALIZED (
        (SELECT * FROM scoped v WHERE p_watch AND v.cursor_revision > p_after_revision
         ORDER BY v.cursor_revision LIMIT least(greatest(p_limit, 1), 33))
        UNION ALL
        (SELECT * FROM scoped v WHERE NOT p_watch AND (p_after_session IS NULL OR v.session > p_after_session)
         AND v.matches ORDER BY v.session LIMIT least(greatest(p_limit, 1), 33))
    )
    SELECT v.session, v.workspace, v.cursor_revision, s.latest, s.min_retained_sequence,
        harness._app_v2_nanos(v.created_at), harness._app_v2_nanos(v.updated_at),
        v.total_input_tokens, v.total_output_tokens, v.total_tool_calls, v.phase,
        v.phase IN (0, 6, 7, 8), v.matches, s.model, v.labels::text, v.first_prompt_summary, v.parent_session_id
    FROM page v JOIN harness.app_session s ON s.id = v.session
    ORDER BY CASE WHEN p_watch THEN v.cursor_revision END, v.session;
END
$$;

-- Limit the index range before touching detail. Legacy tool rows are
-- projected field by field, including direct typed/inline chunks; no v1
-- body, nonce, receipt or evidence is part of this record contract.
CREATE FUNCTION harness._app_v2_fail_inference(p_execution bigint, p_epoch integer, p_detail text)
RETURNS integer LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE e harness.app_execution%ROWTYPE;
BEGIN
    PERFORM pg_advisory_xact_lock_shared(4859972357858807::bigint);
    SELECT * INTO e FROM harness.app_execution WHERE id = p_execution AND v2 FOR NO KEY UPDATE;
    IF NOT FOUND OR e.epoch IS DISTINCT FROM p_epoch OR e.state <> 'inferring' THEN RETURN 13; END IF;
    IF (octet_length(p_detail) BETWEEN 1 AND 4096) IS NOT TRUE THEN RETURN 1; END IF;
    PERFORM set_config('synchronous_commit', 'on', true);
    PERFORM harness._app_v2_invalidate_frontier(e.session);
    UPDATE harness.app_inference SET state = 'failed', detail = p_detail
        WHERE (execution, epoch) = (e.id, e.epoch) AND state = 'started';
    IF NOT FOUND THEN RETURN 13; END IF;
    PERFORM harness._app_v2_step(e.id, 'fail');
    PERFORM harness._app_v2_append_status(e.session, e.id, 7, p_detail);
    RETURN 0;
END
$$;

CREATE FUNCTION harness._app_v2_recover_inference(p_worker integer, p_workers integer) RETURNS void
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE e harness.app_execution%ROWTYPE;
BEGIN
    PERFORM pg_advisory_xact_lock_shared(4859972357858807::bigint);
    PERFORM set_config('synchronous_commit', 'on', true);
    FOR e IN SELECT x.* FROM harness.app_execution x
        JOIN harness.app_inference i ON (i.execution,i.epoch)=(x.id,x.epoch)
        WHERE x.v2 AND x.state = 'inferring' AND i.state = 'started'
          AND (i.worker_index = p_worker OR (p_worker = 0 AND i.worker_index >= p_workers))
        ORDER BY x.id FOR NO KEY UPDATE OF x
    LOOP
        PERFORM harness._app_v2_invalidate_frontier(e.session);
        UPDATE harness.app_inference SET state = 'abandoned', detail = 'Worker restarted before a durable provider result.'
            WHERE (execution, epoch) = (e.id, e.epoch) AND state = 'started';
        IF e.interruptions >= 2 OR e.epoch = 24 THEN
            PERFORM harness._app_v2_step(e.id, 'fail');
            PERFORM harness._app_v2_append_status(e.session, e.id, 7, 'Inference restart limit reached.');
        ELSE
            PERFORM harness._app_v2_step(e.id, 'recover');
            UPDATE harness.app_execution SET interruptions = interruptions + 1 WHERE id = e.id;
            PERFORM harness._app_v2_append_status(e.session, e.id, 1, 'Incomplete provider result abandoned after restart.');
        END IF;
    END LOOP;
END
$$;

REVOKE ALL ON TYPE harness.app_v2_session_reply FROM PUBLIC;
REVOKE ALL ON FUNCTION harness._app_v2_valid_labels(jsonb), harness._app_v2_parse_labels(text), harness._app_v2_bump_summary(),
    harness._app_v2_phase(text), harness._app_v2_nanos(timestamptz), harness._app_v2_prompt_summary(text),
    harness._app_v2_map_legacy_scope(text,text,uuid,uuid), harness._app_v2_invalidate_frontier(uuid),
    harness._app_v2_next_sequence(uuid), harness._app_v2_summary_event(),
    harness._app_v2_append_status(uuid,bigint,integer,text),
    harness._app_v2_record_archive(uuid,bigint,bigint,text,bytea),
    harness._app_v2_prune_requests(uuid,integer),
    harness._app_v2_session_position(uuid,uuid,uuid,bigint),
    harness._app_v2_session_command(integer,uuid,uuid,uuid,bytea,uuid,bigint,text,text,text,uuid,uuid,uuid),
    harness._app_v2_ack(uuid,uuid,uuid,bigint,bigint),
    harness._app_v2_summaries(uuid,uuid,integer,uuid,uuid,bigint,integer,jsonb,boolean,integer),
    harness._app_v2_fail_inference(bigint,integer,text),
    harness._app_v2_recover_inference(integer, integer) FROM PUBLIC;

CREATE FUNCTION harness._app_v2_tool_immutable() RETURNS trigger
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
BEGIN
    RAISE EXCEPTION 'v2 tool inputs and issued grants are immutable' USING ERRCODE = '55000';
END
$$;

CREATE OR REPLACE FUNCTION harness._app_v2_write_chunks(p_operation bigint, p_first integer,
    p_channels integer[], p_chunks bytea[]) RETURNS integer
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE tool_session uuid;
        tool_execution bigint;
        received boolean;
        completed boolean;
        last_chunk integer;
        output_bytes integer;
        n integer := cardinality(p_chunks);
        retry integer;
        invalid_at bigint;
        conflict_at bigint;
        added_bytes bigint;
        hi bigint;
BEGIN
    IF (array_ndims(p_channels) = 1 AND array_ndims(p_chunks) = 1
        AND array_lower(p_channels, 1) = 1 AND array_lower(p_chunks, 1) = 1
        AND cardinality(p_channels) = n AND n BETWEEN 1 AND 64
        AND p_first BETWEEN 1 AND 2049 - n) IS NOT TRUE THEN RETURN 13; END IF;

    -- Native lock_grant holds execution, tool and substrate authority through
    -- this function and through commit, including for exact settled retries.
    SELECT g.session, t.execution, t.received, t.completion IS NOT NULL, t.last_chunk, t.output_bytes
        INTO STRICT tool_session, tool_execution, received, completed, last_chunk, output_bytes
        FROM harness.app_tool t JOIN harness.app_v2_tool_grant g USING (operation)
        WHERE t.operation = p_operation;
    IF NOT received THEN RETURN 12; END IF;
    retry := greatest(0, least(n, last_chunk - p_first + 1));

    SELECT min(b.ord) FILTER (WHERE (b.channel IN (1, 2) AND octet_length(b.data) BETWEEN 1 AND 131072) IS NOT TRUE),
        min(b.ord) FILTER (WHERE
            (b.ord <= retry AND (c.channel, c.data) IS DISTINCT FROM (b.channel, b.data))
            OR (b.ord = retry + 1 AND (completed OR p_first > last_chunk + 1))),
        coalesce(sum(octet_length(b.data)) FILTER (WHERE b.ord > retry), 0)
        INTO invalid_at, conflict_at, added_bytes
        FROM unnest(p_channels, p_chunks) WITH ORDINALITY AS b(channel, data, ord)
        LEFT JOIN harness.app_tool_chunk c ON c.operation = p_operation AND c.sequence = p_first + b.ord::integer - 1
            AND b.ord <= retry;
    -- Preserve first-error order, with malformed data winning on the same
    -- ordinal. The aggregate cap cannot fail before a retry/gap conflict.
    IF conflict_at IS NOT NULL AND (invalid_at IS NULL OR conflict_at < invalid_at) THEN RETURN 12; END IF;
    IF invalid_at IS NOT NULL OR output_bytes + added_bytes > 131072 THEN RETURN 13; END IF;
    IF retry = n THEN RETURN 1; END IF;

    hi := harness._app_v2_reserve_sequences(tool_session, n - retry);
    WITH written_chunks AS (
        INSERT INTO harness.app_tool_chunk(operation, sequence, channel, data)
        SELECT p_operation, p_first + b.ord::integer - 1, b.channel, b.data
        FROM unnest(p_channels, p_chunks) WITH ORDINALITY AS b(channel, data, ord)
        WHERE b.ord > retry ORDER BY b.ord
        RETURNING sequence, channel
    ), written_events AS (
        INSERT INTO harness.app_event(session, sequence, execution, kind, created_at, operation, chunk_sequence, channel)
        SELECT tool_session, hi - (p_first + n - 1 - c.sequence), tool_execution, 'tool_output',
            clock_timestamp(), p_operation, c.sequence, c.channel
        FROM written_chunks c ORDER BY c.sequence
        RETURNING sequence, created_at
    )
    UPDATE harness.app_v2_session v SET updated_at = e.created_at,
        summary_revision = harness._app_v2_queue_summary(tool_session)
        FROM written_events e WHERE v.session = tool_session AND NOT v.legacy AND e.sequence = hi;
    IF NOT FOUND THEN RAISE EXCEPTION 'typed event requires a v2 session' USING ERRCODE = 'XX001'; END IF;

    UPDATE harness.app_tool t SET last_chunk = p_first + n - 1, output_bytes = t.output_bytes + added_bytes
        WHERE t.operation = p_operation;
    RETURN 0;
END
$$;

CREATE FUNCTION harness._app_v2_tool_render(p_call text, p_completion jsonb, p_stdout bytea, p_stderr bytea)
RETURNS jsonb LANGUAGE sql IMMUTABLE SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT jsonb_build_object('type', 'function_call_output', 'call_id', p_call, 'output',
        (p_completion || jsonb_build_object('outcome', (ARRAY['succeeded','failed','declined','canceled','timed_out'])
            [(p_completion->>'outcome')::integer], 'stdout', harness._app_observation_text(p_stdout),
            'stderr', harness._app_observation_text(p_stderr)))::text)
$$;

REVOKE ALL ON FUNCTION harness._app_v2_tool_immutable(),
    harness._app_v2_write_chunks(bigint, integer, integer[], bytea[]),
    harness._app_v2_tool_render(text, jsonb, bytea, bytea) FROM PUBLIC;

-- Expand a settled context reference directly from its ordered chunk stream.
-- Absent channels render as empty strings, matching signed settlement.
CREATE FUNCTION harness._app_v2_tool_context(p_operation bigint, p_call text, p_completion jsonb)
RETURNS text AS 'MODULE_PATHNAME', 'harness_app_v2_tool_context'
LANGUAGE C STABLE STRICT SET search_path = pg_catalog, harness, pg_temp;

REVOKE ALL ON FUNCTION harness._app_v2_tool_context(bigint, text, jsonb) FROM PUBLIC;

CREATE FUNCTION harness._app_v2_wake_tool_scheduler() RETURNS trigger
AS 'MODULE_PATHNAME', 'harness_app_v2_wake_tool_scheduler'
LANGUAGE c SET search_path = pg_catalog, harness, pg_temp;
REVOKE ALL ON FUNCTION harness._app_v2_wake_tool_scheduler() FROM PUBLIC;

CREATE FUNCTION harness._app_v2_store_final(p_execution bigint, p_epoch integer, p_output text, p_display text,
    p_kind text, p_model text, p_input bigint, p_out bigint, p_cached bigint, p_reasoning bigint, p_duration bigint,
    p_terminal boolean)
RETURNS integer LANGUAGE C SET search_path = pg_catalog, harness, pg_temp
AS 'MODULE_PATHNAME', 'harness_app_v2_store_final';

REVOKE ALL ON FUNCTION harness._app_v2_store_final(bigint,integer,text,text,text,text,bigint,bigint,bigint,bigint,bigint,boolean) FROM PUBLIC;

CREATE FUNCTION harness._app_v2_tool_schemas(bigint, uuid, uuid) RETURNS text
AS 'MODULE_PATHNAME', 'harness_app_v2_tool_schemas' LANGUAGE C STABLE STRICT SET search_path = pg_catalog, harness, pg_temp;

REVOKE ALL ON FUNCTION harness._app_v2_tool_schemas(bigint, uuid, uuid) FROM PUBLIC;

CREATE FUNCTION harness._app_v2_begin(p_execution bigint, p_worker integer, p_generation bigint,
    p_admission_prompt text, p_item_count integer, p_context_bytes integer)
RETURNS TABLE(disposition integer, execution bigint, epoch integer, session uuid, owner uuid, workspace uuid,
    credential_id uuid, trace_id uuid, model text, instructions text, tools text)
AS 'MODULE_PATHNAME', 'harness_app_v2_begin' LANGUAGE C SET search_path = pg_catalog, harness, pg_temp;
REVOKE ALL ON FUNCTION harness._app_v2_begin(bigint, integer, bigint, text, integer, integer) FROM PUBLIC;

CREATE FUNCTION harness._app_v2_begin(p_execution bigint, p_worker integer, p_generation bigint)
RETURNS TABLE(disposition integer, execution bigint, epoch integer, session uuid, owner uuid, workspace uuid,
    credential_id uuid, trace_id uuid, model text, instructions text, tools text)
AS 'MODULE_PATHNAME', 'harness_app_v2_begin' LANGUAGE C SET search_path = pg_catalog, harness, pg_temp;
REVOKE ALL ON FUNCTION harness._app_v2_begin(bigint, integer, bigint) FROM PUBLIC;

-- Wake the inference scheduler only when an execution enters state='ready',
-- not on every history event write.
CREATE FUNCTION harness._app_v2_wake_ready_scheduler() RETURNS trigger
AS 'MODULE_PATHNAME', 'harness_app_v2_wake_ready_scheduler'
LANGUAGE c SET search_path = pg_catalog, harness, pg_temp;
REVOKE ALL ON FUNCTION harness._app_v2_wake_ready_scheduler() FROM PUBLIC;

CREATE FUNCTION harness._app_v2_check_session_labels() RETURNS trigger
LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
BEGIN
    IF NOT harness._app_v2_valid_labels(NEW.labels) THEN
        RAISE EXCEPTION 'new row for relation "app_v2_session" violates check constraint "app_v2_session_labels_check"'
            USING ERRCODE = '23514';
    END IF;
    RETURN NEW;
END
$$;
REVOKE ALL ON FUNCTION harness._app_v2_check_session_labels() FROM PUBLIC;

CREATE FUNCTION harness._app_v2_publish_final(p_execution bigint, p_epoch integer, p_session uuid,
    p_display_bytes integer, p_display text, p_kind text, p_model text, p_input bigint, p_out bigint, p_cached bigint,
    p_reasoning bigint, p_duration bigint, p_terminal boolean, p_batch jsonb,
    p_call_ids text[], p_primitive_ids bigint[], p_raw_arguments bytea[], p_parsed_arguments jsonb[],
    p_arguments_sha256 bytea[], p_failure text)
RETURNS integer LANGUAGE plpgsql SET search_path = pg_catalog, harness, pg_temp AS $$
DECLARE prior_count integer;
        prior_bytes integer;
        batch_count integer;
        added_bytes bigint;
        failure text := p_failure;
        turn record;
        kept_turns integer := 0;
        kept_bytes integer := 0;
        hi bigint;
        has_display boolean := (p_display_bytes > 0 OR p_display IS NOT NULL) IS TRUE;
        result_phase integer := CASE WHEN p_terminal THEN 6 ELSE 3 END;
        result_detail text := CASE WHEN p_terminal THEN '' ELSE 'Waiting for an authorized runner.' END;
        now_ts timestamptz;
BEGIN
    IF failure IS NULL THEN
        SELECT t.item_count, t.context_bytes INTO STRICT prior_count, prior_bytes
            FROM harness.app_execution t WHERE t.id = p_execution;
        WITH items AS MATERIALIZED (
            SELECT x.item, x.ord, octet_length(x.item::text) AS len
            FROM jsonb_array_elements(p_batch) WITH ORDINALITY AS x(item, ord)
        ), size AS (
            SELECT count(*)::integer AS n, coalesce(sum(len + 2), 0) AS bytes FROM items
        ), added AS (
            INSERT INTO harness.app_context_item(execution, ordinal, epoch, source, item, byte_len)
            SELECT p_execution, prior_count + x.ord::integer, p_epoch, 'provider', x.item, x.len
            FROM items x CROSS JOIN size s WHERE prior_bytes + s.bytes <= 9437184
        )
        SELECT n, bytes INTO STRICT batch_count, added_bytes FROM size;
        IF prior_bytes + added_bytes > 9437184 THEN
            failure := 'Provider result exceeds the bounded current-turn context.';
        END IF;
    END IF;
    IF failure IS NOT NULL THEN
        UPDATE harness.app_inference SET state = 'failed', detail = failure
            WHERE (execution, epoch) = (p_execution, p_epoch);
        PERFORM harness._app_v2_step(p_execution, 'fail');
        PERFORM harness._app_v2_append_status(p_session, p_execution, 7, failure);
        RETURN 1;
    END IF;
    UPDATE harness.app_inference SET state = 'succeeded', provider_kind = p_kind, model = p_model,
        input_tokens = p_input, output_tokens = p_out, cached_input_tokens = p_cached, reasoning_tokens = p_reasoning,
        duration_ms = p_duration WHERE (execution, epoch) = (p_execution, p_epoch);
    IF batch_count > 0 THEN
        UPDATE harness.app_execution SET item_count = prior_count + batch_count, context_bytes = (prior_bytes + added_bytes)::integer
            WHERE id = p_execution;
    END IF;
    IF p_terminal THEN
        PERFORM harness._app_v2_step(p_execution, 'complete');
    ELSE
        INSERT INTO harness.app_tool(execution, epoch, ordinal, call_id, action, primitive_id, capability,
            arguments, arguments_json, arguments_sha256, resource_path)
        SELECT p_execution, p_epoch, a.ordinal, a.id, p.action, a.primitive_id, p.capability,
            '{}'::jsonb, a.bytes, a.digest,
            CASE WHEN p.path_scoped AND harness._app_scope_path(a.args->>'path') THEN a.args->>'path' END
        FROM unnest(p_call_ids, p_primitive_ids, p_parsed_arguments, p_raw_arguments, p_arguments_sha256)
            WITH ORDINALITY AS a(id, primitive_id, args, bytes, digest, ordinal)
        JOIN harness.app_primitive p ON p.primitive_id = a.primitive_id;
        PERFORM harness._app_v2_step(p_execution, 'tools');
        UPDATE harness.app_execution SET interruptions = 0 WHERE id = p_execution;
    END IF;
    hi := harness._app_v2_reserve_sequences(p_session, CASE WHEN has_display THEN 3 ELSE 2 END);
    now_ts := clock_timestamp();
    IF has_display THEN
        INSERT INTO harness.app_event(session, sequence, execution, kind, created_at, epoch, display_text,
            event_text, phase, display_start, display_count, display_bytes)
        VALUES (p_session, hi - 2, p_execution, 'assistant_message', now_ts, p_epoch, p_display, NULL, NULL,
                CASE WHEN p_display_bytes > 0 THEN prior_count + 1 END,
                CASE WHEN p_display_bytes > 0 THEN batch_count END, nullif(p_display_bytes, 0)),
               (p_session, hi - 1, p_execution, 'usage', now_ts, p_epoch, NULL, NULL, NULL, NULL, NULL, NULL),
               (p_session, hi, p_execution, 'status', now_ts, NULL, NULL, result_detail, result_phase, NULL, NULL, NULL);
    ELSE
        INSERT INTO harness.app_event(session, sequence, execution, kind, created_at, epoch, event_text, phase)
        VALUES (p_session, hi - 1, p_execution, 'usage', now_ts, p_epoch, NULL, NULL),
               (p_session, hi, p_execution, 'status', now_ts, NULL, result_detail, result_phase);
    END IF;
    IF p_terminal THEN
        INSERT INTO harness.app_session_memory(session, turn_seq, execution)
        SELECT id, latest, p_execution FROM harness.app_session WHERE id = p_session;
        FOR turn IN SELECT turn_seq, execution FROM harness.app_session_memory WHERE session = p_session ORDER BY turn_seq DESC LOOP
            SELECT kept_bytes + t.context_bytes + 2 INTO STRICT kept_bytes FROM harness.app_execution t WHERE t.id = turn.execution;
            kept_turns := kept_turns + 1;
            IF kept_turns > 8 OR kept_bytes > 196608 THEN
                DELETE FROM harness.app_session_memory WHERE session = p_session AND turn_seq <= turn.turn_seq;
                EXIT;
            END IF;
        END LOOP;
    END IF;
    RETURN 0;
END
$$;

-- Decode just the provider item range owned by this final. Missing or
-- malformed references produce NULL, which the replay reader rejects.
CREATE FUNCTION harness._app_v2_context_display(p_execution bigint, p_epoch integer,
    p_start integer, p_count integer, p_bytes integer) RETURNS text
LANGUAGE sql STABLE STRICT SET search_path = pg_catalog, harness, pg_temp
BEGIN ATOMIC
    WITH items AS MATERIALIZED (
        SELECT i.ordinal, i.item
        FROM harness.app_context_item i
        WHERE i.execution = p_execution AND i.ordinal BETWEEN p_start AND p_start + (p_count - 1)
            AND i.epoch = p_epoch AND i.source = 'provider'
    ), parts AS (
        SELECT i.ordinal, p.ord, CASE p.part->>'type'
            WHEN 'output_text' THEN p.part->'text'
            WHEN 'refusal' THEN p.part->'refusal'
            END AS value
        FROM items i
        CROSS JOIN LATERAL jsonb_array_elements(CASE
            WHEN i.item->>'type' = 'message' AND jsonb_typeof(i.item->'content') = 'array'
            THEN i.item->'content' ELSE '[]'::jsonb END)
            WITH ORDINALITY AS p(part, ord)
        WHERE p.part->>'type' IN ('output_text', 'refusal')
    ), rendered AS (
        SELECT string_agg(value #>> '{}', '' ORDER BY ordinal, ord) AS display,
            bool_and((jsonb_typeof(value) = 'string') IS TRUE) AS valid
        FROM parts
    )
    SELECT CASE WHEN valid AND (SELECT count(*) FROM items) = p_count AND octet_length(display) = p_bytes
        THEN display END FROM rendered;
END;

-- Raise replay page cap from 4 to 32 ordered rows (bounded by byte capacity in C).
CREATE FUNCTION harness._app_v2_replay(p_session uuid, p_after bigint, p_limit integer)
RETURNS TABLE (sequence bigint, execution bigint, kind integer, created_ns bigint, operation bigint,
    attempt bigint, generation bigint, epoch integer, phase integer, primitive_version bigint,
    chunk_sequence integer, channel integer, outcome integer, exit_code integer, signal bigint, truncated boolean,
    input_tokens bigint, output_tokens bigint, cached_input_tokens bigint, reasoning_tokens bigint, duration_ms bigint,
    arg1 bigint, arg2 bigint, event_text text, primitive_action text, data bytea, usage_model text,
    extra1 text, extra2 text, legacy_owner text, legacy_workspace text)
LANGUAGE sql STABLE
BEGIN ATOMIC
    WITH page AS MATERIALIZED (
        SELECT e.*, e.body->'ref' AS ref, e.body->'args' AS args, e.body->>'action' AS action
        FROM (SELECT * FROM harness.app_event x WHERE x.session = p_session AND x.sequence > p_after
              ORDER BY x.sequence LIMIT 32) e
        ORDER BY e.sequence LIMIT least(greatest(p_limit, 1), 32)
    ), projected AS NOT MATERIALIZED (
        SELECT e.*, CASE
            WHEN e.created_at IS NOT NULL THEN CASE e.kind WHEN 'user' THEN 1 WHEN 'assistant_message' THEN 2
                WHEN 'status' THEN 3 WHEN 'usage' THEN 4 WHEN 'tool_offered' THEN 5
                WHEN 'tool_output' THEN 6 WHEN 'tool_observation' THEN 7 END
            WHEN e.ref IS NOT NULL AND ((e.ref->>'session')::uuid, (e.ref->>'execution')::bigint) IS DISTINCT FROM (e.session, e.execution)
                THEN NULL
            ELSE CASE e.kind WHEN 'user' THEN 1 WHEN 'status' THEN 3 WHEN 'usage' THEN 4 WHEN 'model' THEN 8
                WHEN 'tool' THEN 9 WHEN 'chunk' THEN 10 WHEN 'completion' THEN 11 END END AS detail_kind,
            coalesce(e.operation, (e.ref->>'operation')::bigint) AS op,
            coalesce(e.chunk_sequence, CASE WHEN e.kind = 'chunk' THEN (e.body->>'sequence')::integer
                WHEN e.kind = 'completion' THEN (e.body->>'final_sequence')::integer END) AS chunk_index
        FROM page e
    )
    SELECT e.sequence, e.execution, e.detail_kind, harness._app_v2_nanos(e.created_at), e.op,
        coalesce(e.attempt, (e.ref->>'attempt')::bigint), coalesce(e.generation, (e.ref->>'generation')::bigint),
        e.epoch, coalesce(e.phase, harness._app_v2_phase(e.body->>'phase')), e.primitive_version, e.chunk_index,
        coalesce(e.channel, (e.body->>'channel')::integer),
        coalesce(e.outcome, array_position(ARRAY['succeeded','failed','declined','canceled','timed_out','ambiguous'], e.body->>'outcome')),
        coalesce(e.exit_code, (e.body->>'exit_code')::integer), coalesce(e.signal, (e.body->>'signal')::bigint),
        coalesce(e.truncated, (e.body->>'truncated')::boolean),
        coalesce(i.input_tokens, CASE WHEN e.detail_kind = 4 THEN (e.body->>'input')::bigint END),
        coalesce(i.output_tokens, CASE WHEN e.detail_kind = 4 THEN (e.body->>'output')::bigint END),
        coalesce(i.cached_input_tokens, CASE WHEN e.detail_kind = 4 THEN (e.body->>'cached')::bigint END),
        i.reasoning_tokens, i.duration_ms,
        CASE e.action WHEN 'read_file' THEN (e.args->>'offset')::numeric::bigint
            WHEN 'run_shell' THEN (e.args->>'timeout_seconds')::numeric::bigint END,
        (e.args->>'limit')::numeric::bigint,
        CASE WHEN e.display_start IS NOT NULL THEN
            harness._app_v2_context_display(e.execution, e.epoch, e.display_start, e.display_count, e.display_bytes)
        ELSE coalesce(e.display_text, e.event_text, CASE e.detail_kind WHEN 9 THEN coalesce(e.args->>'path', e.args->>'command')
            WHEN 1 THEN e.body->>'text' WHEN 8 THEN e.body->>'text' WHEN 3 THEN e.body->>'detail'
            WHEN 11 THEN e.body->>'detail' END) END,
        coalesce(e.primitive_action, e.action),
        CASE WHEN e.detail_kind = 10 AND (e.body ? 'data') THEN decode(e.body->>'data', 'hex')
            ELSE c.data END,
        i.model,
        CASE e.action WHEN 'search' THEN e.args->>'needle' WHEN 'write_file' THEN e.args->>'content'
            WHEN 'replace_text' THEN e.args->>'old_content' END,
        e.args->>'new_content',
        CASE WHEN e.detail_kind IN (9,10,11) THEN e.ref->>'owner' END,
        CASE WHEN e.detail_kind IN (9,10,11) THEN e.ref->>'workspace' END
    FROM projected e
    LEFT JOIN LATERAL (
        SELECT x.input_tokens, x.output_tokens, x.cached_input_tokens, x.reasoning_tokens, x.duration_ms, x.model
        FROM harness.app_inference x WHERE e.detail_kind = 4 AND (x.execution, x.epoch) = (e.execution, e.epoch)
        OFFSET 0
    ) i ON true
    LEFT JOIN LATERAL (
        SELECT x.data FROM harness.app_tool_chunk x
        WHERE e.detail_kind IN (6,10) AND (x.operation, x.sequence) = (e.op, e.chunk_index)
        OFFSET 0
    ) c ON true
    ORDER BY e.sequence;
END;

REVOKE ALL ON FUNCTION harness._app_v2_publish_final(bigint,integer,uuid,integer,text,text,text,bigint,bigint,bigint,bigint,bigint,
    boolean,jsonb,text[],bigint[],bytea[],jsonb[],bytea[],text), harness._app_v2_replay(uuid,bigint,integer),
    harness._app_v2_context_display(bigint,integer,integer,integer,integer) FROM PUBLIC;

CREATE OR REPLACE FUNCTION harness._app_v2_workspace_lock(p_workspace uuid) RETURNS void
LANGUAGE sql SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT pg_catalog.pg_advisory_xact_lock(
        pg_catalog.hashtextextended(p_workspace::text, 4859972357858808));
$$;
REVOKE ALL ON FUNCTION harness._app_v2_workspace_lock(uuid) FROM PUBLIC;

-- A v2 run's current node is derived from the application phase for inspection.
CREATE OR REPLACE FUNCTION harness._public(p_run bigint, p_observations jsonb DEFAULT NULL) RETURNS jsonb
LANGUAGE sql STABLE SET search_path = pg_catalog, harness, pg_temp AS $$
    SELECT jsonb_build_object('run', r.id, 'revision', r.revision, 'node', coalesce(e.state, r.node),
            'input', r.input, 'value', r.value, 'status', r.status,
            'children', (SELECT coalesce(jsonb_agg(c.id ORDER BY c.id), '[]') FROM harness.run AS c WHERE c.parent = r.id),
            'observations', coalesce(p_observations, harness._observations(r.id)))
    FROM harness.run AS r LEFT JOIN harness.app_execution AS e ON e.id = r.id AND e.v2
    WHERE r.id = p_run
$$;

-- Enforce M4.1 multi-obligation exit invariant (mirrors AgentTurn.lean):
-- settling tool B cannot authorize resume, next, fail, or terminal cancel
-- while any offered tool A in the current epoch remains open or undischarged.
CREATE FUNCTION harness._app_v2_apply_step(p_run bigint, p_command text) RETURNS bigint
AS 'MODULE_PATHNAME', 'harness_app_v2_apply_step'
LANGUAGE C VOLATILE SECURITY DEFINER SET search_path = pg_catalog, harness, pg_temp;
REVOKE ALL ON FUNCTION harness._app_v2_apply_step(bigint, text) FROM PUBLIC;
GRANT EXECUTE ON FUNCTION harness._app_v2_apply_step(bigint, text) TO harness_app_controller;

CREATE FUNCTION harness._app_v2_step(bigint, text) RETURNS bigint
AS 'MODULE_PATHNAME', 'harness_app_v2_step' LANGUAGE c STRICT;
REVOKE ALL ON FUNCTION harness._app_v2_step(bigint, text) FROM PUBLIC;
