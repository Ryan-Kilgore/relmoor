-- Keep complex, hot row-shape predicates as one enforced CHECK each. The
-- executor initializes the CHECK expression for every statement execution.
CREATE FUNCTION harness._app_event_shape(text,jsonb,timestamptz,text,text,integer,integer,
    bigint,bigint,bigint,integer,integer,text,bigint,integer,integer,bigint,boolean,integer,integer,integer)
RETURNS boolean AS 'MODULE_PATHNAME', 'harness_app_event_shape' LANGUAGE C IMMUTABLE;
CREATE FUNCTION harness._app_tool_shape(integer,integer,integer,integer,bytea,bytea,bytea,
    bigint,bigint,bigint,bytea,boolean,boolean,jsonb,jsonb,boolean)
RETURNS boolean AS 'MODULE_PATHNAME', 'harness_app_tool_shape' LANGUAGE C IMMUTABLE;
REVOKE ALL ON FUNCTION harness._app_event_shape(text,jsonb,timestamptz,text,text,integer,integer,
    bigint,bigint,bigint,integer,integer,text,bigint,integer,integer,bigint,boolean,integer,integer,integer),
    harness._app_tool_shape(integer,integer,integer,integer,bytea,bytea,bytea,
    bigint,bigint,bigint,bytea,boolean,boolean,jsonb,jsonb,boolean) FROM PUBLIC;

CREATE TABLE harness.app_session (
    id uuid PRIMARY KEY DEFAULT gen_random_uuid(),
    owner text NOT NULL,
    workspace text NOT NULL,
    open_request text NOT NULL,
    model text NOT NULL,
    capabilities integer NOT NULL,
    latest bigint NOT NULL DEFAULT 0,
    acknowledged bigint NOT NULL DEFAULT 0 CHECK (acknowledged BETWEEN 0 AND latest),
    min_retained_sequence bigint NOT NULL DEFAULT 1,
    UNIQUE (owner, workspace, open_request),
    CONSTRAINT app_session_retained_floor CHECK (min_retained_sequence >= 1 AND min_retained_sequence - 1 <= latest)
);

CREATE TABLE harness.app_execution (
    id bigint PRIMARY KEY REFERENCES harness.run(id),
    session uuid NOT NULL REFERENCES harness.app_session(id),
    prompt_request text NOT NULL,
    prompt text NOT NULL CHECK (octet_length(prompt) BETWEEN 1 AND 32768),
    item_count integer NOT NULL CHECK (item_count > 0),
    context_bytes integer NOT NULL,
    state text NOT NULL DEFAULT 'ready' CHECK (state IN
        ('ready', 'inferring', 'waiting', 'doing', 'canceling', 'completed', 'failed', 'canceled')),
    epoch integer NOT NULL DEFAULT 0 CHECK (epoch BETWEEN 0 AND 24),
    interruptions integer NOT NULL DEFAULT 0 CHECK (interruptions BETWEEN 0 AND 3),
    v2 boolean NOT NULL DEFAULT false,
    credential_id uuid,
    trace_id uuid,
    v2_owner uuid,
    v2_workspace uuid,
    UNIQUE (session, prompt_request),
    UNIQUE (session, id),
    CONSTRAINT app_execution_context_bytes_check CHECK
        (context_bytes BETWEEN 2 AND CASE WHEN v2 THEN 9437184 ELSE 524288 END),
    CONSTRAINT app_execution_v2_identity CHECK
        (v2 = (credential_id IS NOT NULL) AND (v2 OR trace_id IS NULL)),
    CONSTRAINT app_execution_v2_scope CHECK (num_nonnulls(v2_owner, v2_workspace) = CASE WHEN v2 THEN 2 ELSE 0 END)
);
CREATE UNIQUE INDEX app_execution_active ON harness.app_execution (session)
    WHERE state NOT IN ('completed', 'failed', 'canceled');
CREATE INDEX app_execution_ready ON harness.app_execution (id) WHERE state = 'ready';
-- Recovery must not walk every session with active but non-inferencing work.
CREATE INDEX app_execution_inferring ON harness.app_execution (id) WHERE state = 'inferring';
CREATE INDEX app_execution_v2_ready ON harness.app_execution (id) WHERE v2 AND state = 'ready';
CREATE INDEX app_execution_v2_inferring ON harness.app_execution (id) WHERE v2 AND state = 'inferring';
-- Terminal execution history must not participate in runner sweeps.
CREATE INDEX app_execution_v2_tool_candidates ON harness.app_execution (v2_owner, v2_workspace, id)
    WHERE v2 AND state IN ('waiting', 'doing', 'canceling');

CREATE TABLE harness.app_inference (
    execution bigint NOT NULL REFERENCES harness.app_execution(id),
    epoch integer NOT NULL,
    state text NOT NULL DEFAULT 'started' CHECK (state IN ('started', 'succeeded', 'failed', 'canceled', 'abandoned')),
    output jsonb CHECK (octet_length(output::text) <= 262144),
    usage jsonb,
    detail text,
    streamed_bytes integer NOT NULL DEFAULT 0 CHECK (streamed_bytes BETWEEN 0 AND 262144),
    streamed_events integer NOT NULL DEFAULT 0 CHECK (streamed_events BETWEEN 0 AND 2048),
    provider_kind text,
    model text,
    input_tokens bigint,
    output_tokens bigint,
    cached_input_tokens bigint,
    reasoning_tokens bigint,
    duration_ms bigint,
    worker_index integer,
    worker_generation bigint,
    PRIMARY KEY (execution, epoch),
    CONSTRAINT app_inference_result CHECK ((state = 'succeeded') = (num_nonnulls(output, provider_kind) = 1)
        AND num_nonnulls(output, provider_kind) <= 1),
    CONSTRAINT app_inference_v2_usage CHECK (CASE WHEN provider_kind IS NULL THEN
        num_nonnulls(model, input_tokens, output_tokens, cached_input_tokens, reasoning_tokens, duration_ms) = 0
        ELSE (provider_kind IN ('oauth_codex', 'openai_compatible')
            AND octet_length(model) BETWEEN 1 AND 128 AND input_tokens >= 0 AND output_tokens >= 0
            AND cached_input_tokens >= 0 AND reasoning_tokens >= 0 AND duration_ms >= 0) IS TRUE END),
    CHECK ((worker_index IS NULL) = (worker_generation IS NULL))
);

CREATE TABLE harness.app_tool (
    execution bigint NOT NULL,
    epoch integer NOT NULL,
    ordinal integer NOT NULL,
    call_id text NOT NULL,
    action text NOT NULL,
    primitive_id bigint NOT NULL,
    capability integer NOT NULL,
    arguments jsonb NOT NULL,
    operation bigint UNIQUE,
    attempt bigint,
    generation bigint,
    evidence_nonce bytea,
    offered boolean NOT NULL DEFAULT false,
    received boolean NOT NULL DEFAULT false,
    last_chunk integer NOT NULL DEFAULT 0,
    output_bytes integer NOT NULL DEFAULT 0,
    ambiguity jsonb,
    completion jsonb,
    runner_report jsonb,
    joined_evidence jsonb,
    legacy_settlement boolean NOT NULL DEFAULT false,
    reconciliation_requested boolean NOT NULL DEFAULT false,
    authority_lost boolean NOT NULL DEFAULT false,
    arguments_json bytea,
    arguments_sha256 bytea,
    snapshot_sha256 bytea,
    resource_path text,
    output_ref jsonb,
    rendered_bytes integer,
    PRIMARY KEY (execution, epoch, ordinal),
    UNIQUE (execution, call_id),
    FOREIGN KEY (primitive_id, action) REFERENCES harness.app_primitive(primitive_id, action),
    FOREIGN KEY (execution, epoch) REFERENCES harness.app_inference(execution, epoch),
    FOREIGN KEY (execution, operation) REFERENCES harness.operation(run, id),
    FOREIGN KEY (operation, attempt) REFERENCES harness.attempt(operation, id),
    CONSTRAINT app_tool_shape CHECK (harness._app_tool_shape(ordinal, capability, last_chunk, output_bytes,
        arguments_json, arguments_sha256, snapshot_sha256, operation, attempt, generation, evidence_nonce,
        offered, received, completion, joined_evidence, legacy_settlement))
);

CREATE TABLE harness.app_tool_chunk (
    operation bigint NOT NULL REFERENCES harness.app_tool(operation),
    sequence integer NOT NULL,
    channel integer NOT NULL CHECK (channel IN (1, 2)),
    data bytea NOT NULL,
    PRIMARY KEY (operation, sequence),
    CONSTRAINT app_tool_chunk_data_check CHECK (octet_length(data) BETWEEN 1 AND 131072)
);

CREATE TABLE harness.app_event (
    session uuid NOT NULL,
    sequence bigint NOT NULL,
    execution bigint NOT NULL,
    kind text NOT NULL,
    body jsonb,
    created_at timestamptz,
    display_text text,
    event_text text,
    phase integer,
    epoch integer,
    operation bigint,
    attempt bigint,
    generation bigint,
    chunk_sequence integer,
    channel integer,
    primitive_action text,
    primitive_version bigint,
    outcome integer,
    exit_code integer,
    signal bigint,
    truncated boolean,
    -- New assistant events reference an exact range of provider context
    -- items. Old events keep their inline display (including legacy replay).
    display_start integer,
    display_count integer,
    display_bytes integer,
    PRIMARY KEY (session, sequence),
    FOREIGN KEY (session, execution) REFERENCES harness.app_execution(session, id),
    CONSTRAINT app_event_version CHECK (harness._app_event_shape(kind,body,created_at,display_text,event_text,
        phase,epoch,operation,attempt,generation,chunk_sequence,channel,primitive_action,primitive_version,
        outcome,exit_code,signal,truncated,display_start,display_count,display_bytes))
);
CREATE UNIQUE INDEX app_event_v2_final_epoch ON harness.app_event(execution, epoch)
    WHERE kind = 'assistant_message';
CREATE UNIQUE INDEX app_event_v2_usage_epoch ON harness.app_event(execution, epoch)
    WHERE kind = 'usage' AND created_at IS NOT NULL;

CREATE TABLE harness.app_residual (
    operation bigint PRIMARY KEY REFERENCES harness.app_tool(operation),
    workspace text NOT NULL,
    resource text,
    writes boolean NOT NULL
);
CREATE INDEX app_residual_workspace ON harness.app_residual (workspace, resource);

CREATE TABLE harness.app_context_item (
    execution bigint NOT NULL REFERENCES harness.app_execution(id),
    ordinal integer NOT NULL CHECK (ordinal > 0),
    epoch integer NOT NULL CHECK (epoch BETWEEN 0 AND 24),
    source text NOT NULL CHECK (source IN ('prompt', 'provider', 'tool')),
    item jsonb NOT NULL,
    byte_len integer NOT NULL CHECK (byte_len > 0),
    PRIMARY KEY (execution, ordinal),
    CHECK ((ordinal = 1) = (source = 'prompt') AND (epoch = 0) = (source = 'prompt'))
);

CREATE TABLE harness.app_session_memory (
    session uuid NOT NULL,
    turn_seq bigint NOT NULL CHECK (turn_seq > 0),
    execution bigint NOT NULL UNIQUE,
    PRIMARY KEY (session, turn_seq),
    FOREIGN KEY (session, execution) REFERENCES harness.app_execution(session, id)
);

REVOKE ALL ON harness.app_context_item, harness.app_session_memory FROM PUBLIC;

-- First-use private scope mapping only: no claim, v1 session row, proof or
-- cursor is rewritten. A legacy sidecar permits observation, not execution.
CREATE TABLE harness.app_v2_legacy_scope (
    legacy_owner text NOT NULL CHECK (octet_length(legacy_owner) BETWEEN 1 AND 128),
    legacy_workspace text NOT NULL CHECK (octet_length(legacy_workspace) BETWEEN 1 AND 128),
    owner uuid NOT NULL,
    workspace uuid NOT NULL,
    PRIMARY KEY (legacy_owner, legacy_workspace)
);
CREATE INDEX app_v2_legacy_scope_workspace ON harness.app_v2_legacy_scope(workspace);

CREATE TABLE harness.app_v2_session (
    session uuid PRIMARY KEY REFERENCES harness.app_session(id),
    owner uuid NOT NULL,
    workspace uuid NOT NULL,
    legacy boolean NOT NULL DEFAULT false,
    parent_session_id uuid REFERENCES harness.app_v2_session(session),
    legacy_ack bigint CHECK (legacy_ack >= 0),
    credential_id uuid,
    trace_id uuid,
    labels jsonb NOT NULL DEFAULT '{}',
    created_at timestamptz,
    updated_at timestamptz,
    summary_revision bigint NOT NULL,
    phase integer NOT NULL DEFAULT 0 CHECK (phase BETWEEN 0 AND 10),
    first_prompt_summary text NOT NULL DEFAULT '' CHECK (octet_length(first_prompt_summary) <= 256),
    total_input_tokens bigint NOT NULL DEFAULT 0 CHECK (total_input_tokens >= 0),
    total_output_tokens bigint NOT NULL DEFAULT 0 CHECK (total_output_tokens >= 0),
    total_tool_calls bigint NOT NULL DEFAULT 0 CHECK (total_tool_calls >= 0),
    CHECK (legacy = (legacy_ack IS NOT NULL) AND (NOT legacy OR num_nonnulls(credential_id, trace_id) = 0))
);
ALTER TABLE harness.app_v2_session ADD CONSTRAINT app_v2_session_coordinates UNIQUE (session, owner, workspace);
ALTER TABLE harness.app_execution ADD CONSTRAINT app_execution_v2_coordinates
    FOREIGN KEY (session, v2_owner, v2_workspace) REFERENCES harness.app_v2_session(session, owner, workspace) DEFERRABLE;
CREATE INDEX app_v2_session_owner ON harness.app_v2_session(owner, session);
CREATE INDEX app_v2_session_workspace ON harness.app_v2_session(owner, workspace, session);
CREATE SEQUENCE harness.app_v2_summary_revision_seq AS bigint CACHE 1
    OWNED BY harness.app_v2_session.summary_revision;
REVOKE ALL ON SEQUENCE harness.app_v2_summary_revision_seq FROM PUBLIC;

-- Writers append once per session and transaction. Only the publisher modifies
-- positions, which gives watch pages a commit-ordered cursor across all workers.
CREATE TABLE harness.app_v2_summary_outbox (
    writer xid8 NOT NULL,
    session uuid NOT NULL,
    PRIMARY KEY (writer, session)
) WITH (autovacuum_vacuum_threshold = 128, autovacuum_vacuum_scale_factor = 0.02);
CREATE TABLE harness.app_v2_summary_publication (
    session uuid PRIMARY KEY,
    owner uuid NOT NULL,
    workspace uuid NOT NULL,
    revision bigint NOT NULL UNIQUE
) WITH (autovacuum_vacuum_threshold = 128, autovacuum_vacuum_scale_factor = 0.02);
-- The unique revision index supplies the cursor order for all scopes.
-- For selective scopes the planner can filter first using this narrower index.
CREATE INDEX app_v2_publication_scope ON harness.app_v2_summary_publication(owner, workspace);
REVOKE ALL ON harness.app_v2_summary_outbox, harness.app_v2_summary_publication FROM PUBLIC;

CREATE TABLE harness.app_v2_request (
    owner uuid NOT NULL,
    workspace uuid NOT NULL,
    request_id uuid NOT NULL,
    kind integer NOT NULL CHECK (kind IN (1, 3, 4)),
    semantic_sha256 bytea NOT NULL CHECK (octet_length(semantic_sha256) = 32),
    session uuid NOT NULL REFERENCES harness.app_v2_session(session),
    execution bigint,
    open_model text,
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (owner, workspace, request_id),
    FOREIGN KEY (session, execution) REFERENCES harness.app_execution(session, id),
    CHECK ((kind = 1) = (execution IS NULL) AND (kind = 1) = (open_model IS NOT NULL))
);
-- Expired hot receipts may leave this index only after the whole session
-- prefix is archived. Opaque keys cannot expire out of authority: old exact
-- retries still return their receipts and changed reuse is still a conflict.
CREATE TABLE harness.app_v2_archived_request (LIKE harness.app_v2_request INCLUDING CONSTRAINTS INCLUDING INDEXES);
CREATE INDEX app_v2_request_session_age ON harness.app_v2_request(session, created_at, owner, workspace, request_id);

CREATE TABLE harness.app_v2_archive_manifest (
    session uuid NOT NULL REFERENCES harness.app_v2_session(session),
    first_sequence bigint NOT NULL CHECK (first_sequence > 0),
    last_sequence bigint NOT NULL CHECK (last_sequence BETWEEN first_sequence AND 9223372036854775806),
    archive_uri text NOT NULL CHECK (octet_length(archive_uri) BETWEEN 1 AND 4096),
    sha256 bytea NOT NULL CHECK (octet_length(sha256) = 32),
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (session, first_sequence),
    UNIQUE (session, last_sequence)
);

CREATE TABLE harness.app_v2_tool_grant (
    operation bigint PRIMARY KEY REFERENCES harness.app_tool(operation),
    attempt bigint NOT NULL,
    generation bigint NOT NULL CHECK (generation > 0),
    nonce bytea NOT NULL CHECK (octet_length(nonce) = 16),
    session uuid NOT NULL REFERENCES harness.app_v2_session(session),
    owner uuid NOT NULL,
    workspace uuid NOT NULL,
    binding_id uuid NOT NULL,
    binding_version bigint NOT NULL CHECK (binding_version > 0),
    runner_id uuid NOT NULL,
    runner_incarnation bigint NOT NULL CHECK (runner_incarnation > 0),
    observer_id uuid NOT NULL,
    observer_key_version bigint NOT NULL CHECK (observer_key_version > 0),
    routing_class text NOT NULL DEFAULT 'external_runner'
        CHECK (routing_class = 'external_runner'),
    FOREIGN KEY (operation, attempt) REFERENCES harness.attempt(operation, id)
);

-- Disable TOAST compression across hot application/substrate columns on new writes.
DO $$
DECLARE
    col record;
BEGIN
    FOR col IN
        SELECT c.relname, a.attname
        FROM pg_catalog.pg_class c
        JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace
        JOIN pg_catalog.pg_attribute a ON a.attrelid = c.oid
        WHERE n.nspname = 'harness'
          AND c.relkind = 'r'
          AND a.attnum > 0
          AND NOT a.attisdropped
          AND a.attstorage = 'x'
          AND c.relname NOT IN (
              'app_v2_legacy_scope', 'app_v2_session', 'app_v2_request',
              'app_v2_archived_request', 'app_v2_archive_manifest', 'app_v2_tool_grant',
              'app_v2_observer', 'app_v2_binding', 'app_v2_binding_primitive', 'app_v2_credential'
          )
        ORDER BY c.relname, a.attnum
    LOOP
        EXECUTE format('ALTER TABLE harness.%I ALTER COLUMN %I SET STORAGE EXTERNAL',
            col.relname, col.attname);
    END LOOP;
END
$$;
ALTER TABLE harness.app_event ALTER COLUMN display_text SET STORAGE EXTERNAL,
    ALTER COLUMN event_text SET STORAGE EXTERNAL;
ALTER TABLE harness.app_tool ALTER COLUMN arguments_json SET STORAGE EXTERNAL;

REVOKE ALL ON harness.app_v2_legacy_scope, harness.app_v2_session,
    harness.app_v2_request, harness.app_v2_archived_request, harness.app_v2_archive_manifest,
    harness.app_v2_tool_grant FROM PUBLIC;
