-- Disposable benchmark fixture only. This is synthetic terminal history, not
-- evidence of provider calls, signed effects, or successful runtime settlement.
BEGIN;
SET LOCAL synchronous_commit = off;
CREATE TEMP TABLE bench_history ON COMMIT DROP AS
SELECT n, md5('bench-history/session/' || n)::uuid AS session,
       md5('bench-history/prompt/' || n)::uuid AS request,
       nextval(pg_get_serial_sequence('harness.run', 'id')) AS execution,
       timestamptz '2025-01-01 00:00:00+00' + n * interval '1 second' AS stamp
FROM generate_series(1, :history_rows) AS s(n);

INSERT INTO harness.app_session (id, owner, workspace, open_request, model, capabilities, latest)
SELECT session, 'ea000000-0000-0000-0000-000000000001', 'ea000000-0000-0000-0000-000000000002',
       session::text, 'synthetic-history', 0, 3
FROM bench_history;
INSERT INTO harness.app_v2_session (session, owner, workspace, summary_revision, created_at, updated_at)
SELECT session, 'ea000000-0000-0000-0000-000000000001', 'ea000000-0000-0000-0000-000000000002',
       0, stamp, stamp
FROM bench_history;
INSERT INTO harness.run (id, revision, node, input, status, budget, free) OVERRIDING SYSTEM VALUE
SELECT h.execution, a.revision, e.to_node,
       jsonb_build_object('session', h.session, 'request', h.request, 'model', 'synthetic-history'), 'done', 0, 0
FROM bench_history h CROSS JOIN harness.definition_alias a
JOIN harness.edge e ON e.revision = a.revision AND e.kind = 'finish' AND e.command = 'complete'
WHERE a.name = 'harness.application';
INSERT INTO harness.app_execution (id, session, prompt_request, prompt, item_count, context_bytes,
    state, epoch, v2, credential_id, v2_owner, v2_workspace)
SELECT execution, session, request::text, 'Synthetic historical prompt', 1, 2 + octet_length(item::text),
       'completed', 1, true, 'ea000000-0000-0000-0000-000000000003',
       'ea000000-0000-0000-0000-000000000001', 'ea000000-0000-0000-0000-000000000002'
FROM bench_history CROSS JOIN (VALUES (jsonb_build_object('type', 'message', 'role', 'user', 'content',
    jsonb_build_array(jsonb_build_object('type', 'input_text', 'text', 'Synthetic historical prompt'))))) AS p(item);
INSERT INTO harness.app_context_item (execution, ordinal, epoch, source, item, byte_len)
SELECT execution, 1, 0, 'prompt', item, octet_length(item::text)
FROM bench_history CROSS JOIN (VALUES (jsonb_build_object('type', 'message', 'role', 'user', 'content',
    jsonb_build_array(jsonb_build_object('type', 'input_text', 'text', 'Synthetic historical prompt'))))) AS p(item);

-- EXTERNAL storage preserves the 256 KiB logical payload without compression.
INSERT INTO harness.app_event (session, sequence, execution, kind, created_at, event_text, display_text, epoch, phase)
SELECT h.session, e.sequence, h.execution, e.kind, h.stamp, e.event_text, e.display_text, e.epoch, e.phase
FROM bench_history h CROSS JOIN LATERAL (VALUES
    (1, 'user', 'Synthetic historical prompt', NULL, NULL, NULL),
    (2, 'assistant_message', NULL, repeat(md5(h.session::text), 8192), 1, NULL),
    (3, 'status', '', NULL, NULL, 6)
) AS e(sequence, kind, event_text, display_text, epoch, phase)
ORDER BY h.n, e.sequence;
COMMIT;
ANALYZE;
CHECKPOINT;
SELECT count(*), sum(octet_length(display_text)), pg_total_relation_size('harness.app_event')
FROM harness.app_event WHERE kind = 'assistant_message';
