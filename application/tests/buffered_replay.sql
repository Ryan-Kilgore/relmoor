-- Two completed sessions with independently addressable replay streams.
BEGIN;
CREATE TEMP TABLE replay_seed ON COMMIT DROP AS
SELECT n, session,
       gen_random_uuid() AS request,
       nextval(pg_get_serial_sequence('harness.run', 'id')) AS execution,
       timestamptz '2025-01-01 00:00:00+00' + n * interval '1 second' AS stamp
FROM (VALUES (1, '41000000-0000-0000-0000-000000000001'::uuid),
             (2, '41000000-0000-0000-0000-000000000002'::uuid)) AS s(n, session);

INSERT INTO harness.app_session (id, owner, workspace, open_request, model, capabilities, latest)
SELECT session, '01010101-0101-0101-0101-010101010101', '02020202-0202-0202-0202-020202020202',
       session::text, 'replay-fixture', 0, 3
FROM replay_seed;
INSERT INTO harness.app_v2_session (session, owner, workspace, summary_revision, created_at, updated_at)
SELECT session, '01010101-0101-0101-0101-010101010101', '02020202-0202-0202-0202-020202020202',
       0, stamp, stamp
FROM replay_seed;
INSERT INTO harness.run (id, revision, node, input, status, budget, free) OVERRIDING SYSTEM VALUE
SELECT h.execution, a.revision, e.to_node,
       jsonb_build_object('session', h.session, 'request', h.request, 'model', 'replay-fixture'), 'done', 0, 0
FROM replay_seed h CROSS JOIN harness.definition_alias a
JOIN harness.edge e ON e.revision = a.revision AND e.kind = 'finish' AND e.command = 'complete'
WHERE a.name = 'harness.application';
INSERT INTO harness.app_execution (id, session, prompt_request, prompt, item_count, context_bytes,
    state, epoch, v2, credential_id, v2_owner, v2_workspace)
SELECT execution, session, request::text, 'Replay fixture', 1, 2 + octet_length(item::text),
       'completed', 1, true, '03030303-0303-0303-0303-030303030303',
       '01010101-0101-0101-0101-010101010101', '02020202-0202-0202-0202-020202020202'
FROM replay_seed CROSS JOIN (VALUES (jsonb_build_object('type', 'message', 'role', 'user', 'content',
    jsonb_build_array(jsonb_build_object('type', 'input_text', 'text', 'Replay fixture'))))) AS p(item);
INSERT INTO harness.app_context_item (execution, ordinal, epoch, source, item, byte_len)
SELECT execution, 1, 0, 'prompt', item, octet_length(item::text)
FROM replay_seed CROSS JOIN (VALUES (jsonb_build_object('type', 'message', 'role', 'user', 'content',
    jsonb_build_array(jsonb_build_object('type', 'input_text', 'text', 'Replay fixture'))))) AS p(item);

-- EXTERNAL storage preserves the 256 KiB logical payload without compression.
INSERT INTO harness.app_event (session, sequence, execution, kind, created_at, event_text, display_text, epoch, phase)
SELECT h.session, e.sequence, h.execution, e.kind, h.stamp, e.event_text, e.display_text, e.epoch, e.phase
FROM replay_seed h CROSS JOIN LATERAL (VALUES
    (1, 'user', 'Replay fixture', NULL, NULL, NULL),
    (2, 'assistant_message', NULL, repeat(md5(h.session::text), 8192), 1, NULL),
    (3, 'status', '', NULL, NULL, 6)
) AS e(sequence, kind, event_text, display_text, epoch, phase)
ORDER BY h.n, e.sequence;
COMMIT;
