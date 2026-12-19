-- All user content stays in the private profile. This is administrative readback.
SELECT jsonb_build_object(
    'extension', (SELECT extversion FROM pg_extension WHERE extname = 'harness'),
    'session', e.session, 'execution', e.id, 'state', e.state,
    'inferences', COALESCE((SELECT jsonb_agg(jsonb_build_object(
        'epoch', i.epoch, 'state', i.state, 'provider_kind', i.provider_kind, 'model', i.model,
        'input_tokens', i.input_tokens, 'output_tokens', i.output_tokens,
        'cached_input_tokens', i.cached_input_tokens, 'reasoning_tokens', i.reasoning_tokens,
        'duration_ms', i.duration_ms) ORDER BY i.epoch)
        FROM harness.app_inference i WHERE i.execution = e.id), '[]'::jsonb),
    'tools', COALESCE((SELECT jsonb_agg(jsonb_build_object(
        'epoch', t.epoch, 'ordinal', t.ordinal, 'action', t.action, 'operation', t.operation,
        'attempt', t.attempt, 'generation', t.generation, 'received', t.received,
        'completion', t.completion IS NOT NULL, 'joined_evidence', t.joined_evidence IS NOT NULL,
        'report', o.report, 'obligation', o.obligation) ORDER BY t.epoch, t.ordinal)
        FROM harness.app_tool t LEFT JOIN harness.operation o ON (o.run, o.id) = (t.execution, t.operation)
        WHERE t.execution = e.id), '[]'::jsonb),
    'events', COALESCE((SELECT jsonb_agg(jsonb_build_object(
        'sequence', a.sequence, 'kind', a.kind, 'phase', a.phase, 'epoch', a.epoch,
        'operation', a.operation, 'outcome', a.outcome, 'exit_code', a.exit_code)
        ORDER BY a.sequence) FROM harness.app_event a WHERE (a.session, a.execution) = (e.session, e.id)), '[]'::jsonb)
)
FROM harness.app_execution e
WHERE e.session = :'session'::uuid AND e.id = :'execution'::bigint;
