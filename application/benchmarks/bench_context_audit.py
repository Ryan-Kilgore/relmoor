#!/usr/bin/env python3
"""Audit drained context-churn sessions and retained-memory bounds."""
import csv
import json
import sys
import uuid


def audit(dsn, path):
    import psycopg2
    sessions = {}
    with open(path, newline='', encoding='utf-8') as stream:
        for row in csv.DictReader(stream):
            session = str(uuid.UUID(row['session_id']))
            if session in sessions:
                raise ValueError(f'duplicate session {session}')
            sessions[session] = int(row['completed'])
    if not sessions:
        raise ValueError('metadata contains no sessions')
    with psycopg2.connect(dsn) as connection:
        connection.set_session(readonly=True, isolation_level='REPEATABLE READ')
        with connection.cursor() as cursor:
            cursor.execute('''
                SELECT s.id::text, count(DISTINCT e.id), count(DISTINCT m.execution),
                       bool_and(coalesce(items.exact, false)),
                       bool_and(NOT EXISTS (
                           SELECT FROM harness.app_event a
                           WHERE a.execution = e.id AND a.kind = 'assistant_message'
                             AND (a.display_text IS NOT NULL OR
                                  harness._app_v2_context_display(a.execution, a.epoch, a.display_start,
                                                                a.display_count, a.display_bytes) IS NULL)
                       ))
                FROM harness.app_session s
                LEFT JOIN harness.app_execution e ON e.session = s.id
                LEFT JOIN harness.app_session_memory m ON m.session = s.id AND m.execution = e.id
                LEFT JOIN LATERAL (
                    SELECT (count(*) = e.item_count AND max(i.ordinal) = e.item_count
                            AND sum(i.byte_len + 2) = e.context_bytes
                            AND bool_and(CASE WHEN i.source = 'tool' THEN
                                (i.item = t.output_ref || '{"type":"core3_tool_output_ref"}'::jsonb
                                 AND i.byte_len = t.rendered_bytes) IS TRUE
                                ELSE i.byte_len = octet_length(i.item::text) END)) AS exact
                    FROM harness.app_context_item i
                    LEFT JOIN harness.app_tool t ON i.source = 'tool' AND t.execution = i.execution
                        AND t.epoch = i.epoch AND t.operation = (i.item->>'operation_id')::bigint
                    WHERE i.execution = e.id
                ) items ON true
                WHERE s.id = ANY(%s::uuid[])
                GROUP BY s.id
            ''', (list(sessions),))
            observed = {row[0]: row[1:] for row in cursor}
    if set(observed) != set(sessions):
        raise ValueError('one or more sessions are absent from durable storage')
    no_longer_retained = 0
    for session, completed in sessions.items():
        executions, retained, exact, canonical = observed[session]
        if executions != completed or not exact or not canonical or not 0 < retained <= 8:
            raise ValueError(f'{session}: executions={executions}, completed={completed}, '
                             f'retained={retained}, context_exact={exact}, final_canonical={canonical}')
        no_longer_retained += executions - retained
    if no_longer_retained <= 0:
        raise ValueError('all completed turns remain in session memory')
    return {'status': 'passed', 'sessions': len(sessions), 'unretained_turns': no_longer_retained,
            'details': {session: {'executions': values[0], 'retained': values[1]}
                        for session, values in observed.items()}}


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: bench_context_audit.py DSN SESSION_CSV')
    print(json.dumps(audit(sys.argv[1], sys.argv[2]), sort_keys=True))
