#!/usr/bin/env python3
"""Verify measured native streaming delivery against durable event rows.

Run after the client has drained and written its metadata CSV. This read-only
PostgreSQL audit checks exact contiguous cursor ranges, acknowledged/latest
bounds, durable model-event counts and UTF-8 byte counts, and SHA-256 of each
session's delivered bytes. Requires psycopg2. Usage: bench_stream_audit.py DSN
METADATA.csv. No SQL or Python runs in the client's timed loop.
"""
import csv
import hashlib
import json
import sys


def audit(dsn, path):
    import psycopg2
    with open(path, newline='', encoding='utf-8') as f:
        rows = list(csv.DictReader(f))
    if not rows or len({r['session_id'] for r in rows}) != len(rows):
        raise ValueError('metadata must contain distinct sessions')
    total_bytes = total_events = 0
    with psycopg2.connect(dsn) as conn:
        conn.set_session(readonly=True, isolation_level='REPEATABLE READ')
        for index, row in enumerate(rows):
            session = row['session_id']
            start, latest = int(row['after_sequence']), int(row['latest_sequence'])
            if start < 0 or latest <= start:
                raise ValueError(f'{session}: invalid cursor bounds')
            with conn.cursor() as query:
                query.execute('SELECT latest, acknowledged FROM harness.app_session WHERE id = %s', (session,))
                durable = query.fetchone()
            if durable != (latest, latest):
                raise ValueError(f'{session}: durable latest/acknowledged cursor mismatch: {durable}')
            digest = hashlib.sha256()
            cursor = start
            events = size = 0
            with conn.cursor(name=f'bench_stream_audit_{index}') as query:
                query.itersize = 128
                query.execute("""
                    SELECT sequence, kind, coalesce(display_text,
                        harness._app_v2_context_display(execution,epoch,display_start,display_count,display_bytes))
                    FROM harness.app_event
                    WHERE session = %s AND sequence > %s AND sequence <= %s ORDER BY sequence
                    """,
                              (session, start, latest))
                for seq, kind, text in query:
                    if seq != cursor + 1:
                        raise ValueError(f'{session}: durable cursor gap after {cursor}')
                    cursor = seq
                    if kind == 'assistant_message':
                        if text is None:
                            raise ValueError(f'{session}: durable AssistantMessage lacks display text')
                        data = text.encode('utf-8')
                        digest.update(data)
                        size += len(data)
                        events += 1
            if (cursor != latest or events != int(row['model_events']) or size != int(row['model_bytes']) or
                    digest.hexdigest() != row['sha256'].lower()):
                raise ValueError(f'{session}: durable model rows or delivered SHA-256 differ')
            total_bytes += size
            total_events += events
    return {'status': 'passed', 'verified_sessions': len(rows),
            'model_events': total_events, 'model_bytes': total_bytes}


def main():
    if len(sys.argv) != 3:
        raise SystemExit('usage: bench_stream_audit.py DSN METADATA.csv')
    print(json.dumps(audit(sys.argv[1], sys.argv[2]), sort_keys=True))


if __name__ == '__main__':
    main()
