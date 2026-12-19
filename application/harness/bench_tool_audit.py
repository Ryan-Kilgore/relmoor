#!/usr/bin/env python3
"""Audit native tool workload metadata against the durable Core3 ledger.

Run only after the measured workload has drained. Requires psycopg2 and a
privileged read-only connection. Usage: bench_tool_audit.py DSN METADATA.csv.
The audit streams chunk rows and recomputes the canonical chunk digest. It
fails on missing/extra chunks, mismatched proof or coordinates, and anything
other than one discharged committed settlement and one fenced/drained receipt.
"""
import csv
import hashlib
import json
import struct
import sys


def audit(dsn, path):
    import psycopg2
    expected = {}
    with open(path, newline='', encoding='utf-8') as f:
        for row in csv.DictReader(f):
            operation = int(row['operation_id'])
            if operation in expected or operation <= 0:
                raise ValueError(f'duplicate or invalid operation {operation}')
            expected[operation] = row
    if not expected:
        raise ValueError('metadata has no completed operations')
    query = """
        WITH selected AS MATERIALIZED (
          SELECT t.operation, t.execution, t.attempt, t.generation, s.id AS session_id,
                 encode(t.evidence_nonce, 'hex') AS nonce, t.joined_evidence,
                 o.report, o.obligation,
                 (SELECT count(*) FROM harness.history h WHERE h.operation=t.operation AND h.kind='settle') AS settlements,
                 (SELECT jsonb_agg(r.body ORDER BY r.id) FROM harness.receipt r WHERE r.operation=t.operation) AS receipts
          FROM harness.app_tool t
          JOIN harness.operation o ON o.id=t.operation
          JOIN harness.app_execution e ON e.id=t.execution
          JOIN harness.app_session s ON s.id=e.session
          WHERE t.operation = ANY(%s)
        )
        SELECT t.operation, t.execution, t.attempt, t.generation, t.session_id,
               t.nonce, t.joined_evidence, t.report, t.obligation, t.settlements, t.receipts,
               c.sequence, c.channel, c.data
        FROM selected t
        LEFT JOIN harness.app_tool_chunk c ON c.operation=t.operation
        ORDER BY t.operation, c.sequence
    """
    found = set()
    current = None
    digest = None
    chunks = total_bytes = 0

    def finish():
        if current is None:
            return
        operation, row, proof = current
        if chunks != int(row['chunk_count']) or total_bytes != int(row['chunk_bytes']):
            raise ValueError(f'operation {operation}: chunk count or byte length mismatch')
        observed = digest.hexdigest()
        if observed != row['chunk_sha256'].lower() or observed != proof.get('digest'):
            raise ValueError(f'operation {operation}: chunk digest mismatch')

    with psycopg2.connect(dsn) as conn:
        conn.set_session(readonly=True, isolation_level='REPEATABLE READ')
        with conn.cursor(name='bench_tool_audit') as cur:
            cur.itersize = 32
            cur.execute(query, (list(expected),))
            for item in cur:
                op, execution, attempt, generation, session, nonce, proof, report, obligation, settlements, receipts, seq, channel, data = item
                if current is None or current[0] != op:
                    finish()
                    row = expected[op]
                    if (op in found or execution != int(row['execution_id']) or attempt != int(row['attempt_id']) or
                        generation != int(row['generation']) or str(session) != row['session_id'] or
                        nonce != row['evidence_nonce'].lower()):
                        raise ValueError(f'operation {op}: authority coordinates mismatch')
                    if (report != 'committed' or obligation != 'discharged' or settlements != 1 or
                        not isinstance(proof, dict) or len(proof.get('signature', '')) != 128 or
                        not isinstance(receipts, list) or len(receipts) != 1 or
                        receipts[0].get('joinedProof') != proof or not receipts[0].get('fence') or
                        not receipts[0].get('drained')):
                        raise ValueError(f'operation {op}: durable settlement or joined proof mismatch')
                    found.add(op)
                    current = (op, row, proof)
                    digest = hashlib.sha256()
                    chunks = total_bytes = 0
                if seq is None or int(seq) != chunks + 1 or channel not in (1, 2) or data is None:
                    raise ValueError(f'operation {op}: missing or noncontiguous chunk')
                data = bytes(data)
                if len(data) != 16384:
                    raise ValueError(f'operation {op}: unexpected chunk size {len(data)}')
                digest.update(struct.pack('!III', seq, channel, len(data)))
                digest.update(data)
                chunks += 1
                total_bytes += len(data)
            finish()
    missing = set(expected) - found
    if missing:
        raise ValueError(f'{len(missing)} operations absent from durable ledger; first={min(missing)}')
    return {'verified_operations': len(found), 'status': 'passed'}


def main():
    if len(sys.argv) != 3:
        raise SystemExit('usage: bench_tool_audit.py DSN METADATA.csv')
    print(json.dumps(audit(sys.argv[1], sys.argv[2]), sort_keys=True))


if __name__ == '__main__':
    main()
