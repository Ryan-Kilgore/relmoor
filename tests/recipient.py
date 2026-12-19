"""Deterministic external recipient for acceptance tests; no PostgreSQL access."""
import json
from pathlib import Path
import sqlite3
import sys

PROTOCOL = 'harness-test/v1'
CAPABILITIES = {'fenced', 'idempotent', 'readback', 'quiescence', 'cancellation', 'attribution'}
SCHEMA = '''
CREATE TABLE IF NOT EXISTS target (
    recipient TEXT NOT NULL, key TEXT NOT NULL, operation INTEGER NOT NULL,
    capabilities TEXT NOT NULL, fence INTEGER NOT NULL DEFAULT 0,
    closed INTEGER NOT NULL DEFAULT 0, PRIMARY KEY (recipient, key)
) STRICT;
CREATE TABLE IF NOT EXISTS attempt (
    attempt INTEGER PRIMARY KEY, recipient TEXT NOT NULL, key TEXT NOT NULL,
    generation INTEGER NOT NULL, payload TEXT NOT NULL, pending INTEGER NOT NULL DEFAULT 1,
    FOREIGN KEY (recipient, key) REFERENCES target (recipient, key)
) STRICT;
CREATE TABLE IF NOT EXISTS effect (
    sequence INTEGER PRIMARY KEY, attempt INTEGER NOT NULL UNIQUE REFERENCES attempt (attempt)
) STRICT;
CREATE TABLE IF NOT EXISTS stats (calls INTEGER NOT NULL) STRICT;
INSERT INTO stats SELECT 0 WHERE NOT EXISTS (SELECT 1 FROM stats);
'''


class ProtocolError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise ProtocolError(message)


def evidence(kind, value=None, first=None, fence=False, drained=False):
    return dict(kind=kind, value=value, firstAttempt=first, fence=fence, drained=drained)


class Recipient:
    def __init__(self, path):
        self.db = sqlite3.connect(path)
        self.db.row_factory = sqlite3.Row
        self.db.execute('PRAGMA foreign_keys = ON')
        self.db.execute('PRAGMA synchronous = FULL')
        self.db.executescript(SCHEMA)

    def target(self, recipient, key):
        row = self.db.execute('SELECT * FROM target WHERE recipient=? AND key=?', (recipient, key)).fetchone()
        require(row is not None, 'unknown recipient/key')
        return row, json.loads(row['capabilities'])

    def pending(self, attempt):
        row = self.db.execute('SELECT * FROM attempt WHERE attempt=? AND pending=1', (attempt,)).fetchone()
        require(row is not None, 'attempt not pending')
        return row

    def first(self, recipient, key):
        return self.db.execute('''SELECT a.attempt, a.payload FROM effect e JOIN attempt a USING (attempt)
                                  WHERE a.recipient=? AND a.key=? ORDER BY e.sequence LIMIT 1''',
                               (recipient, key)).fetchone()

    def offer(self, dispatch, capabilities):
        require(set(capabilities) == CAPABILITIES and all(type(x) is bool for x in capabilities.values()),
                'invalid capability set')
        recipient, key = dispatch['recipient'], dispatch['key']
        caps = json.dumps(capabilities, sort_keys=True)
        self.db.execute('INSERT INTO target (recipient,key,operation,capabilities) VALUES (?,?,?,?) '
                        'ON CONFLICT (recipient,key) DO NOTHING', (recipient, key, dispatch['operation'], caps))
        target, _ = self.target(recipient, key)
        require(not target['closed'] and target['operation'] == dispatch['operation'] and target['capabilities'] == caps,
                'target closed or conflicting logical identity')
        require(self.db.execute('SELECT 1 FROM attempt WHERE attempt=?', (dispatch['attempt'],)).fetchone() is None,
                'attempt already offered')
        self.db.execute('INSERT INTO attempt (attempt,recipient,key,generation,payload) VALUES (?,?,?,?,?)',
                        (dispatch['attempt'], recipient, key, dispatch['generation'], json.dumps(dispatch['payload'])))
        return dict(pending=True)

    def deliver(self, attempt, loseReceipt=False):
        row = self.pending(attempt)
        recipient, key = row['recipient'], row['key']
        target, caps = self.target(recipient, key)
        first = self.first(recipient, key)
        if caps['fenced'] and row['generation'] < target['fence']:
            result = evidence('rejected', fence=True)
        elif caps['idempotent'] and first is not None:
            result = evidence('deduplicated', json.loads(first['payload']),
                              first['attempt'] if caps['attribution'] else None)
        else:
            self.db.execute('INSERT INTO effect (attempt) VALUES (?)', (attempt,))
            first_attempt = attempt if first is None else first['attempt']
            result = evidence('applied', json.loads(row['payload']), first_attempt if caps['attribution'] else None)
        self.db.execute('UPDATE attempt SET pending=0 WHERE attempt=?', (attempt,))
        return dict(lost=loseReceipt, evidence=None if loseReceipt else result)

    def fence(self, recipient, key, generation):
        _, caps = self.target(recipient, key)
        if caps['fenced']:
            self.db.execute('UPDATE target SET fence=max(fence,?) WHERE recipient=? AND key=?',
                            (generation, recipient, key))
        return dict(installed=caps['fenced'])

    def readback(self, recipient, key):
        _, caps = self.target(recipient, key)
        if not caps['readback']:
            return dict(evidence=None)
        first = self.first(recipient, key)
        return dict(evidence=evidence('readbackAbsent') if first is None else evidence(
            'readbackPresent', json.loads(first['payload']), first['attempt'] if caps['attribution'] else None))

    def join(self, recipient, key, generation):
        target, caps = self.target(recipient, key)
        pending = self.db.execute('SELECT 1 FROM attempt WHERE recipient=? AND key=? AND pending=1',
                                  (recipient, key)).fetchone()
        if not caps['quiescence'] or not caps['fenced'] or target['fence'] <= generation or pending:
            return dict(evidence=None)
        self.db.execute('UPDATE target SET closed=1 WHERE recipient=? AND key=?', (recipient, key))
        first = self.first(recipient, key)
        out = evidence('joinedNotCommitted', fence=True, drained=True) if first is None else evidence(
            'joinedCommitted', json.loads(first['payload']), first['attempt'] if caps['attribution'] else None,
            fence=True, drained=True)
        return dict(evidence=out)

    def cancel(self, attempt):
        row = self.pending(attempt)
        _, caps = self.target(row['recipient'], row['key'])
        if caps['cancellation']:
            self.db.execute('UPDATE attempt SET pending=0 WHERE attempt=?', (attempt,))
        return dict(canceled=caps['cancellation'])

    def inspect(self):
        effects = self.db.execute('''SELECT t.operation,a.attempt,a.recipient,a.key FROM effect e
             JOIN attempt a USING (attempt) JOIN target t USING (recipient,key) ORDER BY e.sequence''')
        pending = self.db.execute('''SELECT t.operation,a.attempt,a.recipient,a.key,a.generation FROM attempt a
             JOIN target t USING (recipient,key) WHERE a.pending=1 ORDER BY a.attempt''')
        return dict(calls=self.db.execute('SELECT calls FROM stats').fetchone()[0],
                    effects=[dict(r) for r in effects], pending=[dict(r) for r in pending])

    def call(self, op, fields):
        require(op in {'offer', 'deliver', 'fence', 'readback', 'join', 'cancel', 'inspect'}, 'unknown recipient op')
        with self.db:
            if op != 'inspect':
                self.db.execute('UPDATE stats SET calls=calls+1')
            return getattr(self, op)(**fields)


def main(path):
    fixture = Recipient(path)
    try:
        for line in sys.stdin:
            ident = None
            try:
                req = json.loads(line)
                require(isinstance(req, dict), 'request not an object')
                ident = req.pop('id', None)
                require(req.pop('protocol', None) == PROTOCOL and type(ident) is int, 'invalid envelope')
                op = req.pop('op')
                result = dict(ok=True, result=fixture.call(op, req))
            except (ProtocolError, ValueError, KeyError, TypeError) as exc:
                result = dict(ok=False, error=dict(kind='protocol', message=str(exc)))
            print(json.dumps(dict(protocol=PROTOCOL, id=ident, **result)), flush=True)
    finally:
        fixture.db.close()


if __name__ == '__main__':
    main(Path(sys.argv[1]))
