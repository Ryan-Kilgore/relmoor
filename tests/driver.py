"""JSONL bridge to real PostgreSQL sessions for the harness acceptance suite."""

import argparse
import ctypes
import json
import os
import sys


PROTOCOL = 'harness-test/v1'
METHODS = frozenset({
    'access', 'publish', 'admit', 'step', 'view_run', 'claim', 'dispatch',
    'revoke', 'settle', 'record_evidence', 'report', 'reserve', 'refund',
    'inspect', 'replay', 'mail_open', 'mail', 'mail_view',
})
ROLES = frozenset({'admin', 'ctl', 'work_a', 'work_b', 'audit', 'receipt', 'outsider'})
TRANSACTIONS = {'begin': b'BEGIN', 'commit': b'COMMIT', 'rollback': b'ROLLBACK'}
TRANSACTION_STATES = ('idle', 'active', 'inTransaction', 'failed', 'unknown')
CONNECTION_OK = 0
PGRES_COMMAND_OK = 1
PGRES_TUPLES_OK = 2


class ProtocolError(Exception):
    pass


class InfrastructureError(Exception):
    pass


class SqlError(Exception):
    def __init__(self, sqlstate, message):
        super().__init__(message)
        self.sqlstate = sqlstate


class JsonNumber:
    """Retain numeric tokens without rounding arbitrary PostgreSQL JSONB numbers."""

    def __init__(self, text):
        self.text = text


class JsonInteger(JsonNumber):
    pass


def reject_constant(token):
    raise ValueError(f'{token} is not a JSON number')


def decode_json(raw):
    return json.loads(raw.decode('utf-8'), parse_int=JsonInteger,
                      parse_float=JsonNumber, parse_constant=reject_constant)


def encode_json(value):
    parts = []

    def append(item):
        if isinstance(item, JsonNumber):
            parts.append(item.text)
        elif isinstance(item, dict):
            parts.append('{')
            for i, (key, val) in enumerate(item.items()):
                if i:
                    parts.append(',')
                parts.extend((json.dumps(key), ':'))
                append(val)
            parts.append('}')
        elif isinstance(item, list):
            parts.append('[')
            for i, val in enumerate(item):
                if i:
                    parts.append(',')
                append(val)
            parts.append(']')
        else:
            parts.append(json.dumps(item, allow_nan=False))

    append(value)
    return ''.join(parts)


class Libpq:
    def __init__(self, path):
        try:
            self.lib = ctypes.CDLL(os.path.abspath(path))
        except OSError as exc:
            raise InfrastructureError(f'cannot load libpq: {exc}') from exc
        p, s, i = ctypes.c_void_p, ctypes.c_char_p, ctypes.c_int
        strings = ctypes.POINTER(s)
        uints = ctypes.POINTER(ctypes.c_uint)
        ints = ctypes.POINTER(i)
        params = [p, s, i, uints, strings, ints, ints, i]
        signatures = {
            'PQconnectdbParams': (p, [strings, strings, i]),
            'PQstatus': (i, [p]),
            'PQerrorMessage': (s, [p]),
            'PQfinish': (None, [p]),
            'PQbackendPID': (i, [p]),
            'PQtransactionStatus': (i, [p]),
            'PQexec': (p, [p, s]),
            'PQexecParams': (p, params),
            'PQsendQueryParams': (i, params),
            'PQgetResult': (p, [p]),
            'PQresultStatus': (i, [p]),
            'PQresultErrorField': (s, [p, i]),
            'PQresultErrorMessage': (s, [p]),
            'PQntuples': (i, [p]),
            'PQnfields': (i, [p]),
            'PQfname': (s, [p, i]),
            'PQgetisnull': (i, [p, i, i]),
            # Keep the borrowed pointer, not a NUL-terminated ctypes copy.
            'PQgetvalue': (p, [p, i, i]),
            'PQgetlength': (i, [p, i, i]),
            'PQcmdStatus': (s, [p]),
            'PQclear': (None, [p]),
        }
        try:
            for name, (result, args) in signatures.items():
                function = getattr(self.lib, name)
                function.restype = result
                function.argtypes = args
        except AttributeError as exc:
            raise InfrastructureError(f'incompatible libpq: {exc}') from exc

    def connection_error(self, conn, context):
        message = self.lib.PQerrorMessage(conn).decode('utf-8', 'replace').strip()
        return InfrastructureError(f'{context}: {message}')

    def connect(self, socket, port, role):
        keys = (ctypes.c_char_p * 6)(b'host', b'port', b'user', b'dbname', b'client_encoding', None)
        values = (ctypes.c_char_p * 6)(socket, port, role.encode('ascii'), b'postgres', b'UTF8', None)
        conn = self.lib.PQconnectdbParams(keys, values, 0)
        if not conn:
            raise InfrastructureError('PQconnectdbParams returned null')
        try:
            if self.lib.PQstatus(conn) != CONNECTION_OK:
                raise self.connection_error(conn, 'connection failed')
            pid = self.lib.PQbackendPID(conn)
            if pid <= 0:
                raise InfrastructureError('connected session has no backend PID')
            return conn, pid
        except InfrastructureError:
            self.lib.PQfinish(conn)
            raise

    def cell(self, result, row, col):
        if self.lib.PQgetisnull(result, row, col):
            return None
        return ctypes.string_at(self.lib.PQgetvalue(result, row, col),
                                self.lib.PQgetlength(result, row, col))

    def result(self, conn, result, mode):
        if not result:
            raise self.connection_error(conn, 'libpq returned no result')
        try:
            status = self.lib.PQresultStatus(result)
            if status not in (PGRES_COMMAND_OK, PGRES_TUPLES_OK):
                state = self.lib.PQresultErrorField(result, ord('C'))
                if state:
                    message = self.lib.PQresultErrorMessage(result).decode('utf-8', 'replace').strip()
                    raise SqlError(state.decode('ascii'), message)
                raise self.connection_error(conn, f'unsupported or failed libpq result (status {status})')
            if self.lib.PQstatus(conn) != CONNECTION_OK:
                raise self.connection_error(conn, 'connection lost during execution')
            if mode == 'tag':
                if status != PGRES_COMMAND_OK:
                    raise InfrastructureError('transaction command returned tuples')
                return {'tag': self.lib.PQcmdStatus(result).decode('utf-8')}
            nrows = self.lib.PQntuples(result)
            ncols = self.lib.PQnfields(result)
            if mode == 'call':
                if status != PGRES_TUPLES_OK or (nrows, ncols) != (1, 1):
                    raise InfrastructureError('harness call did not return one JSON value')
                raw = self.cell(result, 0, 0)
                if raw is None:
                    raise InfrastructureError('harness call returned SQL NULL')
                try:
                    return decode_json(raw)
                except (ValueError, RecursionError) as exc:
                    raise InfrastructureError(f'invalid JSON from harness: {exc}') from exc
            columns = [self.lib.PQfname(result, col).decode('utf-8') for col in range(ncols)]
            rows = []
            for row in range(nrows):
                cells = (self.cell(result, row, col) for col in range(ncols))
                rows.append([None if cell is None else cell.decode('utf-8') for cell in cells])
            return {'columns': columns, 'rows': rows, 'tag': self.lib.PQcmdStatus(result).decode('utf-8')}
        finally:
            self.lib.PQclear(result)

    def execute(self, conn, statement, mode):
        return self.result(conn, self.lib.PQexec(conn, statement), mode)

    def call(self, conn, method, args, asynchronous=False):
        query = f'SELECT harness.{method}($1::jsonb)'.encode('ascii')
        values = (ctypes.c_char_p * 1)(encode_json(args).encode('ascii'))
        params = (conn, query, 1, None, values, None, None, 0)
        if asynchronous:
            if self.lib.PQsendQueryParams(*params) != 1:
                raise self.connection_error(conn, 'PQsendQueryParams failed')
            return None
        return self.result(conn, self.lib.PQexecParams(*params), 'call')

    def complete(self, conn):
        # Consume libpq's completion marker before another command can run.
        extra = self.lib.PQgetResult(conn)
        if extra:
            self.lib.PQclear(extra)
            raise InfrastructureError('pending query produced multiple results')

    def collect(self, conn):
        try:
            value = self.result(conn, self.lib.PQgetResult(conn), 'call')
        except SqlError:
            self.complete(conn)
            raise
        self.complete(conn)
        if self.lib.PQstatus(conn) != CONNECTION_OK:
            raise self.connection_error(conn, 'connection lost during collection')
        return value


class Session:
    def __init__(self, conn):
        self.conn = conn
        self.job = None


def required_text(request, field):
    value = request.get(field)
    if not isinstance(value, str) or not value or '\0' in value:
        raise ProtocolError(f'{field} must be a nonempty string without NUL')
    return value


class Driver:
    def __init__(self, pq, socket, port):
        self.pq, self.socket, self.port = pq, socket, port
        self.sessions = {}
        self.jobs = {}

    def handle(self, request):
        op = required_text(request, 'op')
        if op == 'collect':
            job = required_text(request, 'job')
            session = self.jobs.pop(job, None)
            if session is None:
                raise ProtocolError('unknown job')
            session.job = None
            return self.pq.collect(session.conn)

        name = required_text(request, 'session')
        if op == 'connect':
            role = required_text(request, 'role')
            if name in self.sessions:
                raise ProtocolError('session already exists')
            if role not in ROLES:
                raise ProtocolError('unsupported login role')
            conn, pid = self.pq.connect(self.socket, self.port, role)
            self.sessions[name] = Session(conn)
            return {'pid': pid}

        session = self.sessions.get(name)
        if session is None:
            raise ProtocolError('unknown session')
        conn = session.conn
        if op == 'disconnect':
            if session.job is not None:
                del self.jobs[session.job]
            del self.sessions[name]
            # Never try SQL or drain a pending result; the backend may be dead.
            self.pq.lib.PQfinish(conn)
            return None
        if op == 'status':
            state = self.pq.lib.PQtransactionStatus(conn)
            if not 0 <= state < len(TRANSACTION_STATES):
                raise InfrastructureError('invalid libpq transaction status')
            return {'transaction': TRANSACTION_STATES[state]}
        if session.job is not None:
            raise ProtocolError('session has a pending job')
        if op in TRANSACTIONS:
            return self.pq.execute(conn, TRANSACTIONS[op], 'tag')
        if op == 'sql':
            statement = required_text(request, 'statement')
            try:
                statement = statement.encode('utf-8')
            except UnicodeEncodeError as exc:
                raise ProtocolError('statement is not valid Unicode text') from exc
            return self.pq.execute(conn, statement, 'sql')
        if op not in ('call', 'queue'):
            raise ProtocolError('unsupported operation')
        method = required_text(request, 'method')
        if method not in METHODS:
            raise ProtocolError('unsupported method')
        args = request.get('args')
        if not isinstance(args, dict):
            raise ProtocolError('args must be an object')
        if op == 'call':
            return self.pq.call(conn, method, args)
        job = required_text(request, 'job')
        if job in self.jobs:
            raise ProtocolError('job already exists')
        self.pq.call(conn, method, args, asynchronous=True)
        session.job = job
        self.jobs[job] = session
        return {'job': job}

    def close(self):
        for session in self.sessions.values():
            self.pq.lib.PQfinish(session.conn)
        self.sessions.clear()
        self.jobs.clear()


def serve(driver):
    seen = set()
    for line in sys.stdin.buffer:
        ident = None
        try:
            try:
                request = decode_json(line)
            except (ValueError, RecursionError) as exc:
                raise ProtocolError(f'invalid JSON: {exc}') from exc
            if not isinstance(request, dict):
                raise ProtocolError('request must be an object')
            candidate = request.get('id')
            if not isinstance(candidate, JsonInteger):
                raise ProtocolError('id must be an integer')
            ident = candidate
            key = '0' if ident.text == '-0' else ident.text
            if key in seen:
                raise ProtocolError('duplicate id')
            seen.add(key)
            if request.get('protocol') != PROTOCOL:
                raise ProtocolError('unsupported protocol')
            response = {'ok': True, 'result': driver.handle(request)}
        except ProtocolError as exc:
            response = {'ok': False, 'error': {'kind': 'protocol', 'message': str(exc)}}
        except SqlError as exc:
            response = {'ok': False, 'error': {'kind': 'sql', 'sqlstate': exc.sqlstate, 'message': str(exc)}}
        print(encode_json({'protocol': PROTOCOL, 'id': ident, **response}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--libpq', required=True)
    parser.add_argument('--socket', required=True)
    parser.add_argument('--port', required=True, type=int)
    options = parser.parse_args()
    if not options.socket.startswith('/') or ',' in options.socket or '\0' in options.socket:
        parser.error('--socket must name a single absolute Unix socket directory')
    if not 1 <= options.port <= 65535:
        parser.error('--port must be between 1 and 65535')
    # libpq defaults such as PGHOSTADDR and PGOPTIONS must not redirect the
    # socket connection or change the authority/behavior of a fixture login.
    for name in tuple(os.environ):
        if name.startswith('PG'):
            del os.environ[name]
    driver = Driver(Libpq(options.libpq), os.fsencode(options.socket), str(options.port).encode('ascii'))
    try:
        serve(driver)
    finally:
        driver.close()


if __name__ == '__main__':
    try:
        main()
    except (InfrastructureError, OSError, UnicodeError) as exc:
        print(f'driver infrastructure error: {exc}', file=sys.stderr, flush=True)
        sys.exit(1)
