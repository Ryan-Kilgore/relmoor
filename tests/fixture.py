"""Disposable real PostgreSQL 19 cluster, test driver, and external recipient."""
from hashlib import file_digest
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / 'tests'
DEFAULT_PG_CONFIG = ROOT / '.local/postgres/postgresql-19.0/bin/pg_config'
ROLES = dict(ctl='controller', work_a='worker', work_b='worker', audit='auditor', receipt='recipient')
CONNECTIONS = ('admin', *ROLES, 'outsider')
PROTOCOL = 'harness-test/v1'
PYTHON = [sys.executable, '-I', '-B']


class SqlError(RuntimeError):
    def __init__(self, error):
        self.sqlstate = error['sqlstate']
        super().__init__(f"{self.sqlstate}: {error.get('message', '')}")


class MissingExtension(RuntimeError):
    pass


class Channel:
    def __init__(self, *cmd, env=None):
        self.proc = sp.Popen(cmd, cwd=ROOT, env=env, stdin=sp.PIPE, stdout=sp.PIPE,
                             text=True, encoding='utf-8')
        self.serial = 0

    def request(self, op, **fields):
        self.serial += 1
        request = dict(protocol=PROTOCOL, id=self.serial, op=op, **fields)
        self.proc.stdin.write(json.dumps(request, separators=(',', ':')) + '\n')
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            raise RuntimeError(f'{self.proc.args[3]} closed stdout: exit {self.proc.poll()}')
        response = json.loads(line)
        if response.get('protocol') != PROTOCOL or response.get('id') != self.serial:
            raise RuntimeError(f'wrong JSONL response envelope: {response!r}')
        if response.get('ok') is True:
            return response['result']
        error = response['error']
        if error.get('kind') == 'sql':
            raise SqlError(error)
        raise RuntimeError(f'test bridge rejected {request!r}: {error!r}')

    def close(self):
        self.proc.stdin.close()
        try:
            self.proc.wait(timeout=10)
        except sp.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()
        finally:
            self.proc.stdout.close()


class Fixture:
    def __init__(self, pg_config=DEFAULT_PG_CONFIG, build_dir=ROOT / 'build', keep=False, absent=False):
        self.pg_config = pg_config.resolve(strict=True)
        self.build_dir = build_dir.resolve()
        self.keep = keep
        self.absent = absent
        self.driver = self.simulator = None
        self.running = False
        self.roles = {}
        self.pids = {}
        self.port = 55432
        self.env = {k: v for k, v in os.environ.items() if not k.startswith('PG')}
        self.bindir = self.pg_path('--bindir')
        self.libpq = self.pg_path('--libdir') / 'libpq.so'
        if not self.command([self.pg_config, '--version']).startswith('PostgreSQL 19.'):
            raise RuntimeError('expected PostgreSQL 19 pg_config')
        tmp = ROOT / '.local/t'
        tmp.mkdir(exist_ok=True, parents=True)
        self.dir = Path(tempfile.mkdtemp(prefix='h-', dir=tmp))
        self.socket = self.dir / 'sock'
        self.data = self.dir / 'data'
        self.stage = self.dir / 'stage'
        self.library = self.stage / self.pg_path('--pkglibdir').relative_to('/')
        self.control = self.stage / self.pg_path('--sharedir').relative_to('/') / 'extension'
        self.log = self.dir / 'postgres.log'
        for d in (self.socket, self.library, self.control):
            d.mkdir(parents=True)

    def pg_path(self, option):
        path = Path(self.command([self.pg_config, option]).strip())
        if not path.is_absolute():
            raise RuntimeError(f'pg_config {option} did not report an absolute path')
        return path

    def command(self, cmd, **kwargs):
        result = sp.run(cmd, cwd=ROOT, env=kwargs.pop('env', self.env), text=True,
                        encoding='utf-8', stdout=sp.PIPE, stderr=sp.STDOUT, timeout=60, **kwargs)
        if result.returncode:
            raise RuntimeError(f'exit {result.returncode}: {shlex.join(map(str, cmd))}\n{result.stdout}')
        return result.stdout

    def postgres(self, tool, *args):
        return self.command([self.bindir / tool, *args])

    def start_server(self):
        flags = ['-k', str(self.socket), '-p', str(self.port), '-c', 'listen_addresses=',
                 '-c', 'unix_socket_permissions=0700', '-c', 'fsync=on', '-c', 'synchronous_commit=on',
                 '-c', f'extension_control_path={self.control.parent}',
                 '-c', f'dynamic_library_path={self.library}:$libdir']
        self.postgres('pg_ctl', '-D', self.data, '-l', self.log, '-o', shlex.join(flags), '-w', 'start')
        self.running = True

    def start_driver(self):
        self.driver = Channel(*PYTHON, TESTS / 'driver.py', '--libpq', self.libpq,
                              '--socket', self.socket, '--port', str(self.port), env=self.env)

    def start_recipient(self):
        self.simulator = Channel(*PYTHON, TESTS / 'recipient.py', self.dir / 'recipient.sqlite')

    def start_database(self):
        self.postgres('initdb', '-D', self.data, '-U', 'admin', '--auth=trust', '--encoding=UTF8', '--no-locale')
        self.start_server()
        self.start_driver()
        self.request('connect', session='admin', role='admin')

    def __enter__(self):
        try:
            if not self.absent and (self.build_dir / 'cmake_install.cmake').is_file():
                self.command(['cmake', '--install', self.build_dir], env=dict(self.env, DESTDIR=str(self.stage)))
            self.start_database()
            try:
                self.sql('admin', 'CREATE EXTENSION harness')
            except SqlError as exc:
                if exc.sqlstate != '0A000' or 'harness' not in str(exc) or 'not available' not in str(exc):
                    raise
                raise MissingExtension(f'CREATE EXTENSION harness rejected: {exc}') from exc
            for role in (*ROLES, 'outsider'):
                self.sql('admin', f'CREATE ROLE {role} LOGIN')
                self.request('connect', session=role, role=role)
                if role in ROLES:
                    self.call('admin', 'access', role=role, kind=ROLES[role])
            self.start_recipient()
            return self
        except BaseException:
            self.close()
            raise

    def __exit__(self, *_):
        self.close()

    def close(self):
        try:
            if self.driver is not None:
                self.driver.close()
            if self.simulator is not None:
                self.simulator.close()
        finally:
            if self.running or (self.data / 'postmaster.pid').exists():
                self.postgres('pg_ctl', '-D', self.data, '-m', 'immediate', '-w', 'stop')
                self.running = False
            if self.keep:
                print(f'fixture retained: {self.dir}', file=sys.stderr)
            else:
                shutil.rmtree(self.dir)

    def request(self, op, **fields):
        result = self.driver.request(op, **fields)
        if op == 'connect':
            name = fields['session']
            self.roles[name] = fields['role']
            self.pids[name] = result['pid']
        elif op == 'disconnect':
            name = fields['session']
            del self.roles[name], self.pids[name]
        return result

    def call(self, session, method, **args):
        return self.request('call', session=session, method=method, args=args)

    def sql(self, session, statement):
        return self.request('sql', session=session, statement=statement)

    def expect(self, sqlstate, session, method, **args):
        try:
            self.call(session, method, **args)
        except SqlError as exc:
            assert exc.sqlstate == sqlstate, (session, method, args, str(exc))
        else:
            raise AssertionError(f'{session}.{method} unexpectedly accepted; expected {sqlstate}')

    def recipient(self, op, **fields):
        return self.simulator.request(op, **fields)

    def kill(self, session):
        terminated = self.sql('admin', f'SELECT pg_terminate_backend({self.pids[session]}, 5000)')
        assert terminated['rows'] == [['t']], terminated
        role = self.roles[session]
        self.request('disconnect', session=session)
        self.request('connect', session=session, role=role)

    def restart(self):
        self.postgres('pg_ctl', '-D', self.data, '-m', 'immediate', '-w', 'stop')
        self.running = False
        self.driver.close()
        self.driver = None
        self.start_server()
        self.start_driver()
        for name, role in self.roles.copy().items():
            self.request('connect', session=name, role=role)

    def restart_recipient(self):
        self.simulator.close()
        self.start_recipient()

    def sql_file(self, session, path):
        path = Path(path)
        return self.postgres('psql', '-X', '-qAt', '-v', 'ON_ERROR_STOP=1', '-h', self.socket, '-p',
                             str(self.port), '-U', self.roles[session], '-d', 'postgres', '-f', path)

    def binary_digest(self):
        with (self.library / 'harness.so').open('rb') as f:
            return file_digest(f, 'sha256').hexdigest()
