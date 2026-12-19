"""Lifecycle and shutdown verification for fixture-owned PostgreSQL profiles."""
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
LOCAL = ROOT / '.local/application'
PG = Path(os.environ.get('HARNESS_PG_BIN', ROOT / '.local/postgres/postgresql-19.0/bin'))
CLUSTER = ROOT / 'scripts/application/cluster.sh'


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def wait_until(action, timeout=15):
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        if result := action():
            return result
        time.sleep(.02)
    raise TimeoutError('timed out waiting for runtime condition')


def process_identity(pid):
    try:
        rest = (Path('/proc') / str(pid) / 'stat').read_text().rsplit(')', 1)[1].split()
        return (pid, rest[19]) if rest[0] != 'Z' else None
    except (FileNotFoundError, ProcessLookupError):
        return None


def loaded(pid):
    libraries = set()
    for line in (Path('/proc') / str(pid) / 'maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) != 6:
            continue
        name = Path(parts[5]).name
        if name == 'harness.so' or name.startswith(('libcrypto.so', 'libssl.so', 'libcurl.so',
                                                   'libngtcp2', 'liburing', 'libmsquic')):
            libraries.add((name, parts[3], int(parts[4])))
    return sorted(libraries)


class Cluster:
    def __init__(self, assets, state, env):
        require(re.fullmatch(r'runtime-[a-z0-9_]{8}', state.name) and state.parent in (LOCAL / 'profiles', LOCAL.parent / 't')
                and not state.exists() and not state.is_symlink() and state.parent.resolve() == state.parent,
                'fixture profile is not an exact fresh owned path')
        self.assets, self.state, self.env = assets, state, env
        self.data = state / 'pgdata'
        self.pidfile = self.data / 'postmaster.pid'
        self.postmasters = set()

    def observe(self):
        try:
            lines = self.pidfile.read_text().splitlines()
        except FileNotFoundError:
            return
        require(len(lines) > 1 and Path(lines[1]) == self.data,
                'fixture postmaster marker has a different data directory')
        if identity := process_identity(int(lines[0])):
            self.postmasters.add(identity)

    def start(self):
        self._start()
        self.observe()

    def _start(self):
        sp.run([CLUSTER, 'start'], env=self.env, check=True, timeout=45)

    def restart(self, **settings):
        old = int(self.pidfile.read_text().splitlines()[0])
        self._restart(settings)
        self.observe()
        new = int(self.pidfile.read_text().splitlines()[0])
        require(old != new, 'cluster restart did not replace the postmaster PID')
        print(f'CUT: postmaster pid {old} -> {new}', flush=True)

    def _restart(self, settings):
        sp.run([CLUSTER, 'restart'], env=dict(self.env, **settings), check=True, timeout=45)

    def stop(self):
        try:
            require(not self.state.is_symlink() and not self.data.is_symlink(), 'fixture profile path became a symlink')
            self.observe()
            if self.pidfile.exists():
                try:
                    sp.run([CLUSTER, 'stop'], env=dict(self.env, PGCTLTIMEOUT='8'), check=True, timeout=10)
                except (sp.CalledProcessError, sp.TimeoutExpired):
                    if self.pidfile.exists():
                        print('Fixture fast stop failed; stopping its owned postmaster immediately.', file=sys.stderr)
                        sp.run([PG / 'pg_ctl', '-D', self.data, '-m', 'immediate', '-w', '-t', '8', 'stop'],
                               env=self.env, check=True, timeout=10)
            # pg_ctl can observe the unlinked marker before the process exits.
            wait_until(lambda: not self.pidfile.exists() and
                       not any(process_identity(pid) == (pid, started) for pid, started in self.postmasters), timeout=5)
            if os.environ.get('RELMOOR_KEEP_FIXTURE_PROFILE') == '1':
                print(f'KEPT: fixture profile {self.state}', flush=True)
            elif self.state.exists():
                shutil.rmtree(self.state)
        except Exception:
            print(f'FAIL: will not remove fixture profile {self.state}', file=sys.stderr)
            raise
