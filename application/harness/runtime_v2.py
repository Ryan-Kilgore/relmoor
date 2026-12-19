"""Disposable packaged v2 cluster and private synthetic benchmark identities."""
import hashlib
import json
import os
import re
import socket
import subprocess
import tempfile
import uuid
from contextlib import contextmanager
from pathlib import Path

from runtime_cluster import Cluster, LOCAL, PG, require, wait_until
from sql_session import Session


OWNER = uuid.UUID(bytes=b'\x01' * 16)
WORKSPACE = uuid.UUID(bytes=b'\x02' * 16)
CREDENTIAL = uuid.UUID(bytes=b'\x03' * 16)


def coordinate(marker, index):
    return uuid.UUID(bytes=bytes([marker]) + b'\0' * 11 + index.to_bytes(4, 'big'))


def private_der(seed, index, observer=False):
    material = seed + (b'O' if observer else b'P') + index.to_bytes(4, 'big')
    return bytes.fromhex('302e020100300506032b657004220420') + hashlib.sha256(material).digest()


def public(der):
    spki = subprocess.check_output(['/usr/bin/openssl', 'pkey', '-inform', 'DER', '-pubout', '-outform', 'DER'],
                                   input=der, timeout=5)
    prefix = bytes.fromhex('302a300506032b6570032100')
    require(spki.startswith(prefix) and len(spki) == len(prefix) + 32, 'unexpected Ed25519 fixture public key')
    return spki[len(prefix):].hex()


class Fixture:
    def __init__(self, directory, cluster):
        self.directory, self.cluster = directory, cluster
        self.assets, self.state, self.env = cluster.assets, cluster.state, cluster.env
        self.private = self.state / 'private'
        self.evidence_key = directory / 'observer.pem'

    @property
    def port(self) -> str:
        return self.env['RELMOOR_PORT']

    def psql(self, sql):
        return subprocess.check_output([PG / 'psql', '-XAtq', '-v', 'ON_ERROR_STOP=1', '-U', 'core3_admin',
                                        '-h', self.state / 's', '-p', '5432', '-d', 'postgres'],
                                       input=sql + '\n', text=True, timeout=8).strip()

    def ping(self):
        subprocess.run([self.assets / 'harness-worker-probe', self.port,
                        self.private / 'ca.crt', self.private / 'pairing.key', 'ping'], check=True, timeout=10)

    def worker(self, previous=0):
        def lookup():
            lines = (self.state / 'postgres.log').read_text(errors='replace')
            pids = re.findall(r'\[(\d+)\] LOG:\s+harness worker listening on UDP', lines)
            if not pids:
                return 0
            pid = int(pids[-1])
            return pid if pid != previous and Path(f'/proc/{pid}/stat').exists() else 0
        return wait_until(lookup)

    def process_roles(self, split):
        listener = self.worker()
        roles = json.loads(self.psql("""SELECT json_agg(json_build_object('pid',pid,'backend_type',backend_type)
            ORDER BY pid) FROM pg_stat_activity WHERE backend_type IN ('harness application','harness database','harness summary publisher',
            'harness WAL flush','walwriter','background writer','checkpointer','autovacuum launcher','autovacuum worker')"""))
        postmaster = int(self.cluster.pidfile.read_text().splitlines()[0])
        if split:
            # A database-less I/O worker is absent from pg_stat_activity. Match
            # its startup PID to this postmaster and the registered process title.
            process = Path(f'/proc/{listener}')
            require(re.search(rf'^PPid:\s+{postmaster}$', (process / 'status').read_text(), re.MULTILINE)
                    and b'postgres: harness application' in (process / 'cmdline').read_bytes(),
                    'split listener identity changed')
            if not any(r['pid'] == listener for r in roles):
                roles.append({'pid': listener, 'backend_type': 'harness application'})
            # The optional WAL flusher also has no database connection.
            children = Path(f'/proc/{postmaster}/task/{postmaster}/children').read_text().split()
            for child in map(int, children):
                if any(r['pid'] == child for r in roles):
                    continue
                try:
                    title = Path(f'/proc/{child}/cmdline').read_bytes()
                except FileNotFoundError:
                    continue
                if b'postgres: harness WAL flush' in title:
                    roles.append({'pid': child, 'backend_type': 'harness WAL flush'})
        require(any(r['pid'] == listener and r['backend_type'] == 'harness application' for r in roles),
                'missing application listener')
        databases = sum(r['backend_type'] == 'harness database' for r in roles)
        require(databases == (int(self.psql('SHOW harness.db_workers')) if split else 0),
                f'unexpected database worker count: {databases}')
        roles.append({'pid': postmaster, 'backend_type': 'postmaster'})
        return roles

    def restart(self, **settings):
        previous = self.worker()
        self.cluster.restart(**settings)
        self.worker(previous)

    def seed_bench(self, *, shared_observer=False):
        seed = (self.private / 'pairing.key').read_bytes()
        require(len(seed) == 32, 'unexpected disposable pairing seed')
        subprocess.run(['/usr/bin/openssl', 'pkey', '-inform', 'DER', '-out', self.evidence_key],
                       input=private_der(seed, 0, True), timeout=5, check=True)
        self.evidence_key.chmod(0o600)
        # The native loopback benchmark provider never requires live OAuth.
        # Isolate these synthetic rows in a newly provisioned fixture only.
        ddl = [f"""SELECT harness.app_v2_put_credential('{OWNER}', '{CREDENTIAL}', 0,
                     'oauth_codex', 'https://api.openai.com/v1', NULL, NULL, true);
            UPDATE harness.app_v2_credential SET subject='bench-fixture', oauth_client='bench-fixture',
                id_token='fixture-id', access_token='fixture-access', refresh_token='fixture-refresh',
                scope='openid profile email offline_access resource.invoke chatgpt.tokens.use.direct',
                expires=extract(epoch FROM now())::bigint + 86400
            WHERE (owner,credential_id)=('{OWNER}','{CREDENTIAL}');"""]
        for index in range(9):
            observer = coordinate(0x4f, 0 if shared_observer else index)
            runner = coordinate(0x52, index)
            binding = coordinate(0x42, index)
            if index == 0 or not shared_observer:
                ddl.append(f"SELECT harness.app_v2_add_observer('{observer}', 1, decode('{public(private_der(seed, index, True))}', 'hex'));")
            ddl.append(f"""SELECT harness.app_v2_put_binding('{binding}', 1, '{OWNER}', '{WORKSPACE}', 3, 'workspace',
                decode('{public(private_der(seed, index))}', 'hex'), '{runner}', 1, '{observer}', 1, '{CREDENTIAL}',
                ARRAY['read_file']::text[], ARRAY[1]::integer[]);""")
        ddl.append("CREATE FUNCTION public.bench_v2_binding_stamp(uuid) RETURNS bigint LANGUAGE C STRICT "
                   "AS 'harness', 'harness_app_v2_fixture_verifier';")
        self.psql('BEGIN;\n' + '\n'.join(ddl) + '\nCOMMIT;')
        wait_until(lambda: int(self.psql(f"SELECT public.bench_v2_binding_stamp('{coordinate(0x42, 8)}');")) > 0)


@contextmanager
def session_lock(f, session):
    session = uuid.UUID(session)
    with Session([PG / 'psql', '-XAtq', '-v', 'ON_ERROR_STOP=1', '-U', 'core3_admin',
                  '-h', f.state / 's', '-d', 'postgres']) as lock:
        holder = int(lock.execute(f"BEGIN; SELECT pg_backend_pid() FROM harness.app_session "
                                  f"WHERE id='{session}' FOR NO KEY UPDATE;"))
        try:
            yield holder
        finally:
            require(lock.execute("ROLLBACK; SELECT 'released';") == 'released', 'row lock release failed')


def blocked_pid(f, holder, split):
    backend = 'harness database' if split else 'harness application'
    response = f.psql(f"SELECT pid FROM pg_stat_activity WHERE backend_type='{backend}' "
                      f"AND wait_event_type='Lock' AND {int(holder)} = ANY(pg_blocking_pids(pid));")
    return int(response) if response.isdigit() else 0


@contextmanager
def fixture(assets, *, cluster_type=Cluster, evidence=False, environment=None):
    LOCAL.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='runtime-', dir=LOCAL) as tmp:
        directory = Path(tmp)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as udp:
            udp.bind(('127.0.0.1', 0))
            port = udp.getsockname()[1]
        # A short checkout-local profile path leaves room for the Unix socket name.
        profiles = LOCAL.parent / 't'
        state = profiles / directory.name
        env = dict(os.environ, **(environment or {}))
        env.update(
            RELMOOR_PROFILE_ROOT=str(profiles),
            RELMOOR_PROFILE=directory.name,
            RELMOOR_BUILD_DIR=str(assets),
            RELMOOR_BIND_ADDRESS='127.0.0.1',
            RELMOOR_PORT=str(port),
        )
        cluster = cluster_type(assets, state, env)
        try:
            cluster.start()
            f = Fixture(directory, cluster)
            if evidence:
                f.seed_bench()
            yield f
        except Exception:
            log = state / 'postgres.log'
            if log.is_file():
                with log.open('rb') as source:
                    source.seek(max(0, log.stat().st_size - 6000))
                    print(source.read().decode(errors='replace'), flush=True)
            raise
        finally:
            cluster.stop()
