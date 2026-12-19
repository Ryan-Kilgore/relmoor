"""Prepare a catalog-keyed, offline synthetic history template for benchmark clones."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import sys
import re
import subprocess
import tempfile

sys.path.append(str(Path(__file__).resolve().parents[1] / 'harness'))

from runtime_v2 import Cluster, LOCAL, PG, fixture, require

SQL = Path(__file__).with_suffix('.sql')
PAYLOAD_BYTES = 256 * 1024


class SeedCluster(Cluster):
    def _start(self):
        self.env.pop('RELMOOR_PROVIDER_TEST_BASE_URL', None)
        self.env.pop('LD_PRELOAD', None)
        super()._start()


def prepare(build, mib):
    rows = mib * 4
    control = build / 'harness.control'
    version, = re.findall(r"^default_version = '([0-9.]+)'$", control.read_text(), re.MULTILINE)
    digest = hashlib.sha256(str(mib).encode() + b'\0')
    for path in (PG / 'postgres', control, build / f'harness--{version}.sql', SQL):
        with path.open('rb') as source:
            digest.update(hashlib.file_digest(source, 'sha256').digest())
    key = digest.hexdigest()
    root = LOCAL / 'bench-history'
    root.mkdir(mode=0o700, exist_ok=True)
    template = root / key
    with (root / f'{key}.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not template.exists():
            print(f'Bulk-loading {mib} MiB of synthetic typed history', flush=True)
            with tempfile.TemporaryDirectory(prefix='build-', dir=root) as temp:
                stage = Path(temp) / key
                stage.mkdir(mode=0o700)
                with fixture(build, cluster_type=SeedCluster, environment={'RELMOOR_SPLIT_WORKERS': '0'}) as f:
                    output = subprocess.check_output([
                        PG / 'psql', '-XAtq', '-v', 'ON_ERROR_STOP=1', '-v', f'history_rows={rows}',
                        '-h', f.state / 's', '-p', '5432', '-U', 'core3_admin', '-d', 'postgres', '-f', SQL,
                    ], text=True, timeout=300)
                    count, payload_bytes, relation_bytes = map(int, output.strip().split('|'))
                    require(count == rows and payload_bytes == rows * PAYLOAD_BYTES and relation_bytes >= payload_bytes,
                            'bulk history did not produce the requested uncompressed typed rows')
                    subprocess.run([PG / 'pg_ctl', '-D', f.cluster.data, '-m', 'fast', '-w', '-t', '15', 'stop'],
                                   check=True, timeout=20)
                    require(not f.cluster.pidfile.exists(), 'cannot publish a running history template')
                    f.cluster.data.rename(stage / 'pgdata')
                metadata = {'key': key, 'finals': count, 'display_bytes': payload_bytes,
                            'event_relation_bytes': relation_bytes}
                (stage / 'history.json').write_text(json.dumps(metadata) + '\n')
                stage.rename(template)
        data = template / 'pgdata'
        require((data / 'PG_VERSION').is_file() and not (data / 'postmaster.pid').exists(),
                'history template must contain a stopped PostgreSQL cluster')
        metadata = json.loads((template / 'history.json').read_text())
        require(metadata['key'] == key and metadata['finals'] == rows and
                metadata['display_bytes'] == rows * PAYLOAD_BYTES, 'history template metadata does not match request')
    print(f'Using history template {key[:12]} ({mib} MiB logical display payload)', flush=True)
    return data, metadata


def clone(source, destination):
    # Never start the template itself; the destination is a fresh owned profile.
    subprocess.run(['cp', '--reflink=auto', '-a', '--', os.fspath(source), os.fspath(destination)], check=True, timeout=180)
