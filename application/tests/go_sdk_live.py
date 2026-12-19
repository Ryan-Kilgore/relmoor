"""Qualify the Go SDK against disposable native HARNESS-LANES servers."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import uuid
from contextlib import ExitStack
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'harness'))
from mock_provider import start_mock_provider
from runtime_v2 import LOCAL, blocked_pid, fixture, require, session_lock, wait_until

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT / '.local/application/test-build')
    args = parser.parse_args()
    subprocess.run([sys.executable, ROOT / 'scripts/application/generate-go-opcodes.py', '--check'],
                   check=True)
    subprocess.run(
        ['go', 'test', './...'], cwd=ROOT / 'sdk/go',
        env=dict(os.environ, CGO_ENABLED='0', RELMOOR_GO_TEST_QUIC='1'), check=True,
    )
    provider, port = start_mock_provider()
    provider.allocation_preview = True
    try:
        for split in ('0', '1'):
            with ExitStack() as run:
                env = {
                    'RELMOOR_SPLIT_WORKERS': split,
                    'RELMOOR_PROVIDER_TEST_BASE_URL': f'http://127.0.0.1:{port}',
                }
                fence = ''
                if split == '1':
                    fence = run.enter_context(TemporaryDirectory(prefix='go-runner-fence-', dir=LOCAL))
                    env['HARNESS_TEST_RUNNER_FENCE'] = fence
                    env['LD_PRELOAD'] = ':'.join(filter(None, [
                        os.environ.get('LD_PRELOAD'), str(args.build.resolve() / 'channel_pressure.so')]))
                active = run.enter_context(fixture(args.build.resolve(), evidence=True, environment=env))
                active.worker()
                lock = active.directory / 'lock-cut'
                lock.mkdir()
                with subprocess.Popen(
                    ['go', 'test', '-run', '^TestPostgreSQL$', '-count=1', '-v', '.'],
                    cwd=ROOT / 'sdk/go',
                    env=dict(os.environ, CGO_ENABLED='0',
                             RELMOOR_GO_TEST_ADDR=f'127.0.0.1:{active.port}',
                             RELMOOR_GO_TEST_PRIVATE=str(active.private),
                             RELMOOR_GO_TEST_OBSERVER=str(active.evidence_key),
                             RELMOOR_GO_TEST_SPLIT=split,
                             RELMOOR_GO_TEST_FENCE=fence,
                             RELMOOR_GO_TEST_LOCK=str(lock)),
                ) as peer:
                    try:
                        session = lock / 'session'
                        wait_until(lambda: session.exists() or peer.poll() is not None, timeout=25)
                        require(peer.poll() is None and session.exists(), 'Go peer exited before lock cut')
                        with session_lock(active, session.read_text()) as holder:
                            (lock / 'locked').touch()
                            wait_until(lambda: blocked_pid(active, holder, split == '1'), timeout=8)
                            (lock / 'observed').touch()
                            wait_until(lambda: (lock / 'checked').exists() or peer.poll() is not None,
                                       timeout=8)
                            require((lock / 'checked').exists(), 'Go peer exited before lock check')
                        session_id = uuid.UUID(session.read_text())
                        wait_until(lambda: active.psql(
                            f"SELECT count(*) FROM harness.app_v2_request "
                            f"WHERE session='{session_id}' AND kind=3") == '1', timeout=8)
                        (lock / 'committed').touch()
                        wait_until(lambda: (lock / 'archive-ready').exists() or peer.poll() is not None,
                                   timeout=12)
                        require((lock / 'archive-ready').exists(), 'Go peer exited before archive cut')
                        active.psql(f"SELECT harness._app_v2_record_archive('{session_id}', 1, 1, "
                                    "'file:///go-sdk-fixture', sha256('go-sdk'::bytea))")
                        (lock / 'archived').touch()
                        require(peer.wait(timeout=30) == 0, 'Go peer failed')
                    finally:
                        if peer.poll() is None:
                            peer.kill()
                observed = active.psql(
                    "SELECT count(*) FILTER (WHERE completion IS NOT NULL) FROM harness.app_tool")
                require(observed == '1', f'expected one settled tool, got {observed}')
                print(f'PASS: Go client, runner, and PostgreSQL settlement (split={split})', flush=True)
    finally:
        provider.shutdown()
        provider.server_close()


if __name__ == '__main__':
    main()
