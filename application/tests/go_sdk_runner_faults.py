"""Exercise Go runner crash boundaries, denied approval, and tool cancellation."""

import argparse
from contextlib import ExitStack
import os
import hashlib
import io
import tarfile
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'harness'))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from mock_provider import start_mock_provider
from runtime_v2 import LOCAL, fixture, require, wait_until

ROOT = Path(__file__).resolve().parents[2]
CASES = ('before-effect', 'before-result', 'after-commit', 'deny', 'cancel')


def stop(peer):
    if peer.poll() is None:
        peer.kill()
    peer.wait(timeout=5)


def run_case(binary, assets, origin, mode):
    with ExitStack() as stack:
        path = Path(stack.enter_context(TemporaryDirectory(prefix='go-runner-cut-', dir=LOCAL)))
        active = stack.enter_context(fixture(assets, evidence=True, environment={
            'RELMOOR_SPLIT_WORKERS': '1',
            'RELMOOR_PROVIDER_TEST_BASE_URL': origin,
            'LD_PRELOAD': str(assets / 'channel_pressure.so'),
            'HARNESS_TEST_HOLD_CONTROL': str(path / 'hold'),
        }))
        active.worker()
        env = dict(os.environ, RELMOOR_GO_FAULT_DIR=str(path), RELMOOR_GO_FAULT_MODE=mode,
                   RELMOOR_GO_TEST_ADDR=f'127.0.0.1:{active.port}',
                   RELMOOR_GO_TEST_PRIVATE=str(active.private),
                   RELMOOR_GO_TEST_OBSERVER=str(active.evidence_key))

        def spawn(role):
            p = subprocess.Popen([binary, '-test.run', '^TestRunnerFaultPeer$', '-test.v'],
                                 env=dict(env, RELMOOR_GO_FAULT_ROLE=role))
            stack.callback(stop, p)
            return p

        def ledger():
            return active.psql("""SELECT concat_ws(',', count(*),
                count(*) FILTER (WHERE received), count(completion), count(joined_evidence),
                coalesce(max(completion->>'outcome'), 'pending')) FROM harness.app_tool""")

        runner = spawn('runner')
        wait_until(lambda: (path / 'ready').exists() or runner.poll() is not None)
        require(runner.poll() is None, 'runner failed to authenticate')
        client = spawn('client')
        if mode == 'deny':
            require(client.wait(timeout=15) == 0, 'declined client turn failed')
            require(ledger() == '1,1,1,1,3' and not (path / 'entered').exists(),
                    'denial did not settle as a zero-effect decline')
        else:
            wait_until(lambda: (path / 'entered').exists() or client.poll() is not None)
            require((path / 'entered').exists(), 'handler never entered')
            if mode == 'cancel':
                require(client.wait(timeout=15) == 0, 'canceled client turn failed')
                require(ledger() == '1,1,1,1,4' and (path / 'drained').exists(),
                        'cancellation did not fence and drain')
            else:
                expected = int(mode != 'before-effect')
                if expected:
                    wait_until(lambda: (path / 'effects').exists())
                wait_until(lambda: ledger() == '1,1,0,0,pending')
                if mode == 'after-commit':
                    (path / 'hold').touch()
                    (path / 'complete').touch()
                    wait_until(lambda: ledger() == '1,1,1,1,1')
                runner.kill()
                require(runner.wait(timeout=5) == -9, 'runner did not receive SIGKILL')
                (path / 'hold').unlink(missing_ok=True)
                require(spawn('inspect').wait(timeout=5) == 0, 'reopen lost expected journal stage')
                reopened = spawn('reopen')
                wait_until(lambda: (path / 'reopened').exists())
                if mode == 'after-commit':
                    require(client.wait(timeout=15) == 0, 'committed turn did not complete')
                else:
                    wait_until(lambda: (path / 'reconcile').exists())
                    require(ledger() == '1,1,0,0,pending', 'unresolved effect settled after restart')
                (path / 'stop-reopen').touch()
                require(reopened.wait(timeout=5) == 0, 'reopened peer failed')
                require(spawn('inspect').wait(timeout=5) == 0, 'restart invented a settlement')
                effects = path / 'effects'
                require((effects.read_bytes().count(b'effect\n') if effects.exists() else 0) == expected,
                        'runner repeated or skipped the test effect')
        if runner.poll() is None:
            (path / 'stop-runner').touch()
            require(runner.wait(timeout=5) == 0, 'runner failed shutdown')
            require(spawn('inspect').wait(timeout=5) == 0, 'runner did not receive settlement')
        print(f'PASS: Go runner {mode}', flush=True)


def run_restart(binary, assets, origin):
    for split in ('0', '1'):
        with fixture(assets, evidence=True, environment={
            'RELMOOR_SPLIT_WORKERS': split,
            'RELMOOR_PROVIDER_TEST_BASE_URL': origin,
        }) as active:
            active.worker()
            path = active.directory
            peer = subprocess.Popen([binary, '-test.run', '^TestPostgreSQLRestart$', '-test.v'],
                                    env=dict(os.environ, RELMOOR_GO_RESTART_DIR=str(path),
                                             RELMOOR_GO_TEST_ADDR=f'127.0.0.1:{active.port}',
                                             RELMOOR_GO_TEST_PRIVATE=str(active.private)))
            try:
                wait_until(lambda: (path / 'restart-ready').exists() or peer.poll() is not None, timeout=15)
                require(peer.poll() is None, 'restart peer failed before checkpoint')
                active.restart()
                (path / 'restarted').touch()
                wait_until(lambda: (path / 'resumed').exists() or peer.poll() is not None, timeout=35)
                require(peer.poll() is None, 'restart peer failed to resume')
                require(active.psql("SELECT harness.app_v2_revoke_binding('42000000-0000-0000-0000-000000000000', 1)") == 't',
                        'could not revoke fixture binding')
                (path / 'revoked').touch()
                require(peer.wait(timeout=40) == 0, 'revocation was not terminal')
                require(active.psql('SELECT count(*) FROM harness.app_v2_request WHERE kind=3') == '2',
                        'revoked binding admitted a durable prompt')
            finally:
                stop(peer)
            print(f'PASS: Go restart, replay, and revocation (split={split})', flush=True)


def run_snapshot(binary, assets, origin):
    with fixture(assets, evidence=True, environment={
        'RELMOOR_SPLIT_WORKERS': '1',
        'RELMOOR_PROVIDER_TEST_BASE_URL': origin,
    }) as active:
        active.worker()
        archive = active.directory / 'snapshot.tar'
        with tarfile.open(archive, 'w', format=tarfile.USTAR_FORMAT) as tar:
            file = b'immutable snapshot file'
            info = tarfile.TarInfo('file_1.txt')
            info.size = len(file)
            tar.addfile(info, io.BytesIO(file))
        digest = hashlib.sha256(archive.read_bytes()).hexdigest()
        active.psql(f"""
            CREATE FUNCTION public.go_fixture_snapshot() RETURNS trigger LANGUAGE plpgsql AS $$
            BEGIN
                NEW.snapshot_sha256 := decode('{digest}', 'hex');
                RETURN NEW;
            END $$;
            CREATE TRIGGER go_fixture_snapshot BEFORE INSERT ON harness.app_tool
                FOR EACH ROW EXECUTE FUNCTION public.go_fixture_snapshot();
        """)
        subprocess.run([binary, '-test.run', '^TestSnapshotRunnerPostgreSQL$', '-test.v'],
                       env=dict(os.environ, RELMOOR_GO_SNAPSHOT=str(archive),
                                RELMOOR_GO_TEST_ADDR=f'127.0.0.1:{active.port}',
                                RELMOOR_GO_TEST_PRIVATE=str(active.private),
                                RELMOOR_GO_TEST_OBSERVER=str(active.evidence_key)),
                       check=True, timeout=30)
        require(active.psql("SELECT count(*) FROM harness.app_tool WHERE joined_evidence IS NOT NULL") == '1',
                'snapshot evidence did not settle')
        print('PASS: Go runner snapshot-bound grant', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT / '.local/application/test-build')
    parser.add_argument('case', choices=(*CASES, 'restart', 'snapshot'), nargs='*')
    args = parser.parse_args()
    provider, port = start_mock_provider()
    try:
        with TemporaryDirectory(prefix='go-fault-peer-') as temp:
            binary = Path(temp) / 'peer'
            subprocess.run(['go', 'test', '-c', '-o', binary], cwd=ROOT / 'sdk/go',
                           env=dict(os.environ, CGO_ENABLED='0'), check=True)
            for mode in args.case or (*CASES, 'restart', 'snapshot'):
                origin = f'http://127.0.0.1:{port}'
                if mode == 'restart':
                    run_restart(binary, args.build.resolve(), origin)
                elif mode == 'snapshot':
                    run_snapshot(binary, args.build.resolve(), origin)
                else:
                    run_case(binary, args.build.resolve(), origin, mode)
    finally:
        provider.shutdown()
        provider.server_close()


if __name__ == '__main__':
    main()
