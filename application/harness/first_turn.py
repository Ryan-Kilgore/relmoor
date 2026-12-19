import os
import signal
import subprocess

from mock_provider import FIRST_TURN_PROMPT, start_mock_provider
from runtime_cluster import ROOT
from runtime_v2 import fixture


def main():
    provider, port = start_mock_provider()
    try:
        with fixture(ROOT / '.local/application/test-build', evidence=True, environment={
            'RELMOOR_PROVIDER_TEST_BASE_URL': f'http://127.0.0.1:{port}',
        }) as server:
            server.worker()
            binary = server.directory / 'first-turn'
            subprocess.run(
                ['go', 'build', '-o', binary, './examples/first-turn'],
                cwd=ROOT / 'sdk/go', env=dict(os.environ, CGO_ENABLED='0'), check=True,
            )
            subprocess.run(
                [binary, f'127.0.0.1:{server.port}', server.private,
                 server.evidence_key, server.directory, FIRST_TURN_PROMPT],
                check=True, timeout=45,
            )
            counts = server.psql("SELECT count(*) || '/' || count(completion) FROM harness.app_tool")
            if counts != '1/1':
                raise RuntimeError(f'expected one tool attempt and one settlement, found {counts}')
    finally:
        provider.shutdown()
        provider.server_close()


def interrupted(signum, _frame):
    raise SystemExit(128 + signum)


if __name__ == '__main__':
    signal.signal(signal.SIGTERM, interrupted)
    main()
