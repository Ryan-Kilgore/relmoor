"""Exercise Go OAuth against disposable PostgreSQL and an optional real provider."""

import argparse
from contextlib import ExitStack
import os
from pathlib import Path
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "harness"))
from runtime_v2 import fixture, require

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--real', action='store_true')
    parser.add_argument('--build', type=Path, default=ROOT / '.local/application/test-build')
    args = parser.parse_args()
    with ExitStack() as stack:
        temp = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix='relmoor-go-oauth-')))
        peer = temp / 'peer'
        env = dict(os.environ, CGO_ENABLED='0')
        subprocess.run(['go', 'test', '-c', '-o', peer], cwd=ROOT / 'sdk/go', env=env, check=True)
        configuration = {'RELMOOR_SPLIT_WORKERS': '1'}
        if args.real:
            # Production provider endpoints are selected only if the variable is absent.
            require('RELMOOR_PROVIDER_TEST_BASE_URL' not in os.environ, 'unset provider test override')
            env['RELMOOR_GO_OAUTH_REAL'] = '1'
        else:
            provider = subprocess.Popen(
                [peer, '-test.run', '^TestOAuthProvider$'], text=True, stdout=subprocess.PIPE,
                env=dict(env, RELMOOR_GO_OAUTH_PROVIDER='1'))
            stack.callback(stop, provider)
            origin = provider.stdout.readline().strip()
            require(origin.startswith('http://127.0.0.1:'), 'OAuth fixture did not start')
            configuration['RELMOOR_PROVIDER_TEST_BASE_URL'] = origin
            env['RELMOOR_GO_OAUTH_ORIGIN'] = origin
        active = stack.enter_context(fixture(args.build.resolve(), evidence=True, environment=configuration))
        active.worker()
        active.psql("""UPDATE harness.app_v2_credential
            SET subject='', email='', oauth_client='', scope='', id_token='',
                access_token='', refresh_token='', expires=0, earliest_refresh=0
            WHERE credential_id='03030303-0303-0303-0303-030303030303';""")
        env.update(RELMOOR_GO_TEST_ADDR=f'127.0.0.1:{active.port}',
                   RELMOOR_GO_TEST_PRIVATE=str(active.private))
        subprocess.run([peer, '-test.run', '^TestOAuthPostgreSQL$', '-test.v', '-test.timeout=9m'],
                       cwd=ROOT / 'sdk/go', env=env, check=True, timeout=550 if args.real else 30)
        verified = active.psql("""SELECT count(*) FROM harness.app_v2_credential
              WHERE oauth_client <> '' AND subject <> '' AND id_token <> ''""")
        require(verified == '1', 'expected one verified account')


def stop(process):
    if process.poll() is None:
        process.terminate()
    process.wait(timeout=5)
    process.stdout.close()


if __name__ == '__main__':
    main()
