#!/usr/bin/env python3
"""Core3 acceptance suite entrypoint. Integration never skips extension installation."""
import argparse
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixture import DEFAULT_PG_CONFIG, Fixture, MissingExtension, PYTHON, ROOT, TESTS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('integration', 'stress', 'fuzz', 'oracle', 'reference',
                                         'simulator', 'driver', 'absent'), nargs='?', default='integration')
    parser.add_argument('--pg-config', type=Path, default=DEFAULT_PG_CONFIG)
    parser.add_argument('--build-dir', type=Path, default=ROOT / 'build')
    parser.add_argument('--keep', action='store_true', help='retain checkout-local cluster logs and data')
    args = parser.parse_args()
    if args.mode == 'oracle':
        return subprocess.call([*PYTHON, TESTS / 'oracle_suite.py', '--mutants'], cwd=ROOT)
    if args.mode == 'reference':
        import reference_suite
        reference_suite.run()
        return 0
    if args.mode == 'simulator':
        import simulator_suite
        simulator_suite.run()
        return 0
    if args.mode == 'driver':
        import driver_suite
        driver_suite.run(args.pg_config, keep=args.keep)
        return 0
    try:
        with Fixture(args.pg_config, args.build_dir, keep=args.keep, absent=args.mode == 'absent') as f:
            if args.mode == 'absent':
                raise AssertionError('absent-extension fixture unexpectedly installed harness')
            print(f'loaded harness.so sha256={f.binary_digest()}', flush=True)
            if args.mode == 'stress':
                import stress
                stress.run(f)
            elif args.mode == 'fuzz':
                import fuzz
                fuzz.run(f)
            else:
                import compositions
                import mailbox_suite
                import runtime_race
                mailbox_suite.run(f)
                runtime_race.run(f)
                compositions.run(f)
    except MissingExtension as exc:
        # Even the deliberately absent fixture reports rejection, not a green integration result.
        print(f'FAIL absent-extension: {exc}', file=sys.stderr)
        return 3
    print(f'PASS PostgreSQL {args.mode}', flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
