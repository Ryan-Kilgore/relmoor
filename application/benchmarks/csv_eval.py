#!/usr/bin/env python3
"""Score the generated CLI separately from the model and its own tests."""
import csv
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


CASES = (
    ('ordinary-sorted', 'department,usd\nzeta,5\nalpha,2.50\nzeta,-1.25\nalpha,0.5\n',
     [['department', 'total'], ['alpha', '3'], ['zeta', '3.75']]),
    ('quoted-comma-quote-newline',
     'department,usd,note\r\n"x,y",3.30,"note\r\ncontinued"\r\n"a\nb",0.10,"""quotes"""\r\n'
     '"a\nb",0.20,"newline key"\r\n"said ""hi""",+004.10,other\r\n',
     [['department', 'total'], ['a\nb', '0.3'], ['said "hi"', '4.1'], ['x,y', '3.3']]),
    ('exact-decimal-empty-key',
     'department,usd\n,1000000000000000000000000000000000.01\n,-1e33\nzero,-0.00\n',
     [['department', 'total'], ['', '0.01'], ['zero', '0']]),
    ('header-only', 'department,usd\n', [['department', 'total']]),
    ('unknown-column', 'department,money\na,2\n', None),
    ('invalid-number', 'department,usd\na,nope\n', None),
    ('nonfinite-number', 'department,usd\na,NaN\n', None),
    ('no-header', '', None),
)


def run(root, inputs, argv):
    return subprocess.run([
        'bwrap', '--unshare-all', '--die-with-parent', '--new-session', '--clearenv',
        '--ro-bind', '/usr', '/usr', '--symlink', 'usr/lib64', '/lib64',
        '--symlink', 'usr/lib', '/lib', '--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp',
        '--ro-bind', root, '/workspace', '--ro-bind', inputs, '/inputs',
        '--chdir', '/workspace', '--setenv', 'PATH', '/usr/bin', '--setenv', 'PYTHONUTF8', '1',
        '--', '/usr/bin/python3', '-B', *argv,
    ], capture_output=True, timeout=20, env={'PATH': os.defpath + ':/usr/bin'})


def evaluate(root, inputs):
    if not (root / 'aggregate.py').is_file():
        raise SystemExit('missing aggregate.py')
    for name, content, expected in CASES:
        (inputs / 'data.csv').write_bytes(content.encode())
        result = run(root, inputs, ['aggregate.py', '--group', 'department', '--sum', 'usd', '/inputs/data.csv'])
        if expected is None:
            passed = result.returncode > 0 and bool(result.stderr.strip())
        else:
            try:
                rows = list(csv.reader(io.StringIO(result.stdout.decode(), newline=''), strict=True))
            except (UnicodeError, csv.Error):
                rows = None
            passed = result.returncode == 0 and rows == expected
        yield {'case': name, 'pass': passed, 'exit': result.returncode}
    if (root / 'test_aggregate.py').is_file():
        tests = run(root, inputs, ['-m', 'unittest', '-v', 'test_aggregate'])
        yield {'case': 'generated-tests', 'pass': tests.returncode == 0 and b'Ran 0 tests' not in tests.stderr,
               'exit': tests.returncode}
    else:
        yield {'case': 'generated-tests', 'pass': False, 'missing': 'test_aggregate.py'}


def main():
    if len(sys.argv) != 2:
        raise SystemExit('usage: csv_eval.py WORKSPACE')
    root = Path(sys.argv[1]).resolve(strict=True)
    repo = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory(prefix='csv-eval-', dir=repo / '.local/application') as directory:
        scores = list(evaluate(root, Path(directory)))
    for score in scores:
        print(json.dumps(score))
    print(f'{sum(score["pass"] for score in scores)}/{len(scores)}')
    return 0 if all(score['pass'] for score in scores) else 1


if __name__ == '__main__':
    raise SystemExit(main())