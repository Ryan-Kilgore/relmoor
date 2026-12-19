"""Invoked by audit-corpus.sh after the protected release import."""
from collections import Counter
import csv
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROTOCOL = 'core3-oracle/v1.1'
EXPECTED = {
    'negative-evidence': dict(attemptNotStarted=True, operationNotCommitted=False),
    'durable-loss': dict(oldPeerLive=True, sameJournal=False, covered=False, justifiesNegative=False,
                         retiredReceiptAuthorizes=False),
    'shared-rank': dict(startRank=2, afterPeerRank=1, restoringRelyDefeatsBound=8),
    'residual-scopes': dict(before=[False], after=[True], allowedAtCut=False),
    'handoff': dict(unknownDischarges=True, guaranteesDefinite=False, ackSuffixOnly=True,
                    sharedAcknowledgements=[True, True]),
    'retention-window': dict(horizon=2, delay=1, exactModulus=3, wraparoundModulus=2,
                             exactRejectsStale=True, undersizedEmitsStale=True,
                             crashDiscardsPermit=True, evictionJustifiesDefiniteReport=False),
}


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f'frozen adapter invariant changed: {old!r}')
    return text.replace(old, new)


def build(directory, lean, packages):
    corpus = directory / 'formalization/core3'
    files = {p.stem: p for p in corpus.glob('*.lean')}
    if len(files) != 93:
        raise ValueError(f'expected 93 corpus modules, observed {len(files)}')
    with (HERE / 'coverage.tsv').open() as ledger:
        covered = Counter(module for row in csv.DictReader(ledger, delimiter='\t') for module in row['modules'].split())
    if set(covered) != set(files) or set(covered.values()) != {1}:
        raise ValueError(f'module coverage mismatch: missing={sorted(files.keys() - covered.keys())}, '
                         f'extra={sorted(covered.keys() - files.keys())}, '
                         f'duplicate={sorted(module for module, n in covered.items() if n != 1)}')
    for path in [HERE / 'ReleaseWitnesses.lean', *(ROOT / 'oracle/lean').glob('*.lean')]:
        if path.stem in files:
            raise ValueError(f'duplicate source module: {path.stem}')
        files[path.stem] = path
    original = files['Main'].read_text()
    main = directory / 'Main.lean'
    text = replace_once(original, 'import ComposeModel', 'import ComposeModel\nimport ReleaseWitnesses')
    text = replace_once(text, '"core3-oracle/v1"', f'"{PROTOCOL}"')
    text = replace_once(text, '  let name ← field request "model"',
                        '  if (← field request "op" >>= Json.getStr?) == "witness" then\n'
                        '    return (← releaseWitness request)\n  let name ← field request "model"')
    main.write_text(text)
    files['Main'] = main
    graph = {}

    def visit(name):
        if name in graph:
            return
        deps = [dep for line in re.findall(r'^import\s+([^\n]+)', files[name].read_text(), re.M)
                for dep in line.split() if dep in files]
        graph[name] = deps
        for dep in deps:
            visit(dep)

    visit('Main')
    libs = sorted(packages.glob('*/.lake/build/lib/lean'))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [directory, *libs])))
    for name in TopologicalSorter(graph).static_order():
        if name == 'Main':
            continue
        path = files[name]
        subprocess.run([lean, '-R', path.parent, '-o', directory / f'{name}.olean', path],
                       env=env, stdout=sys.stderr, check=True, timeout=120)
    print(f'Built v1.1 oracle: {len(graph)} modules; coverage ledger matches all {len(covered)} corpus modules',
          file=sys.stderr)
    return [lean, '-R', directory, '--run', main], env


def check(command, env):
    sys.path.insert(0, str(ROOT / 'tests'))
    import oracle_suite as suite

    class Runner(suite.Runner):
        def __enter__(self):
            self.process = subprocess.Popen(command, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                            text=True, encoding='utf-8')
            self.old_handler = signal.signal(signal.SIGALRM, suite.deadline)
            return self

    suite.Runner = Runner
    suite.PROTOCOL = PROTOCOL
    sys.argv = [__file__, '--mutants']
    suite.main()
    requests = [dict(protocol=PROTOCOL, op='witness', name=name) for name in EXPECTED]
    requests += [dict(protocol=PROTOCOL, op='witness', name='missing'), dict(requests[0], protocol='core3-oracle/v1')]
    completed = subprocess.run(command, env=env, input=''.join(json.dumps(req) + '\n' for req in requests),
                               text=True, capture_output=True, check=True, timeout=45)
    if completed.stderr:
        print(completed.stderr, file=sys.stderr)
    responses = [json.loads(line) for line in completed.stdout.splitlines()]
    expected = [dict(protocol=PROTOCOL, ok=True, result=result) for result in EXPECTED.values()]
    expected.extend(dict(protocol=PROTOCOL, ok=False, error=reason)
                    for reason in ('unknown release witness: missing', 'unsupported protocol'))
    for request, actual, wanted in zip(requests, responses, expected, strict=True):
        if actual != wanted:
            raise AssertionError((request, actual, wanted))
        print(f'PASS: v1.1 oracle {request["name"]}: {json.dumps(actual, sort_keys=True)}')


def main():
    _, directory, lean, packages, *args = sys.argv
    if args not in ([], ['--stdio']):
        sys.exit('usage: audit-corpus.sh --oracle-v11 [--stdio]')
    command, env = build(Path(directory), Path(lean), Path(packages))
    if args:
        os.execvpe(command[0], command, env)
    check(command, env)


if __name__ == '__main__':
    main()
