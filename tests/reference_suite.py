"""Independent runtime trace controls, not a reference executor or PostgreSQL substitute."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import sys

FIXTURE = Path(__file__).resolve().parent / 'fixtures/runtime.json'


class Violation(AssertionError):
    pass


def require(condition, obligation):
    if not condition:
        raise Violation(obligation)


def atomicity(trace):
    for transition, cut in trace.items():
        # Requiring an actual writer-side change prevents a no-op from meeting the control.
        require(cut['writerDuring']['status'] != cut['before']['status'], f'partial-transition/{transition}')
        require(cut['before'] == cut['observerDuring'] == cut['afterRollback'],
                f'partial-transition/{transition}')


def authority(trace):
    current = trace['current']
    for variant, expected in [('valid', None), ('other', '42501'), ('stale', '55000')]:
        cell = trace[variant]
        correct_owner = cell['principal'] == current['principal']
        current_token = cell['generation'] == current['generation']
        require((correct_owner and current_token) == (expected is None) and
                cell['sqlstate'] == expected and cell['applied'] == (expected is None),
                f'worker-only-guard/{variant}')


def boundary(trace):
    timeline = trace['timeline']
    require(timeline.index('dispatch-intent') < timeline.index('commit') < timeline.index('recipient-offer')
            < timeline.index('recipient-blocked') < timeline.index('recipient-delivered') < timeline.index('settle')
            and trace['pausedTransaction'] == 'idle' and trace['secondSessionSawAttempt']
            and trace['settleTransaction'] == 'separate', 'effect-in-transaction')


def same_operation(trace):
    op = trace['accepted']
    a, b = trace['attempts']
    recovered = trace['afterCrash']
    require(a['operation'] == b['operation'] == recovered['operation'] == op and
            a['attempt'] != b['attempt'] and a['worker'] != b['worker'] and a['generation'] < b['generation'] and
            recovered['attempts'] == [a['attempt']] and recovered['obligation'] == 'open', 'retry-creates-op')


def generation_refund(trace):
    held, previous = None, 0
    for row in trace['rows']:
        token = row['token']
        if row['command'] == 'reserve':
            require(held is None and previous < token, 'refund-aba/fresh-grant')
            held = previous = token
        elif row['command'] == 'refund':
            releases = held == token
            require(row['released'] == releases, 'refund-aba/refund-result')
            if releases:
                held = None
        else:
            raise ValueError(row)
        require(row['held'] == held and row['free'] + int(held is not None) == trace['capacity'],
                'refund-aba/generation-bound-credit')


def revision(trace):
    a, b = trace['published']
    old, new = trace['admissions']
    observed = {r['run']: (r['revision'], r['value']) for r in trace['execution']}
    require(a['name'] == b['name'] and a['revision'] != b['revision'] and
            old['revision'] == a['revision'] and new['revision'] == b['revision'] and
            observed == {old['run']: (old['revision'], 'A'), new['run']: (new['revision'], 'B')}, 'mutable-definition')


def replay(trace):
    observed = trace['observed']
    require(observed == trace['replayed'] and trace['callsBefore'] == trace['callsAfter'] and
            trace['eventsBefore'] == trace['eventsAfter'] == len(trace['history']), 'replay-redispatch')
    admit, step, claim, dispatch, evidence, settle = trace['history']
    prior = None
    for e in trace['history']:
        require(prior == e['prior'] and e['run'] == admit['run'] and e['revision'] == admit['revision'] and
                bool(e['command']), 'causal-replay/prior-revision')
        prior = e['event']
    require([e['kind'] for e in trace['history']] == ['admit', 'step', 'claim', 'dispatch', 'evidence', 'settle'] and
            [e['observation'] for e in trace['history'] if e.get('observation') is not None] == observed and
            claim['actor'] == dispatch['actor'] == settle['actor'] != evidence['actor'] and
            claim['generation'] == dispatch['generation'] == settle['generation'] and
            dispatch['attempt'] == evidence['attempt'] == settle['attempt'] and
            evidence['evidence'] == settle['evidence'] and
            all(e['operation'] == e['obligation'] == observed[0]['operation'] for e in (step, claim, dispatch, evidence, settle)),
            'causal-replay/authority-evidence-links')


def composition(trace):
    root = trace['tree']
    by_id = {child['run']: child for child in trace['children']}
    digests = trace['digests']
    require(len(digests) == 3 and len(set(digests)) == 1 and re.fullmatch('[0-9a-f]{64}', digests[0]) and
            len(set(trace['observations'])) == 3, 'paradigm-specialization/same-build')
    require(len(root['children']) == 2 and
            any(by_id[c]['children'] for c in root['children']) and
            all(by_id[g]['status'] == 'done' for c in root['children'] for g in by_id[c]['children']) and
            all(by_id[c]['status'] == 'done' for c in root['children']) and root['status'] == 'done' and
            root['value'] == [by_id[c]['value'] for c in root['children']] and
            trace['joinBeforeFirstChildDone'] == '55000', 'paradigm-specialization/nested-join')


def uncertainty(trace):
    for case in trace['weak']:
        require(case['evidence'] in {'readbackAbsent', 'rejected'} and
                case['report'] == 'unknown' and case['obligation'] == 'open', 'unsafe-recipient/weak-evidence')
    positive, quiescent = trace['positive'], trace['quiescent']
    require(positive['report'] == 'committed' and positive['firstAttempt'] != positive['settlingAttempt'], 'retry-wins')
    require(positive['obligation'] == 'open', 'unsafe-recipient/ack-is-not-quiescent')
    require(quiescent['fence'] and quiescent['drained'] and quiescent['report'] == 'committed' and
            quiescent['obligation'] == 'discharged' and quiescent['firstAttempt'] == positive['firstAttempt'],
            'unsafe-recipient/join-requires-fence-and-drain')


CHECKS = {'partial-transition': atomicity, 'worker-only-guard': authority, 'effect-in-transaction': boundary,
          'retry-creates-op': same_operation, 'refund-aba': generation_refund, 'mutable-definition': revision,
          'replay-redispatch': replay, 'paradigm-specialization': composition, 'uncertain-reconciliation': uncertainty}

# Each control alters recorded behavior, not an expected verdict. Path segments can index lists.
# These are trace controls only; they do not exercise a mutated Phase 5 binary.
MUTANTS = [
    ('partial-transition', ('claim', 'observerDuring', 'history'), [1, 2, 3], 'partial-transition/claim'),
    ('partial-transition', ('settle', 'afterRollback', 'obligation'), 'discharged', 'partial-transition/settle'),
    ('worker-only-guard', ('other', 'applied'), True, 'worker-only-guard/other'),
    ('worker-only-guard', ('stale', 'sqlstate'), None, 'worker-only-guard/stale'),
    ('effect-in-transaction', ('pausedTransaction',), 'inTransaction', 'effect-in-transaction'),
    ('retry-creates-op', ('attempts', 1, 'operation'), 55, 'retry-creates-op'),
    ('refund-aba', ('rows', 3, 'held'), None, 'refund-aba/generation-bound-credit'),
    ('mutable-definition', ('execution', 0, 'revision'), 8, 'mutable-definition'),
    ('replay-redispatch', ('callsAfter',), 9, 'replay-redispatch'),
    ('replay-redispatch', ('history', 5, 'attempt'), 91, 'causal-replay/authority-evidence-links'),
    ('paradigm-specialization', ('tree', 'children'), [2], 'paradigm-specialization/nested-join'),
    ('uncertain-reconciliation', ('weak', 0, 'report'), 'notCommitted', 'unsafe-recipient/weak-evidence'),
    ('uncertain-reconciliation', ('positive', 'firstAttempt'), 103, 'retry-wins'),
    ('uncertain-reconciliation', ('positive', 'obligation'), 'discharged', 'unsafe-recipient/ack-is-not-quiescent'),
    ('uncertain-reconciliation', ('quiescent', 'drained'), False, 'unsafe-recipient/join-requires-fence-and-drain'),
]


def validate_candidate(contract):
    """Validate the supplied trace without knowing whether it was mutated."""
    try:
        CHECKS[contract](json.load(sys.stdin))
    except Violation as exc:
        print(f'VIOLATION: {exc}', file=sys.stderr)
        return 1
    except Exception as exc:
        print(f'INFRASTRUCTURE: {type(exc).__name__}: {exc}', file=sys.stderr)
        return 2
    return 0


def expect_candidate(contract, trace, obligation=None):
    result = subprocess.run(
        [sys.executable, '-I', '-B', str(Path(__file__).resolve()), '--validate', contract],
        input=json.dumps(trace), text=True, encoding='utf-8', capture_output=True, timeout=10,
    )
    expected = (0, '', '') if obligation is None else (1, '', f'VIOLATION: {obligation}\n')
    actual = (result.returncode, result.stdout, result.stderr)
    if actual != expected:
        raise AssertionError(f'{contract}: expected {expected!r}, got {actual!r}')


def run():
    traces = json.loads(FIXTURE.read_text())
    if traces.keys() != CHECKS.keys():
        raise ValueError('unused or missing reference fixture')
    for contract, trace in traces.items():
        expect_candidate(contract, trace)
        print(f'PASS reference: {contract}')
    for contract, path, value, obligation in MUTANTS:
        trace = deepcopy(traces[contract])
        cell = trace
        for part in path[:-1]:
            cell = cell[part]
        if cell[path[-1]] == value:
            raise ValueError(f'reference mutant does not change the trace: {obligation}')
        cell[path[-1]] = value
        expect_candidate(contract, trace, obligation)
        print(f'REJECT reference mutant: {obligation}')
    print(f'PASS runtime reference controls: {len(CHECKS)} positive, {len(MUTANTS)} negative (no database claims)')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--validate', choices=CHECKS, help='validate one trace from stdin')
    args = parser.parse_args()
    if args.validate is not None:
        raise SystemExit(validate_candidate(args.validate))
    run()
