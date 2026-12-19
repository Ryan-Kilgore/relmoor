#!/usr/bin/env python3
"""Core3 v1.1 cuts against PostgreSQL and the frozen controlled recipient."""
import argparse
from contextlib import ExitStack
from dataclasses import dataclass
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests'))
from fixture import DEFAULT_PG_CONFIG, Fixture, SqlError
from runtime_race import (
    STRONG, _claim, _dispatch, _effect, _operation, _paused_offer, _recipient_rows,
    _record, _replacement, _report, _settle, _snapshot,
)

BUILD_DIR = ROOT / '.local/application/test-build'
UNKNOWN = ('unknown', 'open')


def emit(label, value):
    print(f'{label}: {json.dumps(value, sort_keys=True)}', flush=True)


def check(label, observed, expected):
    if observed != expected:
        raise AssertionError(f'{label}: observed={observed!r}; expected={expected!r}')


class Cut:
    def __init__(self, scenario):
        self.scenario = scenario
        self.achieved = False

    def reach(self, detail, **worlds):
        self.achieved = True
        emit(f'CUT: {self.scenario}: {detail}', {name: w.dispatch for name, w in worlds.items()})


@dataclass(frozen=True)
class Work:
    fixture: Fixture
    run: int
    worker: str
    dispatch: dict

    @property
    def operation(self):
        return self.dispatch['operation']

    @property
    def attempt(self):
        return self.dispatch['attempt']

    @property
    def generation(self):
        return self.dispatch['generation']

    @property
    def target(self):
        return {key: self.dispatch[key] for key in ('recipient', 'key')}

    def snapshot(self):
        return _snapshot(self.fixture, self.run)

    def report(self):
        return self.fixture.call('ctl', 'report', operation=self.operation)


def fresh_fixture():
    return Fixture(pg_config=DEFAULT_PG_CONFIG, build_dir=BUILD_DIR)


def assert_dispatch(work):
    operation = _operation(work.snapshot(), work.operation)
    check('dispatch is the durable current claim',
          {key: operation[key] for key in ('worker', 'generation', 'status', 'recipient', 'key')},
          dict(worker=work.worker, generation=work.generation, status='dispatched', **work.target))
    check('exact attempt in PostgreSQL',
          [row for row in operation['attempts'] if row['attempt'] == work.attempt],
          [dict(attempt=work.attempt, generation=work.generation, worker=work.worker)])


def start(f, name):
    run, operation = _effect(f, name, STRONG)
    dispatch = _dispatch(f, 'work_a', operation, _claim(f, 'work_a', operation))
    work = Work(f, run, 'work_a', dispatch)
    assert_dispatch(work)
    _paused_offer(f, run, work.worker, dispatch, STRONG)
    physical(work, pending=work, first=None, label='paused old offer')
    return work


def replace(old):
    work = Work(old.fixture, old.run, 'work_b', _replacement(old.fixture, old.run, old.dispatch))
    assert_dispatch(work)
    return work


def recipient_state(work, label):
    pending, effects = _recipient_rows(work.fixture, work.operation)
    emit(f"RECIPIENT {label}", dict(pending=pending, effects=effects))
    return pending, effects


def expected_physical(pending, first):
    def address(attempt):
        return dict(operation=attempt.operation, attempt=attempt.attempt, **attempt.target)

    return ([] if pending is None else [dict(address(pending), generation=pending.generation)],
            [] if first is None else [address(first)])


def physical(work, *, pending, first, label):
    check(label, recipient_state(work, label), expected_physical(pending, first))


def evidence_body(kind, *, first=None, fence=False, drained=False):
    # An expectation only. Every submitted body comes directly from the recipient.
    return dict(kind=kind, value=None if first is None else first.dispatch['payload'],
                firstAttempt=None if first is None else first.attempt, fence=fence, drained=drained)


def deliver(work, expected, label):
    response = work.fixture.recipient('deliver', attempt=work.attempt)
    emit(f'RECIPIENT {label}', response)
    check(label, response, dict(lost=False, evidence=expected))
    return response['evidence']


def fence(work):
    generation = work.generation + 1
    response = work.fixture.recipient('fence', **work.target, generation=generation)
    emit('RECIPIENT fence', dict(work.target, excludes=work.generation, generation=generation, result=response))
    check('fence above the current generation', response, dict(installed=True))


def join(work, label):
    outcome = work.fixture.recipient('join', **work.target, generation=work.generation)['evidence']
    emit(f'RECIPIENT {label}', dict(work.dispatch, evidence=outcome))
    return outcome


def probe_recipient_close(work):
    # inspect exposes pending/effects but not the target's closed bit. The exact
    # same address/capabilities would hit the duplicate-attempt guard if open.
    try:
        response = work.fixture.recipient('offer', dispatch=work.dispatch, capabilities=STRONG)
    except RuntimeError as exc:
        message = str(exc)
        if not message.startswith("test bridge rejected ") or "'kind': 'protocol'" not in message:
            raise
        return dict(closed=message.endswith("'message': 'target closed or conflicting logical identity'}"),
                    error=message)
    return dict(closed=False, accepted=response)


def settle(work, body, label):
    archived = None
    if body is None:
        result = {'missingEvidence': True}
    else:
        action = 'record_evidence'
        try:
            archived = _record(work.fixture, work.dispatch, body)
            action = 'settle'
            result = _settle(work.fixture, work.worker, work.dispatch, archived)
        except SqlError as exc:
            result = dict(action=action, sqlstate=exc.sqlstate, error=str(exc))
    emit(f'SQL {label}', dict(dispatch=work.dispatch, evidence=archived, body=body, result=result))
    return archived, result


def receipt_row(work, ident, body):
    return dict(operation=work.operation, attempt=work.attempt, evidence=ident, body=body)


def history_link(event):
    return {key: event[key] for key in ('kind', 'actor', 'command', 'operation', 'attempt',
                                        'generation', 'evidence', 'observation')}


def expected_link(work, ident, *, kind, actor, command, observation=None):
    return dict(kind=kind, actor=actor, command=command, operation=work.operation, attempt=work.attempt,
                generation=work.generation, evidence=ident, observation=observation)


def verify_settlement(work, body, settled, snapshot, report, obligation, first=None):
    ident, response = settled
    first_id = None if first is None else first.attempt
    check('settle reply', response, dict(operation=work.operation, report=report,
                                         obligation=obligation, firstAttempt=first_id))
    check('exact archived recipient body',
          [row for row in snapshot['evidenceRecords'] if row['evidence'] == ident],
          [receipt_row(work, ident, body)])
    observation = None if report == 'unknown' else dict(operation=work.operation, report=report, value=body['value'])
    check('evidence and settle history use exact attempt and authority',
          [history_link(event) for event in snapshot['history'] if event['evidence'] == ident],
          [expected_link(work, ident, kind='evidence', actor='receipt', command='record_evidence'),
           expected_link(work, ident, kind='settle', actor=work.worker, command='settle', observation=observation)])
    status = 'settled' if obligation == 'discharged' else 'reconciling'
    operation = _operation(snapshot, work.operation)
    check('durable inspection verdict',
          (operation['report'], operation['obligation'], operation['status'], operation['firstAttempt'],
           snapshot['observations']),
          (report, obligation, status, first_id, [] if observation is None else [observation]))


def expect_report(work, observed, report, obligation, label):
    check(label, observed, dict(operation=work.operation, report=report, obligation=obligation))


def before_join(work, label):
    snapshot = work.snapshot()
    operation = _operation(snapshot, work.operation)
    projection = dict(report=work.report(), status=operation['status'], observations=snapshot['observations'],
                      evidenceRecords=snapshot['evidenceRecords'])
    emit(f'SQL {label}', projection)
    return snapshot, projection['report']


def verify_join(work, evidence, settled, final, before, first):
    report = 'notCommitted' if first is None else 'committed'
    kind = 'joinedNotCommitted' if first is None else 'joinedCommitted'
    check('authoritative fenced and drained outcome', evidence,
          evidence_body(kind, first=first, fence=True, drained=True))
    snapshot, reporter, close_probe, physical_end = final
    verify_settlement(work, evidence, settled, snapshot, report, 'discharged', first)
    expect_report(work, reporter, report, 'discharged', 'independent controller report after join')
    _report(work.fixture, work.operation, report, 'discharged', 'v11-authoritative-report')
    check('recipient separately refuses the same offer as closed', close_probe.get('closed'), True)
    check('recipient effect and drain are unchanged by join', physical_end, expected_physical(None, first))
    check('join records exactly one new evidence body', snapshot['evidenceRecords'][:-1], before['evidenceRecords'])
    check('authoritative join preserves earlier history', snapshot['history'][:len(before['history'])], before['history'])
    check('one new settlement after authoritative join',
          [event['kind'] for event in snapshot['history'][len(before['history']):]], ['evidence', 'settle'])


def finish_join(work, evidence, label):
    result = settle(work, evidence, label)
    snapshot, reporter = before_join(work, f'{label} final')
    close_probe = probe_recipient_close(work) if evidence is not None else dict(closed=False)
    emit(f'RECIPIENT {label} close probe', close_probe)
    physical_end = recipient_state(work, f'{label} physical endpoint')
    return result, (snapshot, reporter, close_probe, physical_end)


def prior_attempt(cut):
    with fresh_fixture() as f:
        old = start(f, 'substrate-prior-attempt')
        held = deliver(old, evidence_body('applied', first=old), 'A receipt held outside PostgreSQL')
        current = replace(old)
        check('offer B', f.recipient('offer', dispatch=current.dispatch, capabilities=STRONG), dict(pending=True))
        physical(current, pending=current, first=old, label='B live after A effect')
        fence(current)
        rejected = deliver(current, evidence_body('rejected', fence=True), 'fenced B rejected')
        physical(current, pending=None, first=old, label='only A applied')
        check('both receipts held', current.snapshot()['evidenceRecords'], [])
        cut.reach('old A applied, higher-generation B rejected, both receipts held', old=old, current=current)
        emit('HELD receipts at prior-attempt cut', dict(old=held, current=rejected))

        outcome = settle(current, rejected, 'B rejection under B authority')
        ambiguous, reporter = before_join(current, 'after B rejection')
        joined = join(current, 'independent join under B authority')
        done, final = finish_join(current, joined, 'B authoritative settlement')

        verify_settlement(current, rejected, outcome, ambiguous, *UNKNOWN)
        expect_report(current, reporter, *UNKNOWN, 'B rejection is not operation-wide absence')
        verify_join(current, joined, done, final, ambiguous, old)


def paired_work(stack, name):
    # Keep both worlds open through projection, controls, and final comparison.
    return {world: start(stack.enter_context(fresh_fixture()), name) for world in ('effect', 'no-effect')}


def readback_race(cut):
    with ExitStack() as stack:
        worlds = paired_work(stack, 'substrate-readback-race')
        absent = {}
        for name, work in worlds.items():
            absent[name] = work.fixture.recipient('readback', **work.target)['evidence']
            emit(f'RECIPIENT {name} live readback', absent[name])
            check(f'{name}: real readback absence', absent[name], evidence_body('readbackAbsent'))
            physical(work, pending=work, first=None, label=f'{name}: offer still live at readback')
            check(f'{name}: readback not ingested', work.snapshot()['evidenceRecords'], [])
        cut.reach('same absence while each exact offered attempt is still deliverable', **worlds)

        live = {}
        for name, work in worlds.items():
            settled = settle(work, absent[name], f'{name} live absence')
            snapshot, reporter = before_join(work, f'{name} after settling absence while live')
            physical(work, pending=work, first=None, label=f'{name}: still live after settling absence')
            live[name] = settled, snapshot, reporter

        after = {}
        for name, work in worlds.items():
            first = work if name == 'effect' else None
            if first is not None:
                deliver(work, evidence_body('applied', first=work), 'later effect receipt held')
            else:
                canceled = work.fixture.recipient('cancel', attempt=work.attempt)
                emit('RECIPIENT later cancel', canceled)
                check('recipient canceled pending no-effect branch', canceled, dict(canceled=True))
            physical(work, pending=None, first=first, label=f'{name}: private branch drained')
            after[name] = before_join(work, f'{name} after private action, before fencing')

        # Obtain both independent public projections before any authoritative join.
        joins = {}
        for name, work in worlds.items():
            fence(work)
            joins[name] = join(work, f'{name} post-fence join')
        finals = {name: finish_join(work, joins[name], f'{name} join')
                  for name, work in worlds.items()}

        check('both readbacks are identical', absent['effect'], absent['no-effect'])
        for name, work in worlds.items():
            settled, snapshot, reporter = live[name]
            verify_settlement(work, absent[name], settled, snapshot, *UNKNOWN)
            expect_report(work, reporter, *UNKNOWN, f'{name}: live readback verdict')
            check(f'{name}: unreported private action leaves PostgreSQL unchanged', after[name], (snapshot, reporter))
            done, final = finals[name]
            verify_join(work, joins[name], done, final, snapshot, work if name == 'effect' else None)


def authoritative_join(cut):
    with ExitStack() as stack:
        worlds = paired_work(stack, 'substrate-authoritative-join')
        applied, pending = worlds['effect'], worlds['no-effect']
        deliver(applied, evidence_body('applied', first=applied), 'prior effect receipt held')
        physical(applied, pending=None, first=applied, label='effect before fence')
        physical(pending, pending=pending, first=None, label='no-effect offer still live before fence')
        before = {name: before_join(work, f'{name} before fencing') for name, work in worlds.items()}
        for snapshot, _ in before.values():
            check('pre-fence evidence held outside PostgreSQL', snapshot['evidenceRecords'], [])

        unfenced = {name: join(work, f'{name} unfenced join control') for name, work in worlds.items()}
        for work in worlds.values():
            fence(work)
        physical(applied, pending=None, first=applied, label='fence does not erase earlier effect')
        physical(pending, pending=pending, first=None, label='fence does not itself drain')
        fenced = {name: before_join(work, f'{name} fenced without forwarded outcomes') for name, work in worlds.items()}
        cut.reach('both fenced; prior effect retained in one world, original offer still live in the other', **worlds)
        premature = join(pending, 'fenced but still live join control')
        deliver(pending, evidence_body('rejected', fence=True), 'delayed delivery rejected after fence')
        physical(pending, pending=None, first=None, label='delayed old attempt drained without effect')
        drained = {name: before_join(work, f'{name} drained before forwarding independent outcomes')
                   for name, work in worlds.items()}

        joins = {name: join(work, f'{name} fenced and drained join') for name, work in worlds.items()}
        finals = {name: finish_join(work, joins[name], f'{name} join')
                  for name, work in worlds.items()}

        check('join without fence unavailable even in the already drained effect world',
              unfenced, {'effect': None, 'no-effect': None})
        check('join while a fenced offer is still live is unavailable', premature, None)
        for name, work in worlds.items():
            snapshot, reporter = before[name]
            expect_report(work, reporter, *UNKNOWN, f'{name}: before fence')
            operation = _operation(snapshot, work.operation)
            check(f'{name}: durable intent remains unreported before fence',
                  (operation['report'], operation['obligation'], operation['status'], operation['firstAttempt'],
                   snapshot['observations']), (*UNKNOWN, 'dispatched', None, []))
            check(f'{name}: fence alone does not inform PostgreSQL', fenced[name], before[name])
            check(f'{name}: external drain alone does not inform PostgreSQL', drained[name], before[name])
            done, final = finals[name]
            verify_join(work, joins[name], done, final, drained[name][0], work if name == 'effect' else None)


def redeem(work, other_attempt, ident, label):
    args = dict(operation=work.operation, generation=work.generation, attempt=other_attempt.attempt, evidence=ident)
    try:
        result = {'accepted': work.fixture.call(work.worker, 'settle', **args)}
    except SqlError as exc:
        result = dict(sqlstate=exc.sqlstate, error=str(exc))
    emit(f'SQL {label}', dict(worker=work.worker, request=args, result=result))
    return result


def retired_receipt(cut):
    with fresh_fixture() as f:
        old = start(f, 'substrate-retired-receipt')
        held = deliver(old, evidence_body('applied', first=old), 'authentic A receipt held')
        current = replace(old)
        physical(current, pending=None, first=old, label='A applied, B dispatched but not offered')
        before, before_report = before_join(current, 'before ingesting the retired receipt')
        check('held receipt not already archived', before['evidenceRecords'], [])
        cut.reach('A physically applied, B owns higher generation, exact A receipt held', old=old, current=current)

        ident = _record(f, old.dispatch, held)
        archived, archive_report = before_join(current, 'A receipt archived under the recipient role')
        stale = redeem(old, old, ident, 'old worker, old token, old attempt and receipt')
        after_stale, stale_report = before_join(current, 'after stale-token redemption')
        wrong = redeem(current, old, ident, 'current worker and token with old attempt and receipt')
        after_wrong, wrong_report = before_join(current, 'after cross-attempt redemption')

        check('offer the exact current B dispatch', f.recipient('offer', dispatch=current.dispatch, capabilities=STRONG),
              dict(pending=True))
        physical(current, pending=current, first=old, label='dedup control B offer')
        deliver(current, evidence_body('deduplicated', first=old), 'B genuinely deduplicates to A')
        physical(current, pending=None, first=old, label='dedup did not apply a second effect')
        fence(current)
        joined = join(current, 'current B authoritative join')
        done, final = finish_join(current, joined, 'current B joins once to a definitive outcome')

        check('exact retired receipt archived', archived['evidenceRecords'], [receipt_row(old, ident, held)])
        check('ingestion appends one old-attempt recipient event',
              [history_link(event) for event in archived['history'][len(before['history']):]],
              [expected_link(old, ident, kind='evidence', actor='receipt', command='record_evidence')])
        check('only archival evidence and its event changed',
              dict(archived, history=archived['history'][:-1], evidenceRecords=[]), before)
        expect_report(current, before_report, *UNKNOWN, 'pre-ingestion verdict')
        expect_report(current, archive_report, *UNKNOWN, 'retired receipt is history, not current authority')
        check('stale token SQLSTATE', stale.get('sqlstate'), '55000')
        check('current token paired with old attempt/evidence SQLSTATE', wrong.get('sqlstate'), '22023')
        check('first refusal does not mutate inspection', (after_stale, stale_report), (archived, archive_report))
        check('second refusal does not mutate inspection', (after_wrong, wrong_report), (after_stale, stale_report))
        verify_join(current, joined, done, final, archived, old)


SCENARIOS = {
    'substrate-prior-attempt': prior_attempt,
    'substrate-readback-race': readback_race,
    'substrate-authoritative-join': authoritative_join,
    'substrate-retired-receipt': retired_receipt,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scenario', required=True, choices=SCENARIOS)
    args = parser.parse_args()
    cut = Cut(args.scenario)
    try:
        if not (BUILD_DIR / 'cmake_install.cmake').is_file():
            raise FileNotFoundError(f'fixture install script missing under {BUILD_DIR}; build the application fixture')
        SCENARIOS[args.scenario](cut)
        if not cut.achieved:
            raise AssertionError('scenario returned without reaching its cut')
    except Exception as exc:
        print(f'{"FAIL" if cut.achieved else "BLOCKED"}: {cut.scenario}: {type(exc).__name__}: {exc}',
              file=sys.stderr, flush=True)
        return 1 if cut.achieved else 78
    print(f'PASS: {cut.scenario}', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
