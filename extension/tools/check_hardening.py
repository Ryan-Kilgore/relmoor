#!/usr/bin/env python3
"""Execute focused Phase 6 review cases on the loaded extension, outside frozen acceptance."""
import argparse
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests'))
from fixture import DEFAULT_PG_CONFIG, Fixture, SqlError
from runtime_race import STRONG, _claim, _dispatch, _effect, _record, _settle


class ReviewFailure(AssertionError):
    pass


def denied(f, sqlstate, session, method, **arguments):
    try:
        f.call(session, method, **arguments)
    except SqlError as exc:
        if exc.sqlstate != sqlstate:
            raise
    else:
        raise ReviewFailure(f'{method}: expected {sqlstate}, call committed')


def stable_registration(f):
    registration = dict(role='work_a', kind='worker')
    assert f.call('admin', 'access', **registration) == registration
    run, operation = _effect(f, 'registration-proof', STRONG)
    claim = _claim(f, 'work_a', operation)
    state = f.call('audit', 'inspect', run=run)
    denied(f, '55000', 'admin', 'access', role='work_a', kind='recipient')
    assert f.call('audit', 'inspect', run=run) == state
    _dispatch(f, 'work_a', operation, claim)


def consistent_attribution(f):
    run, operation = _effect(f, 'attribution-proof', STRONG)
    a = _dispatch(f, 'work_a', operation, _claim(f, 'work_a', operation))
    f.recipient('offer', dispatch=a, capabilities=STRONG)
    lost = f.recipient('deliver', attempt=a['attempt'], loseReceipt=True)
    assert lost == dict(lost=True, evidence=None)
    f.call('ctl', 'revoke', operation=operation)
    b = _dispatch(f, 'work_b', operation, _claim(f, 'work_b', operation))
    f.recipient('offer', dispatch=b, capabilities=STRONG)
    receipt = f.recipient('deliver', attempt=b['attempt'])['evidence']
    assert receipt['kind'] == 'deduplicated' and receipt['firstAttempt'] == a['attempt']
    start = f.call('audit', 'inspect', run=run)
    for malformed in (dict(receipt, firstAttempt=b['attempt']), dict(receipt, kind='applied')):
        denied(f, '22023', 'receipt', 'record_evidence', operation=operation,
               attempt=b['attempt'], evidence=malformed)
        assert f.call('audit', 'inspect', run=run) == start
    settled = _settle(f, 'work_b', b, _record(f, b, receipt))
    assert settled['firstAttempt'] == a['attempt'] and settled['obligation'] == 'open'


def guarded_child(f):
    def edge(node, cmd, then, kind, **fields):
        return {'from': node, 'command': cmd, 'to': then, 'kind': kind, **fields}

    def step(run, command, session='ctl'):
        return f.call(session, 'step', run=run, command=command)

    def history(run):
        return f.call('audit', 'inspect', run=run)['history']

    def pair():
        run = f.call('ctl', 'admit', name='guard-parent', input={}, budget=1)['run']
        child, = step(run, 'spawn')['children']
        return run, child

    child_rev = f.call('ctl', 'publish', name='guard-child', definition=dict(start='before', edges=[
        edge('before', 'prepare', 'ready', 'move', value='ready'),
        edge('ready', 'finish', 'done', 'finish', value='done'),
    ]))['revision']
    f.call('ctl', 'publish', name='guard-parent', definition=dict(start='before', edges=[
        edge('before', 'spawn', 'waiting', 'fork', children=[dict(revision=child_rev, input={})]),
        edge('waiting', 'use', 'after', 'effect', recipient='sim', payload='example', capabilities=STRONG,
             **{'when': '$.children[0].status == "running" && $.children[0].value == "ready"'}),
    ]))
    f.request('connect', session='peer', role='ctl')
    run, child = pair()
    step(child, 'prepare', 'peer')
    f.sql('ctl', 'BEGIN ISOLATION LEVEL REPEATABLE READ')
    assert f.call('ctl', 'view_run', run=child)['status'] == 'running'
    before = f.call('audit', 'inspect', run=run)
    step(child, 'finish', 'peer')
    try:
        denied(f, '40001', 'ctl', 'step', run=run, command='use')
    finally:
        f.request('rollback', session='ctl')
    assert f.call('audit', 'inspect', run=run) == before
    denied(f, '55000', 'ctl', 'step', run=run, command='use')

    run, child = pair()
    f.request('begin', session='peer')
    step(child, 'prepare', 'peer')
    f.request('queue', job='dependent-guard', session='ctl', method='step', args=dict(run=run, command='use'))
    deadline = monotonic() + 5
    blocked = False
    while monotonic() < deadline:
        check = f.sql('admin', f"SELECT {f.pids['peer']} = ANY(pg_blocking_pids({f.pids['ctl']}))")
        if check['rows'] == [['t']]:
            blocked = True
            break
        active = f.sql('admin', f"SELECT state,query FROM pg_stat_activity WHERE pid={f.pids['ctl']}")['rows']
        if active and active[0][0] == 'idle' and active[0][1].startswith('SELECT harness.step('):
            break
    f.request('commit', session='peer')
    if not blocked:
        try:
            f.request('collect', job='dependent-guard')
        except SqlError as exc:
            if exc.sqlstate != '55000':
                raise
        raise ReviewFailure('guard did not wait for its in-flight child projection')
    assert f.request('collect', job='dependent-guard')['operation'] > 0
    prepared = history(child)[-1]
    used = history(run)[-1]
    assert prepared['command'] == 'prepare' and prepared['valueAfter'] == 'ready'
    assert prepared['statusAfter'] == 'running' and used['command'] == 'use'
    assert used['childBasis'] == [dict(run=child, event=prepared['event'])]
    assert 'childBasis' not in f.call('ctl', 'view_run', run=run)
    step(child, 'finish', 'peer')
    f.restart()
    assert history(run)[-1] == used and history(child)[-2] == prepared
    assert f.call('ctl', 'view_run', run=child)['value'] == 'done'


def mailbox_audit(f):
    box = f.call('ctl', 'mail_open', capacity=1, reserve=1)['mailbox']
    public = lambda: f.call('ctl', 'mail_view', mailbox=box)
    audit = lambda: f.call('audit', 'inspect', mailbox=box)
    f.call('ctl', 'mail', mailbox=box, command='cancel', id=7)
    before = audit()
    f.request('begin', session='ctl')
    late = f.call('ctl', 'mail', mailbox=box, command='service')
    assert audit() == before
    f.request('rollback', session='ctl')
    assert audit() == before
    assert f.call('ctl', 'mail', mailbox=box, command='service') == late
    f.restart()
    after = audit()
    assert after['store'] == public() == dict(queue=[], processed=[], withdrawn=[])
    assert (after.get('capacity'), after.get('reserve')) == (1, 1), 'mailbox-audit-admission-limits'
    assert [e['command'] for e in after['history']] == ['cancel', 'service']
    assert all(e['actor'] == 'ctl' for e in after['history'])
    assert [e.get('target') for e in after['history']] == [7, None], 'mailbox-audit-target'
    assert after['history'][-1]['observation'] == late['observation']
    assert late['observation']['result'] == dict(tag='tooLate', id=7)
    denied(f, '42501', 'ctl', 'inspect', mailbox=box)

    box = f.call('ctl', 'mail_open', capacity=2, reserve=0)['mailbox']
    for n in (7, 8):
        f.call('ctl', 'mail', mailbox=box, command='work', id=n)
    withdrew = f.call('ctl', 'mail', mailbox=box, command='withdraw', id=8)
    assert withdrew['observation'] == dict(tag='withdraw', result=True)
    event = audit()['history'][-1]
    assert (event['command'], event.get('target'), event['observation']) == (
        'withdraw', 8, withdrew['observation']), 'mailbox-audit-direct-withdrawal-target'


def mailbox_noop_audit(f):
    box = f.call('ctl', 'mail_open', capacity=2, reserve=1)['mailbox']

    def mail(command, target=None):
        args = {} if target is None else dict(id=target)
        return f.call('ctl', 'mail', mailbox=box, command=command, **args)

    def audit():
        return f.call('audit', 'inspect', mailbox=box)

    def environment(event, result):
        return dict(tag='environment', event=event, result=result)

    def arrival(kind, target, result):
        return environment(dict(tag='arrive', item=dict(tag=kind, id=target)), result)

    first = mail('work', 7)
    before = audit()
    f.request('begin', session='ctl')
    refused = mail('work', 8)
    assert refused == dict(observation=arrival('work', 8, 'refused'), store=first['store'])
    assert audit() == before, 'mailbox-audit-uncommitted-refusal-hidden'
    f.request('rollback', session='ctl')
    assert audit() == before, 'mailbox-audit-refusal-rollback'

    decisions = [
        ('work', 9, arrival('work', 9, 'refused')),
        ('cancel', 7, arrival('cancel', 7, 'accepted')),
        ('cancel', 8, arrival('cancel', 8, 'refused')),
        ('withdraw', 9, dict(tag='withdraw', result=False)),
        ('defer', None, environment(dict(tag='defer'), 'deferred')),
        ('service', None, environment(dict(tag='service'), dict(tag='processed', id=7))),
        ('service', None, environment(dict(tag='service'), dict(tag='tooLate', id=7))),
        ('service', None, environment(dict(tag='service'), 'empty')),
    ]
    f.request('begin', session='ctl')
    for command, target, observation in decisions:
        assert mail(command, target)['observation'] == observation
    assert audit() == before, 'mailbox-audit-uncommitted-decisions-hidden'
    f.request('commit', session='ctl')
    f.restart()
    after = audit()
    history = [(e['command'], e['target'], e['observation']) for e in after['history']]
    assert history == [('work', 7, arrival('work', 7, 'accepted')), *decisions], (
        'mailbox-audit-complete-observations', history)
    assert all(e['actor'] == 'ctl' for e in after['history'])
    assert after['store'] == dict(queue=[], processed=[7], withdrawn=[])


CASES = (stable_registration, consistent_attribution, guarded_child, mailbox_audit, mailbox_noop_audit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pg-config', type=Path, default=DEFAULT_PG_CONFIG)
    parser.add_argument('--build-dir', type=Path, default=ROOT / 'build')
    parser.add_argument('--case', choices=[case.__name__ for case in CASES])
    parser.add_argument('--keep', action='store_true')
    args = parser.parse_args()
    with Fixture(args.pg_config, args.build_dir, keep=args.keep) as f:
        print(f'loaded hardening review harness.so sha256={f.binary_digest()}', flush=True)
        for case in CASES:
            if args.case is None or args.case == case.__name__:
                try:
                    case(f)
                except ReviewFailure as exc:
                    print(f'FAIL {case.__name__}: {exc}', file=sys.stderr)
                    return 1
                print(f'PASS hardening review: {case.__name__}', flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
