#!/usr/bin/env python3
"""Supplementary loaded cuts for finer-grained source capabilities, not an oracle or scheduler."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests'))
from fixture import DEFAULT_PG_CONFIG, Fixture, SqlError
from runtime_race import STRONG, _claim, _dispatch, _effect, _record, _report, _settle


MAX_BIGINT = (1 << 63) - 1


def send(f, operation, worker, caps):
    d = _dispatch(f, worker, operation, _claim(f, worker, operation))
    assert f.request('status', session=worker)['transaction'] == 'idle'
    assert f.recipient('offer', dispatch=d, capabilities=caps)['pending']
    return d


def address(d):
    return dict(recipient=d['recipient'], key=d['key'])


def settle(f, d, role, evidence):
    return _settle(f, role, d, _record(f, d, evidence))


def readback_and_retry(f):
    for supported in (False, True):
        caps = dict(STRONG, readback=supported, fenced=False, idempotent=False, quiescence=False)
        run, op = _effect(f, f'readback-{supported}', caps)
        if supported:
            # A readback of absence before draining is consistent with late application.
            d = send(f, op, 'work_a', caps)
            absent = f.recipient('readback', **address(d))['evidence']
            assert absent['kind'] == 'readbackAbsent' and not absent['drained']
            assert settle(f, d, 'work_a', absent)['report'] == 'unknown'
        else:
            d = send(f, op, 'work_a', caps)
            assert f.recipient('readback', **address(d)) == dict(evidence=None)
        assert f.recipient('deliver', attempt=d['attempt'], loseReceipt=True) == dict(lost=True, evidence=None)
        f.restart()
        _report(f, op, 'unknown', 'open', 'readback-lost-local-receipt')
        actual = f.recipient('readback', **address(d))['evidence']
        if supported:
            assert actual['kind'] == 'readbackPresent' and actual['firstAttempt'] == d['attempt']
            proved = settle(f, d, 'work_a', actual)
            assert (proved['report'], proved['obligation'], proved['firstAttempt']) == (
                'committed', 'open', d['attempt'])
        else:
            assert actual is None
            _report(f, op, 'unknown', 'open', 'readback-not-promised')

        # Deliberately authorize another attempt against a non-idempotent mock.
        # The product may not silently drop this feasible physical outcome.
        f.call('ctl', 'revoke', operation=op)
        retry = send(f, op, 'work_b', caps)
        assert retry['key'] == d['key'] and retry['attempt'] != d['attempt']
        second = f.recipient('deliver', attempt=retry['attempt'])['evidence']
        assert second['kind'] == 'applied' and second['firstAttempt'] == d['attempt']
        result = settle(f, retry, 'work_b', second)
        assert result['report'] == 'committed' and result['obligation'] == 'open'
        assert result['firstAttempt'] == d['attempt']
        witnessed = [row['attempt'] for row in f.recipient('inspect')['effects'] if row['operation'] == op]
        assert witnessed == [d['attempt'], retry['attempt']]
        trace = f.call('audit', 'inspect', run=run)
        assert len(trace['operations']) == 1 and len(trace['observations']) == 1


def independent_cancellation(f):
    for cancellation, quiescence in ((True, False), (True, True), (False, True)):
        caps = dict(STRONG, cancellation=cancellation, quiescence=quiescence)
        _, op = _effect(f, f'cancel-{cancellation}-{quiescence}', caps)
        d = send(f, op, 'work_a', caps)
        assert f.recipient('cancel', attempt=d['attempt']) == dict(canceled=cancellation)
        _report(f, op, 'unknown', 'open', 'cancellation-alone-is-not-discharge')
        assert f.recipient('join', **address(d), generation=d['generation']) == dict(evidence=None)
        assert f.recipient('fence', **address(d), generation=d['generation'] + 1)['installed']
        if not cancellation:
            assert f.recipient('join', **address(d), generation=d['generation']) == dict(evidence=None)
            rejection = f.recipient('deliver', attempt=d['attempt'])['evidence']
            assert rejection['kind'] == 'rejected' and rejection['fence'] and not rejection['drained']
            assert settle(f, d, 'work_a', rejection)['report'] == 'unknown'
        joined = f.recipient('join', **address(d), generation=d['generation'])['evidence']
        if quiescence:
            assert joined['kind'] == 'joinedNotCommitted' and joined['drained'] and joined['fence']
            assert (closed := settle(f, d, 'work_a', joined))['obligation'] == 'discharged'
            assert closed['report'] == 'notCommitted'
        else:
            assert joined is None
            _report(f, op, 'unknown', 'open', 'drain-without-quiescent-contract-is-not-discharge')
        assert not [r for r in f.recipient('inspect')['effects'] if r['operation'] == op]


def nonwrapping_authority_and_identity(f):
    run, op = _effect(f, 'generation-edge', STRONG)
    owner = _claim(f, 'work_a', op)
    # Administrative fixture injects a boundary state; never a normal client action.
    f.sql('admin', f'UPDATE harness.operation SET generation = {MAX_BIGINT} WHERE id = {op}')
    before = f.call('audit', 'inspect', run=run)
    f.expect('22003', 'ctl', 'revoke', operation=op)
    f.expect('55000', 'work_a', 'dispatch', operation=op, generation=owner['generation'])
    assert f.call('audit', 'inspect', run=run) == before

    run, op = _effect(f, 'terminal-lifetime-key', STRONG)
    d = send(f, op, 'work_a', STRONG)
    assert f.recipient('deliver', attempt=d['attempt'])['evidence']['kind'] == 'applied'
    assert f.recipient('fence', **address(d), generation=d['generation'] + 1)['installed']
    proved = f.recipient('join', **address(d), generation=d['generation'])['evidence']
    assert settle(f, d, 'work_a', proved)['obligation'] == 'discharged'
    assert f.call('ctl', 'step', run=run, command='finish')['status'] == 'done'
    f.restart()
    state = f.call('audit', 'inspect', run=run)
    second = f.call('ctl', 'admit', name='terminal-lifetime-key', input={}, budget=1)['run']
    try:
        f.call('ctl', 'step', run=second, command='send')
    except SqlError as exc:
        assert exc.sqlstate in {'23505', '55000'}, str(exc)
    else:
        raise AssertionError('a closed operation key was reused')
    assert f.call('audit', 'inspect', run=second)['operations'] == []
    assert f.call('audit', 'inspect', run=run) == state
    assert [r['attempt'] for r in f.recipient('inspect')['effects'] if r['operation'] == op] == [d['attempt']]


def addressed_reservation_authority(f):
    def arrow(source, action, target, kind, **fields):
        return {'from': source, 'command': action, 'to': target, 'kind': kind, **fields}

    def step(run, cmd):
        return f.call('ctl', 'step', run=run, command=cmd)

    child_rev = f.call('ctl', 'publish', name='credit-child', definition=dict(start='start', edges=[
        arrow('start', 'send', 'wait', 'effect', recipient='sim', payload={'value': 'addressed'},
              capabilities=STRONG),
        arrow('wait', 'finish', 'done', 'finish', value='child completed'),
    ]))['revision']
    f.call('ctl', 'publish', name='credit-parent', definition=dict(start='start', edges=[
        arrow('start', 'spawn', 'wait', 'fork', children=[dict(revision=child_rev, input={})]),
        arrow('wait', 'collect', 'done', 'join'),
    ]))
    parent = f.call('ctl', 'admit', name='credit-parent', input={}, budget=1)['run']
    child, = step(parent, 'spawn')['children']
    pair = dict(parent=parent, child=child)
    parent_view = lambda: f.call('audit', 'inspect', run=parent)
    child_view = lambda: f.call('audit', 'inspect', run=child)
    old = parent_view()['reservations'][0]['generation']
    op = step(child, 'send')['operation']
    assert f.call('ctl', 'refund', **pair, generation=old) == dict(released=True, held=False)
    assert f.call('work_a', 'claim', operation=op) is None
    assert f.call('work_a', 'claim') is None
    f.expect('55000', 'ctl', 'step', run=child, command='finish')
    new = f.call('ctl', 'reserve', **pair)['generation']
    claim = _claim(f, 'work_a', op)
    assert new > old and child_view()['operations'][0]['claimCreditGeneration'] == new
    assert parent_view()['free'] == 0
    assert f.call('ctl', 'refund', **pair, generation=old) == dict(released=False, held=True)
    assert f.call('ctl', 'refund', **pair, generation=new)['released']
    f.expect('55000', 'work_a', 'dispatch', operation=op, generation=claim['generation'])
    third = f.call('ctl', 'reserve', **pair)['generation']
    assert third > new
    f.expect('55000', 'work_a', 'dispatch', operation=op, generation=claim['generation'])
    f.call('ctl', 'revoke', operation=op)
    d = send(f, op, 'work_b', STRONG)
    assert child_view()['history'][-1]['incomingCreditGeneration'] == third
    assert f.call('ctl', 'refund', **pair, generation=third)['released']
    assert parent_view()['free'] == 1
    _report(f, op, 'unknown', 'open', 'refund-is-not-recipient-quiescence')
    f.expect('55000', 'ctl', 'step', run=child, command='finish')
    f.expect('55000', 'ctl', 'step', run=parent, command='collect')
    f.restart()
    assert f.recipient('deliver', attempt=d['attempt'])['evidence']['kind'] == 'applied'
    assert f.recipient('fence', **address(d), generation=d['generation'] + 1)['installed']
    ack = f.recipient('join', **address(d), generation=d['generation'])['evidence']
    result = settle(f, d, 'work_b', ack)
    assert result['report'] == 'committed' and result['obligation'] == 'discharged'
    assert child_view()['history'][-1]['incomingCreditGeneration'] == third
    f.call('ctl', 'reserve', **pair)
    assert step(child, 'finish')['status'] == 'done'
    assert step(parent, 'collect')['value'] == ['child completed']


def selected_child_result(f):
    edge = lambda node, cmd, next_node, kind, **fields: {
        'from': node, 'command': cmd, 'to': next_node, 'kind': kind, **fields,
    }
    f.call('ctl', 'publish', name='select-result', definition=dict(start='start', edges=[
        edge('start', 'compete', 'choose', 'fork', children=[dict(revision='self', input={'side': side})
                                                             for side in ('left', 'right')]),
        edge('start', 'ready', 'done', 'finish', value='result'),
        edge('choose', 'select', 'chosen', 'finish', value='left',
             **{'when': '$.children[0].status == "done" && $.children[1].status != "done"'}),
        edge('choose', 'select', 'chosen', 'finish', value='right',
             **{'when': '$.children[1].status == "done" && $.children[0].status != "done"'}),
    ]))
    for index, winner in enumerate(('left', 'right')):
        parent = f.call('ctl', 'admit', name='select-result', input={}, budget=2)['run']
        children = f.call('ctl', 'step', run=parent, command='compete')['children']
        f.expect('55000', 'ctl', 'step', run=parent, command='select')
        f.call('ctl', 'step', run=children[index], command='ready')
        assert f.call('ctl', 'step', run=parent, command='select')['value'] == winner
        f.call('ctl', 'step', run=children[1-index], command='ready')
        f.expect('55000', 'ctl', 'step', run=parent, command='select')
        assert f.call('audit', 'replay', run=parent)['value'] == winner


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pg-config', type=Path, default=DEFAULT_PG_CONFIG)
    parser.add_argument('--build-dir', type=Path, default=ROOT / 'build')
    parser.add_argument('--keep', action='store_true')
    args = parser.parse_args()
    with Fixture(args.pg_config, args.build_dir, keep=args.keep) as f:
        for probe in (readback_and_retry, independent_cancellation, nonwrapping_authority_and_identity,
                      addressed_reservation_authority, selected_child_result):
            probe(f)
            print(f'PASS loaded contract cut: {probe.__name__}', flush=True)


if __name__ == '__main__':
    main()
