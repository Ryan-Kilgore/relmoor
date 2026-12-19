"""Bounded PostgreSQL stress workload with fixed seed and explicit transaction barriers."""
from random import Random


SEED = 0xC03
ROUNDS = 24
RESTART_ROUND = 11
BACKEND_KILL_ROUNDS = (3, 11, 19)
CAPABILITIES = dict(fenced=True, idempotent=True, readback=True, quiescence=True,
                    cancellation=False, attribution=True)


def _mail(f, session, mailbox, command, expectation, ident=None):
    args = dict(mailbox=mailbox, command=command)
    if ident is not None:
        args['id'] = ident
    outcome = f.call(session, 'mail', **args)
    _mail_observation(outcome, command, ident, expectation)
    return outcome['store']


def _mail_observation(outcome, command, ident, expectation):
    if command == 'withdraw':
        expected = dict(tag='withdraw', result=expectation)
    elif command in ('work', 'cancel'):
        expected = dict(tag='environment', event=dict(tag='arrive', item=dict(tag=command, id=ident)),
                        result=expectation)
    else:
        expected = dict(tag='environment', event=dict(tag=command), result=expectation)
    assert outcome['observation'] == expected, ('stress-mailbox-expected-observation', command, expected, outcome)


def _fill(f, mailbox, index, ids):
    first, withdraw, third, excess = ids
    _mail(f, 'ctl', mailbox, 'work', 'accepted', first)
    _mail(f, 'stress_ctl', mailbox, 'work', 'accepted', withdraw)
    f.request('begin', session='ctl')
    pending = _mail(f, 'ctl', mailbox, 'work', 'accepted', third)
    visible = f.call('stress_ctl', 'mail_view', mailbox=mailbox)
    assert visible['queue'] == [dict(tag='work', id=i) for i in ids[:2]], 'stress-uncommitted-admission-invisible'
    job = f'stress-mail-{index}'
    f.request('queue', job=job, session='stress_ctl', method='mail',
              args=dict(mailbox=mailbox, command='work', id=excess))
    f.request('commit', session='ctl')
    contender = f.request('collect', job=job)
    _mail_observation(contender, 'work', excess, 'refused')
    assert contender['store'] == pending, 'stress-competitors-cannot-use-cancel-reserve'
    full = _mail(f, 'stress_ctl', mailbox, 'cancel', 'accepted', first)
    queue = [dict(tag='work', id=i) for i in ids[:3]] + [dict(tag='cancel', id=first)]
    assert full['queue'] == queue, 'stress-full-queue-keeps-fifo-and-reserve'
    assert _mail(f, 'ctl', mailbox, 'cancel', 'refused', excess) == full, 'stress-cancellation-capacity-is-bounded'
    return full


def _drain(f, mailbox, ids, full, totals):
    first, withdraw, third, _ = ids
    withdrawn = _mail(f, 'ctl', mailbox, 'withdraw', True, withdraw)
    assert withdrawn['queue'] == [full['queue'][i] for i in (0, 2, 3)], 'stress-withdrawal-touches-only-addressed-work'
    _mail(f, 'stress_ctl', mailbox, 'service', dict(tag='processed', id=first))
    _mail(f, 'ctl', mailbox, 'service', dict(tag='processed', id=third))
    _mail(f, 'stress_ctl', mailbox, 'service', dict(tag='tooLate', id=first))
    empty = _mail(f, 'ctl', mailbox, 'service', 'empty')
    assert empty == dict(queue=[], processed=[third, first, *full['processed']],
                         withdrawn=[withdraw, *full['withdrawn']]), 'stress-service-is-fifo-and-durable'
    assert (len(empty['processed']), len(empty['withdrawn'])) == totals, 'stress-bounded-mailbox-counts'


def _claim(f, run, operation, index, leader, contender):
    f.request('begin', session=leader)
    tentative = f.call(leader, 'claim', operation=operation)
    assert tentative and tentative['worker'] == leader and tentative['operation'] == operation, 'stress-claim-address'
    visible, = f.call('audit', 'inspect', run=run)['operations']
    assert visible['status'] == 'queued' and visible['worker'] is None, 'stress-uncommitted-claim-invisible'
    if index in BACKEND_KILL_ROUNDS:
        f.kill(leader)
        winner = f.call(contender, 'claim', operation=operation)
        assert winner and winner['worker'] == contender and winner['operation'] == operation, 'stress-killed-claim-rolls-back'
    else:
        job = f'stress-claim-{index}'
        f.request('queue', job=job, session=contender, method='claim', args=dict(operation=operation))
        f.request('commit', session=leader)
        assert f.request('collect', job=job) is None, 'stress-committed-claim-excludes-competitor'
        winner = tentative
    state = f.call('audit', 'inspect', run=run)
    work, = state['operations']
    assert (work['operation'], work['worker'], work['generation'], work['status'], work['attempts']) == (
        operation, winner['worker'], winner['generation'], 'claimed', []), 'stress-single-durable-claim'
    assert sum(e['kind'] == 'claim' for e in state['history']) == 1, 'stress-only-winning-claim-enters-history'
    return winner, state


def _finish(f, claim, recipient, key, payload):
    worker = claim['worker']
    authority = dict(operation=claim['operation'], generation=claim['generation'])
    sent = f.call(worker, 'dispatch', **authority)
    assert (sent['operation'], sent['generation'], sent['recipient'], sent['key'], sent['payload']) == (
        claim['operation'], claim['generation'], recipient, key, payload), 'stress-dispatch-address'
    assert f.request('status', session=worker)['transaction'] == 'idle', 'stress-no-transaction-during-outbound'
    assert f.recipient('offer', dispatch=sent, capabilities=CAPABILITIES)['pending'] is True, 'stress-offer'
    delivery = f.recipient('deliver', attempt=sent['attempt'])
    assert not delivery['lost'] and delivery['evidence']['kind'] == 'applied', 'stress-delivery'
    assert f.recipient('fence', recipient=recipient, key=key, generation=sent['generation'] + 1)['installed'] is True, 'stress-fence'
    evidence = f.recipient('join', recipient=recipient, key=key, generation=sent['generation'])['evidence']
    assert evidence and evidence['kind'] == 'joinedCommitted', 'stress-drained-join'
    record = f.call('receipt', 'record_evidence', operation=sent['operation'], attempt=sent['attempt'], evidence=evidence)
    settled = f.call(worker, 'settle', **authority, attempt=sent['attempt'], evidence=record['evidence'])
    assert (settled['report'], settled['obligation'], settled['firstAttempt']) == (
        'committed', 'discharged', sent['attempt']), 'stress-settled-once'
    return dict(operation=sent['operation'], attempt=sent['attempt'], recipient=recipient, key=key)


def run(f):
    rng = Random(SEED)
    recipient = 'stress.echo'
    f.request('connect', session='stress_ctl', role='ctl')
    mailbox = f.call('ctl', 'mail_open', capacity=4, reserve=1)['mailbox']
    before_recipient = f.recipient('inspect')
    claims = []
    for index in range(ROUNDS):
        ids = list(range(index * 4, (index + 1) * 4))
        rng.shuffle(ids)
        payload = dict(sample=rng.getrandbits(32))
        leader, contender = ('work_a', 'work_b') if rng.getrandbits(1) else ('work_b', 'work_a')
        key = f'stress-{index}'
        f.call('ctl', 'publish', name='stress', definition=dict(start='start', edges=[
            {'from': 'start', 'to': 'waiting', 'command': 'send', 'kind': 'effect', 'recipient': recipient,
             'key': key, 'payload': payload, 'capabilities': CAPABILITIES},
            {'from': 'waiting', 'to': 'done', 'command': 'finish', 'kind': 'finish',
             'when': 'exists($.observations[*] ? (@.report == "committed"))'},
        ]))
        run = f.call('ctl', 'admit', name='stress', input=payload, budget=0)['run']
        operation = f.call('ctl', 'step', run=run, command='send')['operation']
        claim, snapshot = _claim(f, run, operation, index, leader, contender)
        claims.append((run, claim, snapshot, key, payload))
        full = _fill(f, mailbox, index, ids)
        if index == RESTART_ROUND:
            f.restart()
            assert f.call('stress_ctl', 'mail_view', mailbox=mailbox) == full, 'stress-full-mailbox-survives-immediate-server-stop'
            for claimed_run, _, history, _, _ in claims:
                assert f.call('audit', 'inspect', run=claimed_run) == history, 'stress-claims-survive-immediate-server-stop'
        _drain(f, mailbox, ids, full, (2 * (index + 1), index + 1))

    effects = []
    assert len({claim['operation'] for _, claim, _, _, _ in claims}) == ROUNDS, 'stress-one-operation-per-run'
    for run_id, claim, _, key, payload in claims:
        effects.append(_finish(f, claim, recipient, key, payload))
        finished = f.call('ctl', 'step', run=run_id, command='finish')
        assert finished['status'] == 'done' and finished['observations'] == [dict(
            operation=claim['operation'], report='committed', value=payload)], 'stress-finished-addressed-run'
    after_recipient = f.recipient('inspect')
    assert after_recipient == dict(calls=before_recipient['calls'] + 4 * ROUNDS,
                                   effects=before_recipient['effects'] + effects,
                                   pending=before_recipient['pending']), 'stress-outbound-and-physical-effect-counts'
    f.request('disconnect', session='stress_ctl')
    print(f'postgres stress: seed={SEED:#x} rounds={ROUNDS} claims={ROUNDS} '
          f'backend_kills={len(BACKEND_KILL_ROUNDS)} immediate_restarts=1 '
          f'mail_processed={2 * ROUNDS} mail_withdrawn={ROUNDS} physical_effects={len(effects)}')
