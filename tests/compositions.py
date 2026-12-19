"""Run the three SQL graphs on one staged build and cross the real recipient boundary."""
import json
from pathlib import Path


DEMOS = Path(__file__).resolve().parent / 'demos'
CAPABILITIES = dict(fenced=True, idempotent=True, readback=True, quiescence=True,
                    cancellation=False, attribution=True)
PRIVATE_FIELDS = {'attempt', 'attempts', 'worker', 'generation', 'recipient', 'key', 'payload',
                  'evidence', 'firstAttempt', 'obligation', 'reservations', 'history', 'operations'}


def _demo(f, name):
    return json.loads(f.sql_file('ctl', DEMOS / f'{name}.sql'))


def _step(f, run, command):
    return f.call('ctl', 'step', run=run, command=command)


def _inspect(f, run):
    return f.call('audit', 'inspect', run=run)


def _keys(value):
    if isinstance(value, dict):
        for key, child in value.items():
            yield key
            yield from _keys(child)
    elif isinstance(value, list):
        for child in value:
            yield from _keys(child)


def _public(f, run, observations):
    public = f.call('ctl', 'view_run', run=run)
    assert not PRIVATE_FIELDS.intersection(_keys(public)), 'public-run-hides-recipient-and-worker-internals'
    assert public['observations'] == observations, 'public-view-only-addressed-observations'
    assert all(type(child) is int for child in public['children']), 'public-children-are-ids-not-peer-state'
    return public


def _blocked(f, run, command):
    snapshot = _inspect(f, run)
    outbound = f.recipient('inspect')
    f.expect('55000', 'ctl', 'step', run=run, command=command)
    assert _inspect(f, run) == snapshot, 'blocked-command-cannot-change-history-or-work'
    assert f.recipient('inspect') == outbound, 'blocked-command-cannot-contact-recipient'


def _dispatch(f, worker, claim, operation, recipient, key, payload):
    assert claim is not None, 'composition-queued-work-is-claimable'
    assert (claim['operation'], claim['worker']) == (operation, worker), 'dispatch-uses-addressed-claim'
    sent = f.call(worker, 'dispatch', operation=operation, generation=claim['generation'])
    assert (sent['operation'], sent['generation'], sent['recipient'], sent['key'], sent['payload']) == (
        operation, claim['generation'], recipient, key, payload), 'dispatch-retains-logical-and-recipient-address'
    assert f.request('status', session=worker)['transaction'] == 'idle', 'dispatch-committed-before-outbound'
    assert f.recipient('offer', dispatch=sent, capabilities=CAPABILITIES)['pending'] is True, 'recipient-offered-intent'
    return sent


def _record_and_settle(f, worker, sent, evidence):
    assert evidence is not None, 'composition-requires-real-recipient-evidence'
    operation, attempt = sent['operation'], sent['attempt']
    evidence_id = f.call('receipt', 'record_evidence', operation=operation, attempt=attempt,
                         evidence=evidence)['evidence']
    settled = f.call(worker, 'settle', operation=operation, attempt=attempt,
                     generation=sent['generation'], evidence=evidence_id)
    return evidence_id, settled


def _close(f, worker, sent, first_attempt):
    address = dict(recipient=sent['recipient'], key=sent['key'])
    generation = sent['generation']
    assert f.recipient('fence', **address, generation=generation + 1)['installed'] is True, 'recipient-fence-installed'
    evidence = f.recipient('join', **address, generation=generation)['evidence']
    assert evidence and evidence['kind'] == 'joinedCommitted', 'recipient-join-after-fence-and-drain'
    evidence_id, settled = _record_and_settle(f, worker, sent, evidence)
    assert (settled['report'], settled['obligation'], settled['firstAttempt']) == (
        'committed', 'discharged', first_attempt), 'joined-settlement-retains-first-physical-applier'
    return evidence_id


def _history(snapshot):
    history = snapshot['history']
    assert history and history[0]['kind'] == 'admit', 'history-starts-with-admission'
    prior = None
    for event in history:
        assert event['prior'] == prior and (prior is None or prior < event['event']), 'causal-prior-chain'
        assert (event['run'], event['revision']) == (snapshot['run'], snapshot['revision']), 'causal-run-revision-pin'
        prior = event['event']
    return history


def _event(history, kind, **links):
    matches = [event for event in history if event['kind'] == kind and
               all(event[key] == value for key, value in links.items())]
    assert len(matches) == 1, ('causal-event-and-links', kind, links, matches)
    return matches[0]['event']


def _effect_history(snapshot, sent, command, worker, evidence_id):
    history = _history(snapshot)
    operation = sent['operation']
    authority = dict(operation=operation, generation=sent['generation'])
    attempt = dict(**authority, attempt=sent['attempt'], obligation=operation)
    effect = _event(history, 'step', actor='ctl', command=command, operation=operation, obligation=operation)
    claim = _event(history, 'claim', actor=worker, **authority)
    dispatch = _event(history, 'dispatch', actor=worker, **attempt)
    ingested = _event(history, 'evidence', actor='receipt', operation=operation, attempt=sent['attempt'],
                      evidence=evidence_id)
    settle = _event(history, 'settle', actor=worker, evidence=evidence_id, **attempt)
    finish = _event(history, 'step', actor='ctl', command='finish')
    assert effect < claim < dispatch < ingested < settle < finish, 'causal-intent-evidence-settlement-order'
    assert next(e['observation'] for e in history if e['event'] == settle) is not None, 'causal-settlement-links-public-observation'
    return history


def _replay(f, run, observations, value):
    before = _inspect(f, run)
    outbound = f.recipient('inspect')
    replay = f.call('audit', 'replay', run=run)
    public = _public(f, run, observations)
    assert before['status'] == public['status'] == 'done' and public['value'] == value, 'composition-public-result'
    assert {k: replay[k] for k in ('run', 'revision', 'observations', 'value')} == dict(
        run=run, revision=before['revision'], observations=observations, value=value), 'replay-reconstructs-recorded-result'
    assert _inspect(f, run) == before, 'replay-does-not-mutate-audit-history'
    assert f.recipient('inspect') == outbound, 'replay-outbound-count-and-effects-unchanged'


def _coding(f):
    demo = _demo(f, 'coding')
    a, b = demo['a']['revision'], demo['b']['revision']
    run, new_run = demo['admitted']['run'], demo['new_run']['run']
    operation = demo['waiting']['operation']
    assert a != b and demo['admitted']['revision'] == a and demo['new_run']['revision'] == b, 'distinct-admission-pins'
    assert demo['planned']['value'] == 'review the example' and demo['waiting']['node'] == 'waiting', 'coding-plan-then-observe'
    assert demo['new_done']['revision'] == b and demo['new_done']['value'] == 'record the revised policy', 'new-run-uses-b'
    assert _public(f, run, [])['revision'] == a, 'waiting-run-keeps-a-after-b-publish'
    _blocked(f, run, 'finish')
    f.expect('42501', 'ctl', 'inspect', run=run)

    payload = {'finding': 'off-by-one in example'}
    sent = _dispatch(f, 'work_a', f.call('work_a', 'claim', operation=operation), operation,
                     'demo.coding.echo', 'demo-coding-review-a', payload)
    _blocked(f, run, 'finish')
    assert f.recipient('deliver', attempt=sent['attempt'])['evidence']['kind'] == 'applied', 'coding-recipient-applies'
    _blocked(f, run, 'finish')  # Physical application alone is not a recorded observation.
    evidence_id = _close(f, 'work_a', sent, sent['attempt'])
    observation = dict(operation=operation, report='committed', value=payload)
    assert _public(f, run, [observation])['node'] == 'waiting', 'observation-enables-but-does-not-execute-edge'
    assert _step(f, run, 'finish')['revision'] == a, 'old-run-executes-a-not-b'
    _effect_history(_inspect(f, run), sent, 'observe', 'work_a', evidence_id)
    _replay(f, run, [observation], 'revise the example')
    _replay(f, new_run, [], 'record the revised policy')
    assert _inspect(f, new_run)['operations'] == [], 'new-revision-has-distinct-no-effect-trace'


def _durable(f):
    demo = _demo(f, 'durable')
    run, operation = demo['admitted']['run'], demo['waiting']['operation']
    outbound = f.recipient('inspect')
    address = ('demo.durable.echo', 'demo-durable-checkpoint', {'checkpoint': 'section-2'})
    first = _dispatch(f, 'work_a', f.call('work_a', 'claim', operation=operation), operation, *address)
    assert f.recipient('deliver', attempt=first['attempt'], loseReceipt=True) == dict(lost=True, evidence=None), 'lost-receipt-after-application'
    checkpoint = _inspect(f, run)
    work, = checkpoint['operations']
    assert work['status'] == 'dispatched' and work['attempts'] == [dict(
        attempt=first['attempt'], generation=first['generation'], worker='work_a')], 'auditor-sees-committed-intent'
    f.kill('work_a')
    assert _inspect(f, run) == checkpoint, 'backend-kill-preserves-committed-intent-and-history'
    f.call('ctl', 'revoke', operation=operation)
    report = f.call('ctl', 'report', operation=operation)
    assert (report['report'], report['obligation']) == ('unknown', 'open'), 'loss-and-revoke-preserve-uncertainty'
    _public(f, run, [])
    _blocked(f, run, 'finish')
    f.expect('55000', 'work_a', 'dispatch', operation=operation, generation=first['generation'])
    retry = _dispatch(f, 'work_b', f.call('work_b', 'claim', operation=operation), operation, *address)
    assert retry['attempt'] != first['attempt'] and retry['generation'] > first['generation'], 'resume-uses-new-attempt-and-authority'
    duplicate = f.recipient('deliver', attempt=retry['attempt'])['evidence']
    assert duplicate['kind'] == 'deduplicated' and duplicate['firstAttempt'] == first['attempt'], 'recipient-deduplicates-retry'
    evidence_id = _close(f, 'work_b', retry, first['attempt'])
    at_recipient = f.recipient('inspect')
    assert at_recipient['calls'] == outbound['calls'] + 6, 'resume-external-call-count'
    assert at_recipient['effects'] == outbound['effects'] + [dict(
        operation=operation, attempt=first['attempt'], recipient=address[0], key=address[1])], 'resume-does-not-repeat-physical-effect'
    assert at_recipient['pending'] == outbound['pending'], 'resume-leaves-no-pending-recipient-attempt'
    _step(f, run, 'finish')
    state = _inspect(f, run)
    work, = state['operations']
    assert work['firstAttempt'] == first['attempt'] and work['status'] == 'settled', 'durable-attribution-survives-resume'
    assert [a['attempt'] for a in work['attempts']] == [first['attempt'], retry['attempt']], 'resume-keeps-both-attempts-on-one-operation'
    history = _effect_history(state, retry, 'checkpoint', 'work_b', evidence_id)
    original = _event(history, 'dispatch', actor='work_a', operation=operation, attempt=first['attempt'],
                      generation=first['generation'], obligation=operation)
    revoke = _event(history, 'revoke', actor='ctl', operation=operation, obligation=operation)
    reclaimed = _event(history, 'claim', actor='work_b', operation=operation, generation=retry['generation'])
    assert original < revoke < reclaimed, 'causal-revocation-before-reclaim'
    _replay(f, run, [dict(operation=operation, report='committed', value=address[2])], 'resumed at section-2')


def _credits(f, parent, children):
    before = _inspect(f, parent)
    held = before['reservations']
    assert before['budget'] == 2 and before['free'] == 0 and [r['child'] for r in held] == sorted(children), 'fork-uses-two-shared-credits'
    assert all(r['parent'] == parent and r['held'] is True for r in held), 'fork-reservations-are-addressed'
    for count, reservation in enumerate(held, 1):
        child, generation = reservation['child'], reservation['generation']
        assert f.call('ctl', 'refund', parent=parent, child=child, generation=generation) == dict(
            released=True, held=False), 'addressed-refund-releases-one-credit'
        after = _inspect(f, parent)
        assert after['free'] == count and sum(r['held'] for r in after['reservations']) == 2 - count, 'shared-credit-conservation'
        _event(_history(after), 'refund', actor='ctl', reservation=dict(child=child, generation=generation))


def _nested(f):
    demo = _demo(f, 'nested')
    root, short = demo['root']['run'], demo['short']['run']
    branch, peer = demo['root_fork']['children']
    left, right = demo['branch_fork']['children']
    revision = demo['definition']['revision']
    _blocked(f, short, 'split')
    limited = _inspect(f, short)
    assert (limited['budget'], limited['free'], limited['children'], limited['reservations']) == (
        1, 1, [], []), 'insufficient-credit-cannot-partially-fork'
    for run in (root, branch, peer, left, right):
        assert _public(f, run, [])['revision'] == revision, 'recursive-children-pin-self-revision'
    for parent, children in ((root, [branch, peer]), (branch, [left, right])):
        state = _inspect(f, parent)
        assert state['children'] == children and state['free'] == 0, 'fork-allocates-bounded-parent-pool'
        f.expect('55000', 'ctl', 'reserve', parent=parent, child=children[0])
        assert _inspect(f, parent) == state, 'competing-reservation-cannot-double-hold'

    operations = [demo['left_wait']['operation'], demo['peer_wait']['operation']]
    assert operations[0] != operations[1], 'competing-assistance-has-distinct-logical-work'
    jobs = [('demo-left', 'work_a', operations[0]), ('demo-peer', 'work_b', operations[1])]
    for job, worker, operation in jobs:
        f.request('queue', job=job, session=worker, method='claim', args=dict(operation=operation))
    sent = []
    for (job, worker, operation), role in zip(jobs, ('left', 'peer')):
        sent.append(_dispatch(f, worker, f.request('collect', job=job), operation, 'demo.nested.echo',
                              f'demo-nested-{role}', {'answer': f'{role} result'}))

    # Finish in reverse order at both fork levels, with left still outstanding.
    assert f.recipient('deliver', attempt=sent[1]['attempt'])['evidence']['kind'] == 'applied', 'peer-recipient-applies'
    peer_evidence = _close(f, 'work_b', sent[1], sent[1]['attempt'])
    _step(f, peer, 'finish')
    _step(f, right, 'finish')
    _public(f, left, [])
    _blocked(f, left, 'finish')
    _blocked(f, branch, 'collect')
    _blocked(f, root, 'collect')
    assert f.recipient('deliver', attempt=sent[0]['attempt'])['evidence']['kind'] == 'applied', 'left-recipient-applies'
    left_evidence = _close(f, 'work_a', sent[0], sent[0]['attempt'])
    _step(f, left, 'finish')
    branch_value = ['left result', 'right result']
    assert _step(f, branch, 'collect')['value'] == branch_value, 'join-orders-leaves-by-spawn-not-completion'
    _step(f, branch, 'finish')
    root_value = [branch_value, 'peer result']
    assert _step(f, root, 'collect')['value'] == root_value, 'join-keeps-nested-addressed-results'
    _step(f, root, 'finish')
    _credits(f, branch, [left, right])
    _credits(f, root, [branch, peer])
    for run, dispatch, worker, evidence_id, role in ((left, sent[0], 'work_a', left_evidence, 'left'),
                                                     (peer, sent[1], 'work_b', peer_evidence, 'peer')):
        _effect_history(_inspect(f, run), dispatch, 'help', worker, evidence_id)
        _replay(f, run, [dict(operation=dispatch['operation'], report='committed', value=dispatch['payload'])],
                f'{role} result')
    _replay(f, branch, [], branch_value)
    _replay(f, root, [], root_value)


def run(f):
    digest = f.binary_digest()
    for demo in (_coding, _durable, _nested):
        assert f.binary_digest() == digest, 'composition-starts-on-same-module-digest'
        demo(f)
        assert f.binary_digest() == digest, 'composition-finishes-on-same-module-digest'
    print(f'composition SQL demos (coding, durable, nested): harness.so sha256={digest}')
