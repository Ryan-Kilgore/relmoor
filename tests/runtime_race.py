"""Real-backend race, recovery, and external-recipient obligations."""
from time import monotonic

from fixture import SqlError


STRONG = dict(fenced=True, idempotent=True, readback=True, quiescence=True,
              cancellation=True, attribution=True)
UNFENCED = dict(STRONG, fenced=False)


def _effect(f, name, capabilities, with_child=False, automatic_key=False):
    effect = {
        'from': 'start', 'command': 'send', 'to': 'waiting', 'kind': 'effect',
        'recipient': 'sim', 'payload': {'case': name},
        'capabilities': capabilities,
    }
    if not automatic_key:
        effect['key'] = name
    definition = {'start': 'start', 'edges': [
        effect, {'from': 'waiting', 'command': 'finish', 'to': 'done', 'kind': 'finish'},
    ]}
    if with_child:
        effect['from'] = 'ready'
        definition['edges'].append({'from': 'start', 'command': 'fork', 'to': 'ready', 'kind': 'fork',
                                    'children': [{'revision': 'self', 'input': {}}]})
        definition['edges'].append({'from': 'start', 'command': 'finish', 'to': 'done', 'kind': 'finish'})
    f.call('ctl', 'publish', name=name, definition=definition)
    run = f.call('ctl', 'admit', name=name, input={}, budget=1)['run']
    if with_child:
        assert len(f.call('ctl', 'step', run=run, command='fork')['children']) == 1
    return run, f.call('ctl', 'step', run=run, command='send')['operation']


def _snapshot(f, run):
    return f.call('audit', 'inspect', run=run)


def _operation(snapshot, operation):
    operations = snapshot['operations']
    assert len(operations) == 1 and operations[0]['operation'] == operation, 'runtime-one-logical-operation'
    return operations[0]


def _claim(f, worker, operation):
    claim = f.call(worker, 'claim', operation=operation)
    assert claim is not None and claim['operation'] == operation, 'runtime-claim-available'
    return claim


def _dispatch(f, worker, operation, claim):
    sent = f.call(worker, 'dispatch', operation=operation, generation=claim['generation'])
    assert (sent['operation'], sent['generation']) == (operation, claim['generation']), 'runtime-dispatch-authority'
    return sent


def _record(f, dispatch, evidence):
    assert evidence is not None, 'runtime-recipient-evidence-present'
    return f.call('receipt', 'record_evidence', operation=dispatch['operation'],
                  attempt=dispatch['attempt'], evidence=evidence)['evidence']


def _settle(f, worker, dispatch, evidence):
    return f.call(worker, 'settle', operation=dispatch['operation'], generation=dispatch['generation'],
                  attempt=dispatch['attempt'], evidence=evidence)


def _report(f, operation, report, obligation, name):
    result = f.call('ctl', 'report', operation=operation)
    assert (result['report'], result['obligation']) == (report, obligation), name


def _recipient_rows(f, operation):
    status = f.recipient('inspect')
    return tuple([row for row in status[kind] if row['operation'] == operation]
                 for kind in ('pending', 'effects'))


def _paused_offer(f, run, worker, dispatch, capabilities):
    operation = dispatch['operation']
    attempt = dispatch['attempt']
    committed = _operation(_snapshot(f, run), operation)
    assert any((a['attempt'], a['generation']) == (attempt, dispatch['generation'])
               for a in committed['attempts']), 'runtime-intent-visible-before-offer'
    assert f.request('status', session=worker)['transaction'] == 'idle', 'runtime-idle-before-recipient-call'
    assert f.recipient('offer', dispatch=dispatch, capabilities=capabilities)['pending'], 'runtime-offer-paused'
    pending, effects = _recipient_rows(f, operation)
    assert [a['attempt'] for a in pending] == [attempt] and not effects, 'runtime-paused-offer-has-no-effect'
    assert f.request('status', session=worker)['transaction'] == 'idle', 'runtime-no-transaction-during-paused-work'
    assert _operation(_snapshot(f, run), operation) == committed, 'runtime-paused-intent-remains-visible'


def _deny_sql(f, role, sql, name):
    try:
        f.sql(role, sql)
    except SqlError as exc:
        assert exc.sqlstate == '42501', name
    else:
        raise AssertionError(name)


def _submitted(f, worker, method):
    deadline = monotonic() + 5
    while monotonic() < deadline:
        rows = f.sql('admin', f"SELECT query FROM pg_stat_activity WHERE pid = {f.pids[worker]}")['rows']
        if rows and rows[0][0].startswith(f'SELECT harness.{method}('):
            return
    raise AssertionError(f'runtime-{worker}-did-not-enter-{method}')


def _concurrent_claim(f):
    backends = [f.sql(role, 'SELECT pg_backend_pid(), session_user')['rows'][0]
                for role in ('work_a', 'work_b', 'audit')]
    assert len({pid for pid, _ in backends}) == 3, 'runtime-worker-and-observer-backends-distinct'
    assert [role for _, role in backends] == ['work_a', 'work_b', 'audit'], 'runtime-separate-login-authority'
    run, operation = _effect(f, 'runtime-race', STRONG)
    baseline = _snapshot(f, run)
    f.request('begin', session='work_a')
    f.request('begin', session='work_b')
    winner = _claim(f, 'work_a', operation)
    assert _snapshot(f, run) == baseline, 'runtime-uncommitted-claim-invisible'
    f.request('queue', job='runtime-claim-contender', session='work_b',
              method='claim', args={'operation': operation})
    _submitted(f, 'work_b', 'claim')
    # Collecting first could deadlock the schedule if the contender waits on the winner.
    winner_commit = f.request('commit', session='work_a')
    assert winner_commit['tag'] == 'COMMIT', 'runtime-winner-commit'
    contender = f.request('collect', job='runtime-claim-contender')
    contender_commit = f.request('commit', session='work_b')
    assert contender_commit['tag'] == 'COMMIT', 'runtime-contender-commit'
    assert contender is None, 'runtime-concurrent-claim-single-winner'
    durable = _snapshot(f, run)
    claimed = _operation(durable, operation)
    assert (claimed['worker'], claimed['generation']) == (winner['worker'], winner['generation']), 'runtime-winner-durable'
    f.expect('42501', 'work_b', 'dispatch', operation=operation, generation=winner['generation'])
    f.expect('42501', 'outsider', 'report', operation=operation)
    _deny_sql(f, 'outsider', f"SELECT harness.report('{{\"operation\":{operation}}}'::jsonb)",
              'runtime-outsider-direct-sql-denied')
    tables = f.sql('admin', "SELECT c.relname FROM pg_catalog.pg_class c "
                   "JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace "
                   "WHERE n.nspname = 'harness' AND c.relkind IN ('r', 'p') ORDER BY c.relname")['rows']
    assert tables, 'runtime-private-tables-exist'
    table = tables[0][0].replace('"', '""')
    _deny_sql(f, 'work_a', f'SELECT * FROM harness."{table}"', 'runtime-private-table-denied')
    assert _snapshot(f, run) == durable, 'runtime-wrong-authority-no-effects'
    repeated = f.call('ctl', 'admit', name='runtime-race', input={}, budget=1)['run']
    before = _snapshot(f, repeated)
    try:
        f.call('ctl', 'step', run=repeated, command='send')
    except SqlError as exc:
        assert exc.sqlstate in {'23505', '55000'}, 'runtime-key-reuse-rejected-by-identity-guard'
    else:
        raise AssertionError('runtime-key-reuse-cannot-allocate-new-operation')
    assert _snapshot(f, repeated) == before and _snapshot(f, run) == durable, 'runtime-key-reuse-no-effects'

    _, first = _effect(f, 'runtime-owned-key', STRONG, automatic_key=True)
    second_run = f.call('ctl', 'admit', name='runtime-owned-key', input={}, budget=1)['run']
    second = f.call('ctl', 'step', run=second_run, command='send')['operation']
    x = _dispatch(f, 'work_a', first, _claim(f, 'work_a', first))
    y = _dispatch(f, 'work_b', second, _claim(f, 'work_b', second))
    assert x['operation'] != y['operation'] and x['key'] != y['key'], 'runtime-generated-key-per-occurrence'
    assert all(a['key'].startswith('@harness/') for a in (x, y)), 'runtime-generated-key-reserved-namespace'


def _rollback(f):
    run, operation = _effect(f, 'runtime-rollback', STRONG, with_child=True)
    baseline = _snapshot(f, run)
    assert baseline['free'] == 0 and [r['held'] for r in baseline['reservations']] == [True]
    f.request('begin', session='work_a')
    _claim(f, 'work_a', operation)
    assert _snapshot(f, run) == baseline, 'runtime-claim-rollback-isolation'
    f.request('rollback', session='work_a')
    assert _snapshot(f, run) == baseline, 'runtime-claim-rollback-atomic'
    f.request('begin', session='work_a')
    _claim(f, 'work_a', operation)
    assert _snapshot(f, run) == baseline, 'runtime-killed-claim-isolation'
    f.kill('work_a')
    assert _snapshot(f, run) == baseline, 'runtime-backend-loss-rolls-back-claim'

    claim = _claim(f, 'work_a', operation)
    sent = _dispatch(f, 'work_a', operation, claim)
    f.expect('55000', 'work_a', 'dispatch', operation=operation, generation=claim['generation'])
    _paused_offer(f, run, 'work_a', sent, STRONG)
    delivered = f.recipient('deliver', attempt=sent['attempt'])['evidence']
    assert delivered['kind'] == 'applied'
    target = dict(recipient=sent['recipient'], key=sent['key'])
    assert f.recipient('fence', **target, generation=sent['generation'] + 1)['installed']
    evidence = _record(f, sent, f.recipient('join', **target, generation=sent['generation'])['evidence'])
    baseline = _snapshot(f, run)
    f.request('begin', session='work_a')
    tentative = _settle(f, 'work_a', sent, evidence)
    assert (tentative['report'], tentative['obligation']) == ('committed', 'discharged'), \
        'runtime-settle-rollback-exercises-success'
    assert _snapshot(f, run) == baseline, 'runtime-settle-rollback-isolation'
    f.request('rollback', session='work_a')
    assert _snapshot(f, run) == baseline, 'runtime-settle-rollback-atomic'
    assert _settle(f, 'work_a', sent, evidence) == tentative, 'runtime-rolled-back-settlement-still-retryable'
    assert _snapshot(f, run)['observations'][0]['report'] == 'committed', 'runtime-committed-settlement-visible'


def _replacement(f, run, old):
    operation = old['operation']
    f.call('ctl', 'revoke', operation=operation)
    _report(f, operation, 'unknown', 'open', 'runtime-local-revoke-is-not-recipient-fence')
    claim = _claim(f, 'work_b', operation)
    assert claim['generation'] > old['generation'], 'runtime-reclaim-new-generation'
    retry = _dispatch(f, 'work_b', operation, claim)
    assert retry['attempt'] != old['attempt'], 'runtime-retry-distinct-attempt'
    assert (retry['key'], retry['recipient'], retry['payload']) == (
        old['key'], old['recipient'], old['payload']), 'runtime-retry-stable-recipient-identity'
    attempts = _operation(_snapshot(f, run), operation)['attempts']
    assert len(attempts) == 2 and {a['attempt']: a['generation'] for a in attempts} == {
        old['attempt']: old['generation'], retry['attempt']: retry['generation'],
    }, 'runtime-both-attempts-belong-to-one-operation'
    return retry


def _lost_receipt(f):
    run, operation = _effect(f, 'runtime-lost-receipt', STRONG)
    old = _dispatch(f, 'work_a', operation, _claim(f, 'work_a', operation))
    _paused_offer(f, run, 'work_a', old, STRONG)
    committed = _snapshot(f, run)
    f.kill('work_a')
    assert _snapshot(f, run) == committed, 'runtime-committed-intent-survives-backend-loss'
    f.restart_recipient()
    pending, effects = _recipient_rows(f, operation)
    assert [a['attempt'] for a in pending] == [old['attempt']] and not effects, 'runtime-paused-offer-survives-recipient-restart'
    lost = f.recipient('deliver', attempt=old['attempt'], loseReceipt=True)
    assert lost == {'lost': True, 'evidence': None}, 'runtime-receipt-lost-after-delivery'
    pending, effects = _recipient_rows(f, operation)
    assert not pending and [a['attempt'] for a in effects] == [old['attempt']], 'runtime-lost-receipt-has-physical-effect'
    _report(f, operation, 'unknown', 'open', 'runtime-lost-receipt-keeps-outcome-unknown')
    before_restart = _snapshot(f, run)
    f.restart()
    assert _snapshot(f, run) == before_restart, 'runtime-intent-and-obligation-survive-immediate-restart'
    _report(f, operation, 'unknown', 'open', 'runtime-restart-does-not-invent-receipt')

    retry = _replacement(f, run, old)
    assert f.recipient('offer', dispatch=retry, capabilities=STRONG)['pending'], 'runtime-retry-offered'
    duplicate = f.recipient('deliver', attempt=retry['attempt'])['evidence']
    assert duplicate['kind'] == 'deduplicated', 'runtime-recipient-retry-deduplicated'
    assert duplicate['firstAttempt'] == old['attempt'], 'runtime-recipient-first-applier-not-retry'
    f.expect('42501', 'work_b', 'record_evidence', operation=operation,
             attempt=retry['attempt'], evidence=duplicate)
    evidence = _record(f, retry, duplicate)
    before = _snapshot(f, run)
    # Keep worker, attempt and evidence valid; only the authority generation is stale.
    f.expect('55000', 'work_b', 'settle', operation=operation, generation=old['generation'],
             attempt=retry['attempt'], evidence=evidence)
    assert _snapshot(f, run) == before, 'runtime-stale-authority-no-effects'
    f.request('begin', session='work_b')
    settled = _settle(f, 'work_b', retry, evidence)
    assert (settled['report'], settled['obligation']) == ('committed', 'open'), 'runtime-positive-receipt-is-not-quiescence'
    assert settled['firstAttempt'] == old['attempt'], 'runtime-settlement-attributes-physical-applier'
    f.request('queue', job='runtime-stale-dispatch', session='work_a', method='dispatch',
              args=dict(operation=operation, generation=old['generation']))
    _submitted(f, 'work_a', 'dispatch')
    assert _snapshot(f, run) == before, 'runtime-concurrent-stale-worker-cannot-see-uncommitted-settlement'
    assert f.request('commit', session='work_b')['tag'] == 'COMMIT'
    try:
        f.request('collect', job='runtime-stale-dispatch')
    except SqlError as exc:
        assert exc.sqlstate == '55000', 'runtime-stale-dispatch-racing-settlement'
    else:
        raise AssertionError('runtime-stale-dispatch-racing-settlement')
    pending, effects = _recipient_rows(f, operation)
    assert not pending and [a['attempt'] for a in effects] == [old['attempt']], 'runtime-retry-does-not-reapply'
    assert f.call('ctl', 'step', run=run, command='finish')['status'] == 'done'
    _report(f, operation, 'committed', 'open', 'runtime-done-run-keeps-open-obligation')

    durable = _snapshot(f, run)
    f.restart()
    recovered = _snapshot(f, run)
    assert recovered == durable, 'runtime-settlement-survives-immediate-restart'
    assert _operation(recovered, operation)['firstAttempt'] == old['attempt'], 'runtime-durable-first-applier-not-retry'
    observations = [o for o in recovered['observations'] if o['operation'] == operation]
    assert [o['report'] for o in observations] == ['committed'], 'runtime-one-definitive-retry-observation'

    target = dict(recipient=retry['recipient'], key=retry['key'])
    fence = f.recipient('fence', **target, generation=retry['generation'] + 1)
    assert fence['installed'], 'runtime-recovered-operation-fenced'
    joined = f.recipient('join', **target, generation=retry['generation'])['evidence']
    assert joined is not None and joined['kind'] == 'joinedCommitted', 'runtime-recovered-operation-joined'
    closed = _settle(f, 'work_b', retry, _record(f, retry, joined))
    assert (closed['report'], closed['obligation'], closed['firstAttempt']) == (
        'committed', 'discharged', old['attempt']), 'runtime-joined-commit-preserves-first-applier'
    assert _snapshot(f, run)['observations'] == recovered['observations'], 'runtime-join-does-not-republish-observation'


def _strong_fence(f):
    run, operation = _effect(f, 'runtime-strong-fence', STRONG)
    old = _dispatch(f, 'work_a', operation, _claim(f, 'work_a', operation))
    _paused_offer(f, run, 'work_a', old, STRONG)
    current = _replacement(f, run, old)
    target = dict(recipient=old['recipient'], key=old['key'])
    assert f.recipient('fence', **target, generation=current['generation'])['installed'], 'runtime-strong-fence-installed'
    assert f.recipient('join', **target, generation=old['generation'])['evidence'] is None, 'runtime-fence-with-pending-work-not-joined'
    rejected = f.recipient('deliver', attempt=old['attempt'])['evidence']
    assert rejected['kind'] == 'rejected' and rejected['fence'], 'runtime-recipient-rejects-delayed-stale-attempt'
    assert _recipient_rows(f, operation) == ([], []), 'runtime-fenced-stale-attempt-has-no-effect'
    _report(f, operation, 'unknown', 'open', 'runtime-external-fence-alone-does-not-discharge')
    assert f.recipient('join', **target, generation=current['generation'])['evidence'] is None, 'runtime-equal-fence-does-not-exclude-generation'
    assert f.recipient('fence', **target, generation=current['generation'] + 1)['installed'], 'runtime-fence-excludes-current-generation'
    joined = f.recipient('join', **target, generation=current['generation'])['evidence']
    assert (joined is not None and joined['kind'] == 'joinedNotCommitted'
            and joined['fence'] and joined['drained']), 'runtime-recipient-authoritatively-quiescent'
    settled = _settle(f, 'work_b', current, _record(f, current, joined))
    assert (settled['report'], settled['obligation'], settled['firstAttempt']) == (
        'notCommitted', 'discharged', None), 'runtime-authoritative-negative-join-discharges'
    _report(f, operation, 'notCommitted', 'discharged', 'runtime-strong-join-public-verdict')


def _weak_fence(f):
    run, operation = _effect(f, 'runtime-weak-fence', UNFENCED)
    old = _dispatch(f, 'work_a', operation, _claim(f, 'work_a', operation))
    _paused_offer(f, run, 'work_a', old, UNFENCED)
    target = dict(recipient=old['recipient'], key=old['key'])
    absent = f.recipient('readback', **target)['evidence']
    assert absent is not None and absent['kind'] == 'readbackAbsent', 'runtime-readback-negative-while-offer-paused'
    _settle(f, 'work_a', old, _record(f, old, absent))
    _report(f, operation, 'unknown', 'open', 'runtime-negative-readback-is-not-quiescence')
    current = _replacement(f, run, old)
    threshold = current['generation'] + 1
    assert not f.recipient('fence', **target, generation=threshold)['installed'], 'runtime-weak-recipient-has-no-fence'
    applied = f.recipient('deliver', attempt=old['attempt'])['evidence']
    assert applied['kind'] == 'applied', 'runtime-unfenced-delayed-attempt-can-apply'
    pending, effects = _recipient_rows(f, operation)
    assert not pending and [a['attempt'] for a in effects] == [old['attempt']], 'runtime-local-revoke-did-not-prevent-stale-effect'
    assert f.recipient('join', **target, generation=current['generation'])['evidence'] is None, 'runtime-unfenced-drain-does-not-prove-quiescence'
    _report(f, operation, 'unknown', 'open', 'runtime-weak-recipient-obligation-stays-open')


def _refund_generation(f):
    child_def = {'start': 's', 'edges': [{'from': 's', 'command': 'finish', 'to': 'done', 'kind': 'finish'}]}
    child_rev = f.call('ctl', 'publish', name='runtime-reservation-child', definition=child_def)['revision']
    parent_def = {'start': 's', 'edges': [{
        'from': 's', 'command': 'fork', 'to': 'wait', 'kind': 'fork',
        'children': [{'revision': child_rev, 'input': {}}],
    }]}
    f.call('ctl', 'publish', name='runtime-reservation-parent', definition=parent_def)
    parent = f.call('ctl', 'admit', name='runtime-reservation-parent', input={}, budget=1)['run']
    child = f.call('ctl', 'step', run=parent, command='fork')['children'][0]
    initial = _snapshot(f, parent)
    held = [r for r in initial['reservations'] if r['child'] == child and r['held']]
    assert initial['free'] == 0 and len(held) == 1, 'runtime-fork-reserves-one-credit'
    previous = held[0]['generation']
    pair = dict(parent=parent, child=child)
    released = f.call('ctl', 'refund', **pair, generation=previous)
    assert released['released'] and not released['held'], 'runtime-first-refund-releases-reservation'
    assert _snapshot(f, parent)['free'] == 1, 'runtime-refund-returns-credit'
    current = f.call('ctl', 'reserve', **pair)
    assert current['held'] and current['generation'] > previous, 'runtime-regrant-advances-generation'
    stale = f.call('ctl', 'refund', **pair, generation=previous)
    assert not stale['released'] and stale['held'], 'runtime-old-refund-cannot-release-regrant'
    final = _snapshot(f, parent)
    assert final['free'] == 0 and [(r['generation'], r['held']) for r in final['reservations']
                                  if r['child'] == child] == [
        (previous, False), (current['generation'], True),
    ], 'runtime-old-refund-preserves-current-reservation-and-credit'


def run(f):
    for case in (_concurrent_claim, _rollback, _lost_receipt, _strong_fence, _weak_fence, _refund_generation):
        case(f)
        print(f'PASS runtime: {case.__name__.removeprefix("_")}', flush=True)
