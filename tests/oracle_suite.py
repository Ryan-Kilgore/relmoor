#!/usr/bin/env python3
"""Bounded, deterministic checks of the pinned Lean oracle, not of PostgreSQL."""

import argparse
from collections import Counter
from functools import partial
from pathlib import Path
import json
import random
import signal
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PROTOCOL = 'core3-oracle/v1'
REPORTS = ('committed', 'notCommitted')


class Mismatch(Exception):
    """A completed check returned a result contrary to the property."""

    def __init__(self, name, detail):
        self.name = name
        super().__init__(f'{name}: {detail}')


class InfrastructureError(Exception):
    """The fixture or runner could not provide a usable result."""


def key(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'))


def unique(values):
    return {key(v): v for v in values}


class Checks:
    def __init__(self):
        self.counts = Counter()
        self.location = 'startup'

    def equal(self, name, actual, expected):
        if key(actual) != key(expected):
            raise Mismatch(name, f'{self.location}: got {actual!r}; expected {expected!r}')
        self.counts['checks'] += 1


def deadline(_signal, _frame):
    raise InfrastructureError('timed out waiting for the Lean runner')


class Runner:
    def __init__(self, records=None, mutation=None):
        self.records = records
        self.mutation = mutation
        self.applied = 0

    def __enter__(self):
        self.process = subprocess.Popen(['bash', 'oracle/lean/oracle.sh', 'run'], cwd=ROOT,
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        text=True, encoding='utf-8')
        self.old_handler = signal.signal(signal.SIGALRM, deadline)
        return self

    def __exit__(self, *_):
        signal.signal(signal.SIGALRM, self.old_handler)
        try:
            extra, _ = self.process.communicate(timeout=10)
        except subprocess.TimeoutExpired as exc:
            self.process.kill()
            self.process.communicate()
            raise InfrastructureError('Lean runner did not shut down') from exc
        finally:
            self.process.stdin.close()
            self.process.stdout.close()
        if self.process.returncode or extra:
            raise InfrastructureError(f'runner exit={self.process.returncode}, unsolicited output={extra!r}')

    def call(self, base, op, *, control=None, **fields):
        result = self.query(base, op, **fields)
        if self.records is None or control is None:
            return result
        if self.mutation is not None and control != self.mutation[0]:
            return result

        # The unmodified exchange must be exactly the exchange that passed
        # the normal assertions in the baseline. Never credit runner drift to
        # a control, even when it would fail at the same named assertion.
        exchange = key([base, op, fields, result])
        if self.mutation is None:
            if control in self.records:
                raise InfrastructureError(f'duplicate control site: {control}')
            self.records[control] = exchange
            return result
        if self.applied or self.records.get(control) != exchange:
            raise InfrastructureError(f'{control}: control site repeated or baseline exchange changed')
        changed = self.mutation[1](self.query, base, op, fields, result)
        self.validate_result(base, op, changed)
        if key(changed) == key(result):
            raise InfrastructureError(f'{control}: mutation did not change the response')
        self.applied += 1
        return changed

    def query(self, base, op, **fields):
        signal.setitimer(signal.ITIMER_REAL, 30)
        try:
            self.process.stdin.write(key(dict(base, op=op, **fields)) + '\n')
            self.process.stdin.flush()
            line = self.process.stdout.readline()
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
        if not line:
            raise InfrastructureError(f'{base["model"]}/{op}: Lean runner closed its output')
        message = json.loads(line)
        if (not isinstance(message, dict) or message.get('protocol') != PROTOCOL
                or message.get('ok') is not True or not isinstance(message.get('result'), dict)):
            raise InfrastructureError(f'{base["model"]}/{op}: unexpected response {message!r}')
        result = message['result']
        self.validate_result(base, op, result)
        return result

    @staticmethod
    def validate_result(base, op, result):
        required = {
            'info': {'initial': dict, 'commands': list, 'model': str, 'config': dict},
            'permitted': {'commands': list},
            'successors': {'permitted': bool, 'ready': bool, 'pairs': list},
            'trace': {'valid': bool, 'physical': bool, 'ready': bool},
            'belief': {'compatible': bool, 'ready': bool, 'belief': list},
            'stop': {'compatible': bool, 'ready': bool, 'belief': list, 'justified': bool},
        }[op]
        if not isinstance(result, dict):
            raise InfrastructureError(f'{base["model"]}/{op}: malformed result {result!r}')
        if op == 'trace':
            required.update({'endpoint': dict} if result.get('physical') is True else {'at': int})
        fields = set(required) | ({'facts'} if op == 'info' else set())
        if set(result) != fields or any(type(result[k]) is not t for k, t in required.items()):
            raise InfrastructureError(f'{base["model"]}/{op}: malformed result {result!r}')
        if op == 'info' and not isinstance(result['facts'], (dict, type(None))):
            raise InfrastructureError(f'{base["model"]}/{op}: malformed facts in {result!r}')
        if op in ('belief', 'stop') and any(not isinstance(s, dict) for s in result['belief']):
            raise InfrastructureError(f'{base["model"]}/{op}: malformed belief in {result!r}')
        if op == 'successors' and any(not isinstance(p, dict) or
                set(p) != {'observation', 'successor', 'publicObservation'} or
                not isinstance(p['successor'], dict) for p in result['pairs']):
            raise InfrastructureError(f'{base["model"]}/{op}: malformed pair in {result!r}')


def tag(value, **fields):
    return dict(tag=value, **fields)


def cmd(role, action, **fields):
    return dict(role=role, command=action, **fields)


def reply(role, value):
    return dict(role=role, reply=value)


def pair(obs, state, public=None):
    return dict(observation=obs, successor=state, publicObservation=obs if public is None else public)


ENV, SERVICE, DEFER = map(tag, ('environment', 'service', 'defer'))
POLL, SENT = cmd('recipient', 'poll'), reply('local', 'sent')
CHILDREN = ('child1', 'child2')
MAILBOXES = ('mailbox', 'mailbox-durable')
REMOTE = ('remote-delegation', 'durable-in-flight')

FRESH_AFTER_EVICTION = 'eviction-means-unseen/unknown-is-not-freshness'
WORK_CONSUMES_RESERVE = 'bad-cancel-admission/work-consumes-reserve'
QUEUE_INSTEAD_OF_WITHDRAW = 'bad-cancel-admission/queued-instead-of-withdrawn'
SERVICE_STRANDS_HEAD = 'bad-cancel-admission/supplied-service-strands-head'
CRASH_LOSES_ADMISSION = 'volatile-inbox/crash-loses-admission'
CROSSED_MARGINALS = 'drop-paired-outcome/crossed-marginals'
QUIET_STOP = 'optimistic-stop/quiet-hides-opposite-truths'
STALE_ADMISSION = 'unsafe-recipient/stale-admission'
DUPLICATE_APPLICATION = 'unsafe-recipient/duplicate-application'
PREMATURE_JOIN = 'unsafe-recipient/premature-quiescent-join'
PEER_COUNTS_AS_OWN = 'aggregate-supply/peer-supply-is-not-own-supply'
IGNORE_PEER_GATE = 'ignore-peer-interference/shared-gate-changed-by-peer'
RETRY_ATTRIBUTION = 'retry-wins/effect-attribution-is-not-bookkeeping'


def recipient():
    return dict(revoked=False, joined=False, committedKeys=[], dup=False, orphan=False)


def compose_state(gate=False, left=False, right=False):
    return dict(gate=gate, leftDone=left, rightDone=right)


def model_inputs(name, config):
    if name == 'fence-tags':
        holders = config['holders']
        return dict(current=0, slots=[None] * holders), [
            tag(t, id=i) for i in range(holders) for t in ('acquire', 'act')]
    if name == 'retention':
        return dict(recent=[]), [tag(t, id=i) for i in range(config['identities'])
                                 for t in ('submit', 'probe')]
    if name in MAILBOXES:
        store = dict(processed=[], withdrawn=[], queue=[])
        return (store if name == 'mailbox' else dict(store=store, cache=False),
                [tag('withdraw', id=i) for i in range(config['commandIds'])] + [ENV])
    if name in REMOTE:
        dispatches = [cmd('local', 'dispatch', key=k) for k in range(config['keys'])]
        if name == 'remote-delegation':
            return (dict(local=dict(active=None, revoked=False, recorded=None),
                         recipient=recipient(), wire='idle'),
                    dispatches + [cmd('local', 'revoke'), cmd('local', 'localReceipt'), POLL])
        return dict(launched=False, recipientQueue=None, recipient=recipient(), localVol=None), dispatches + [POLL]
    if name == 'split-winner':
        return (dict(ledger=dict(parentBudget=2, c1Budget=0, c2Budget=0, recipient=recipient(), winner=None),
                     child1Done=False, child2Done=False, wire=None),
                [cmd(child, action) for child in CHILDREN for action in
                 ['grant', 'refund', 'commit', 'installFence', 'recordWinner', 'joinAck'] +
                 [tag('dispatch', key=k) for k in range(config['keys'])]])
    if name == 'compositional-cert':
        return compose_state(), ['left', 'right']
    raise InfrastructureError(f'no fixture spec for {name!r}')


def fence_row(c, s, a):
    # Decode the slot ages relative to the current tag. The history-level check
    # below also counts unbounded acquisitions, independently of these tags.
    now, slots = s['current'], s['slots']
    m, horizon = c['modulus'], c['horizon']
    window, holder = horizon + c['delay'], a['id']
    ages = [None if item is None else (now - item['tag']) % m for item in slots]
    if a['tag'] == 'acquire':
        next_tag = (now + 1) % m
        remaining = [item if age is not None and age + 1 < window else None
                     for item, age in zip(slots, ages, strict=True)]
        remaining[holder] = dict(tag=next_tag, spent=False)
        return [pair('acquired', dict(current=next_tag, slots=remaining))]
    age = ages[holder]
    if age is None or age >= window:
        return []
    if age >= horizon:
        return [pair('stale', s)]
    if slots[holder]['spent']:
        return [pair('spent', s)]
    spent = [dict(item, spent=True) if i == holder else item for i, item in enumerate(slots)]
    return [pair('accepted', dict(s, slots=spent))]


def retention_row(c, s, a):
    i = a['id']
    if i in s['recent']:
        return [pair('retained', s)]
    if a['tag'] == 'probe' or i not in c['allow']:
        return [pair('unknown', s)]
    return [pair('processed', dict(recent=([i] + s['recent'])[:c['capacity']]))]


def mail_observation(event, result):
    return tag('environment', event=event, result=result)


def arrival(kind, i):
    return tag('arrive', item=tag(kind, id=i))


def remove_work(store, item):
    i, q = item['id'], store['queue']
    if item not in q or i in store['withdrawn'] or i in store['processed']:
        return False, store
    pos = q.index(item)
    return True, dict(store, withdrawn=[i] + store['withdrawn'], queue=q[:pos] + q[pos + 1:])


def mail_event(c, store, event):
    q = store['queue']
    if event == DEFER:
        return 'deferred', store
    if event == SERVICE:
        if not q:
            return 'empty', store
        head, tail = q[0], dict(store, queue=q[1:])
        i = head['id']
        if head['tag'] == 'cancel':
            withdrawn, new = remove_work(tail, tag('work', id=i))
            return tag('withdrawn' if withdrawn else 'tooLate', id=i), new
        if i in store['processed'] or i in store['withdrawn']:
            return tag('tooLate', id=i), tail
        return tag('processed', id=i), dict(tail, processed=[i] + store['processed'])
    item = event['item']
    kind, i = item['tag'], item['id']
    limit = c['reserve'] if kind == 'cancel' else max(0, c['capacity'] - c['reserve'])
    used = sum(x['tag'] == kind for x in q)
    closed = kind == 'work' and (item in q or i in store['processed'] or i in store['withdrawn'])
    if len(q) >= c['capacity'] or used >= limit or closed:
        return 'refused', store
    return 'accepted', dict(store, queue=q + [item])


def mailbox_row(c, s, a, durable):
    store = s['store'] if durable else s
    if a == ENV:
        outcomes = []
        for event in c['offers']:
            result, new = mail_event(c, store, event)
            outcomes.append((mail_observation(event, result), new))
    else:
        withdrawn, new = remove_work(store, tag('work', id=a['id']))
        outcomes = [(tag('withdraw', result=withdrawn), new)]
    if not durable:
        return [pair(obs, new) for obs, new in outcomes]
    return [pair(tag('crash'), dict(s, cache=False))] + [
        pair(tag('normal', observation=obs), dict(store=new, cache=True)) for obs, new in outcomes]


def application(r, k, fenced, idempotent):
    """Effect accounting: blocked, deduplicated, and applied are distinct."""
    seen = k in r['committedKeys']
    if fenced and r['revoked']:
        return 'rejected', r
    if idempotent and seen:
        return 'deduplicated', r
    return 'applied', dict(r, committedKeys=[k] + r['committedKeys'],
                           dup=r['dup'] or seen, orphan=r['orphan'] or r['revoked'])


def joined(r, query):
    return tag('joined', report='committed' if query in r['committedKeys'] else 'notCommitted')


def remote_row(c, s, a, durable):
    r = s['recipient']
    reset = dict(s, localVol=None) if durable else dict(s, wire='idle')
    crash = pair('crash', reset, 'quiet')
    if a == POLL:
        if durable:
            pending = s['recipientQueue']
        else:
            wire = s['wire']
            pending = wire['key'] if wire != 'idle' and wire['tag'] == 'pending' else None
        fenced = dict(r, revoked=True)
        if pending is None:
            obs = joined(r, c['query'])
            advanced = dict(s, recipient=dict(fenced, joined=True))
        else:
            action, ledger = application(r, pending, durable or c['fenced'], durable or c['idempotent'])
            obs = 'completed'  # Acknowledging completion is not proof of applying an effect.
            if durable:
                advanced = dict(s, recipientQueue=None, recipient=ledger)
            else:
                advanced = dict(s, recipient=ledger,
                                wire='idle' if action == 'rejected' else tag('receipt', key=pending))
        public = obs if pending is None and c['publicAck'] else 'quiet'
        return [crash, pair(reply('recipient', 'waiting'), s, 'quiet'),
                pair(reply('recipient', 'fenced'), dict(s, recipient=fenced), 'quiet'),
                pair(reply('recipient', obs), advanced, public)]
    if durable:
        k = a['key']
        new = s if s['launched'] or r['revoked'] else dict(s, launched=True, recipientQueue=k, localVol=k)
        return [crash, pair(SENT, new)]
    local, wire = s['local'], s['wire']
    action = a['command']
    obs, new = 'rejected', s
    if action == 'revoke':
        obs, new = 'revoked', dict(s, local=dict(local, revoked=True))
    elif action == 'dispatch' and wire == 'idle' and not local['revoked']:
        obs, new = 'sent', dict(s, local=dict(local, active=a['key']), wire=tag('pending', key=a['key']))
    elif action == 'localReceipt' and wire != 'idle' and wire['tag'] == 'receipt':
        new = reset
        if not local['revoked'] and local['active'] == wire['key']:
            obs, new = 'received', dict(reset, local=dict(local, recorded=wire['key']))
    return [crash, pair(reply('local', obs), new)]


def split_row(c, s, a):
    child, action = a['role'], a['command']
    second = child == 'child2'
    budget, done = ('c2Budget' if second else 'c1Budget'), child + 'Done'
    ledger, wire = s['ledger'], s['wire']
    r, held, parent = ledger['recipient'], ledger[budget], ledger['parentBudget']
    obs, new = 'waiting', s
    if action == 'grant' and held == 0 and parent:
        obs, new = 'granted', dict(s, ledger=dict(ledger, parentBudget=parent - 1, **{budget: 1}))
    elif action == 'refund':
        obs, new = 'refunded', dict(s, ledger=dict(ledger, parentBudget=parent + held, **{budget: 0}))
    elif isinstance(action, dict) and wire is None and held and not r['joined']:
        obs, new = 'dispatched', dict(s, wire=dict(child=second, key=action['key']))
    elif action == 'commit' and wire is not None and wire['child'] == second:
        obs, recipient_after = application(r, wire['key'], True, True) if held else ('rejected', r)
        new = dict(s, wire=wire if obs == 'applied' else None,
                   ledger=dict(ledger, recipient=recipient_after), **{done: s[done] or obs != 'rejected'})
    elif action == 'installFence':
        obs, new = 'fenced', dict(s, ledger=dict(ledger, recipient=dict(r, revoked=True)))
    elif action == 'recordWinner' and s[done] and ledger['winner'] is None:
        obs, new = 'recorded', dict(s, ledger=dict(ledger, winner=second))
    elif action == 'joinAck' and r['revoked'] and wire is None:
        obs, new = joined(r, c['query']), dict(s, ledger=dict(ledger, recipient=dict(r, joined=True)))
    return [pair('crash', dict(s, wire=None)), pair(reply(child, 'waiting'), s), pair(reply(child, obs), new)]


def compose_row(s, side):
    local = side + 'Done'
    preferred = side == 'right'
    result = [pair(dict(side=side, supplied=False), s, 'unit')]
    if s['gate'] == preferred and not s[local]:
        result.append(pair(dict(side=side, supplied=True), dict(s, gate=not preferred, **{local: True}), 'unit'))
    return result


def expected_row(name, config, state, command):
    if name == 'fence-tags':
        pairs = fence_row(config, state, command)
        return bool(pairs), pairs
    if name == 'retention':
        return True, retention_row(config, state, command)
    if name in MAILBOXES:
        return True, mailbox_row(config, state, command, name == 'mailbox-durable')
    if name in REMOTE:
        return True, remote_row(config, state, command, name == 'durable-in-flight')
    if name == 'split-winner':
        return True, split_row(config, state, command)
    return True, compose_row(state, command)


def terminal(name, config, state, report):
    if name == 'fence-tags':
        slot = state['slots'][report['id']]
        return report['live'] == (slot is not None and (state['current'] - slot['tag']) %
                                  config['modulus'] < config['horizon'])
    if name == 'retention':
        return report['status'] == ('retained' if report['id'] in state['recent'] else 'unknown')
    if name in MAILBOXES:
        return report == (state['store'] if name == 'mailbox-durable' else state)
    if name in REMOTE or name == 'split-winner':
        r = state['ledger']['recipient'] if name == 'split-winner' else state['recipient']
        return (r['joined'] and r['revoked'] and (name != 'split-winner' or state['wire'] is None)
                and joined(r, config['query'])['report'] == report)
    return ((report == 'rightDone' or state['leftDone']) and
            (report == 'leftDone' or state['rightDone']))


class History:
    def __init__(self, runner, checks, name, **config):
        self.runner, self.checks, self.name, self.config = runner, checks, name, config
        self.state, self.commands = model_inputs(name, config)
        info = self.call('info')
        checks.equal('model-initial-and-menu', [info[k] for k in ('model', 'config', 'initial', 'commands')],
                     [name, config, self.state, self.commands])
        self.facts = info['facts']
        self.steps, self.public = [], []
        self.belief = [self.state]
        self.belief_ready = True

    def call(self, op, *, control=None, **fields):
        self.checks.counts['queries'] += 1
        return self.runner.call(dict(protocol=PROTOCOL, model=self.name, config=self.config), op,
                                control=control, **fields)

    def expected(self, state, command):
        return expected_row(self.name, self.config, state, command)

    def row(self, command, *, control=None):
        c = self.checks
        allowed = self.call('permitted', state=self.state)['commands']
        expected_menu = self.commands
        if self.name == 'fence-tags':
            expected_menu = [a for a in self.commands if self.expected(self.state, a)[0]]
        c.equal('permission-menu', sorted(map(key, allowed)), sorted(map(key, expected_menu)))
        permitted, pairs = self.expected(self.state, command)
        row = self.call('successors', control=control, state=self.state, command=command)
        c.equal('permission-readiness', [row['permitted'], row['ready']], [permitted, permitted and bool(pairs)])
        c.equal(control or 'joint-row-membership', sorted(map(key, row['pairs'])), sorted(map(key, pairs)))
        return row

    def take(self, command, observation, *, control=None):
        row = self.row(command, control=control)
        matches = unique(p for p in row['pairs'] if p['observation'] == observation)
        self.checks.equal('scripted-witness', [row['ready'], len(matches)], [True, 1])
        self.append(command, next(iter(matches.values())))
        return self.state

    def append(self, command, selected):
        self.state = selected['successor']
        self.steps.append(dict(command=command, observation=selected['observation'], successor=self.state))
        public = selected['publicObservation']
        self.public.append(dict(command=command, publicObservation=public))
        # Start from independently predicted alternatives, not the Lean
        # successor enum, the observed private response, or a single world.
        rows = [self.expected(s, command) for s in self.belief]
        self.belief_ready &= bool(rows) and all(allowed and pairs for allowed, pairs in rows)
        self.belief = list(unique(p['successor'] for _, pairs in rows for p in pairs
                                  if p['publicObservation'] == public).values())
        self.checks.equal('valid-physical-ready-trace', self.call('trace', steps=self.steps),
                          dict(valid=True, physical=True, ready=True, endpoint=self.state))
        self.check_belief()

    def compare_belief(self, result):
        self.checks.equal('projected-belief', [result['compatible'], result['ready'], sorted(map(key, result['belief']))],
                          [True, self.belief_ready, sorted(map(key, self.belief))])

    def check_belief(self):
        result = self.call('belief', steps=self.public)
        self.compare_belief(result)
        self.checks.equal('belief-includes-actual', self.state in result['belief'], True)
        return result

    def stop(self, report, *, control=None):
        result = self.call('stop', control=control, steps=self.public, report=report)
        self.compare_belief(result)
        self.checks.equal(control or 'universal-terminal-evidence', result['justified'],
                          all(terminal(self.name, self.config, state, report) for state in self.belief))
        return result

    def reject(self, command, obs, successor, ready=True, *, control=None):
        result = self.call('trace', control=control,
                           steps=self.steps + [dict(command=command, observation=obs, successor=successor)])
        self.checks.equal(control or 'impossible-pair', result,
                          dict(valid=False, physical=False, ready=ready, at=len(self.steps)))
        self.checks.counts['rejected_trace_inputs'] += 1
        return result

    def reject_public(self, command, obs, report, ready=True, *, control=None):
        steps = self.public + [dict(command=command, publicObservation=obs)]
        result = self.call('stop', control=control, steps=steps, report=report)
        self.checks.equal(control or 'empty-belief-is-not-proof', result,
                          dict(compatible=False, ready=ready, belief=[], justified=False))
        self.checks.counts['rejected_public_inputs'] += 1
        return result


def mail_config(capacity=2, reserve=1):
    return dict(capacity=capacity, reserve=reserve, commandIds=3,
                offers=[arrival(kind, i) for kind in ('work', 'cancel') for i in range(3)] + [DEFER, SERVICE])


def remote_config(**fields):
    return dict(dict(keys=2, query=0, fenced=True, idempotent=True, publicAck=True), **fields)


def fence_retention(runner, c):
    f = History(runner, c, 'fence-tags', holders=2, horizon=1, delay=1, modulus=2)
    ac0, ac1, act = tag('acquire', id=0), tag('acquire', id=1), tag('act', id=0)
    c.equal('forbidden-act', f.row(act), dict(permitted=False, ready=False, pairs=[]))
    f.reject(act, 'accepted', f.state, ready=False)
    f.take(ac0, 'acquired')
    f.take(act, 'accepted')
    f.take(act, 'spent')
    f.take(ac1, 'acquired')
    f.take(act, 'stale')
    c.equal('expired-slot-not-live', f.stop(dict(id=0, live=False))['justified'], True)
    f.take(ac1, 'acquired')  # current tag again equals the old holder's tag
    c.equal('wrap-clears-old-authority', f.state, dict(current=1, slots=[None, dict(tag=1, spent=False)]))
    c.equal('wrapped-old-holder-forbidden', f.row(act), dict(permitted=False, ready=False, pairs=[]))
    f.reject(act, 'accepted', f.state, ready=False)
    f.take(tag('act', id=1), 'accepted')

    h = History(runner, c, 'retention', identities=3, capacity=2, allow=[0, 1, 2])
    submit0, probe0 = tag('submit', id=0), tag('probe', id=0)
    h.take(submit0, 'processed')
    h.take(tag('submit', id=1), 'processed')
    c.equal('retained-submit-does-not-refresh', h.take(submit0, 'retained'), dict(recent=[1, 0]))
    h.take(tag('submit', id=2), 'processed')
    h.take(probe0, 'unknown')
    diagnosis = dict(id=0, status='unknown')
    known = h.stop(diagnosis)
    c.equal('known-processing-then-unknown', [h.steps[0]['observation'], known['justified']], ['processed', True])
    h.reject_public(probe0, 'fresh', diagnosis, control=FRESH_AFTER_EVICTION)
    h.take(submit0, 'processed')  # The explicit miss policy can reprocess; it didn't prove freshness.


def mailboxes(runner, c):
    config = mail_config()
    idle = History(runner, c, 'mailbox', **dict(config, offers=[]))
    c.equal('permitted-but-not-ready', idle.row(ENV), dict(permitted=True, ready=False, pairs=[]))
    idle.reject(ENV, mail_observation(SERVICE, 'empty'), idle.state, ready=False)
    idle.reject_public(ENV, mail_observation(SERVICE, 'empty'), idle.state, ready=False)
    durable_idle = History(runner, c, 'mailbox-durable', **dict(config, offers=[]))
    durable_idle.take(ENV, tag('crash'))  # Same permission but crash supplies a physical edge.

    w0, w1, cancel0 = arrival('work', 0), arrival('work', 1), arrival('cancel', 0)
    h = History(runner, c, 'mailbox', **config)
    h.take(ENV, mail_observation(w0, 'accepted'))
    row = h.row(ENV, control=WORK_CONSUMES_RESERVE)
    refused = next(p for p in row['pairs'] if p['observation']['event'] == w1)
    c.equal('cancel-reserve-blocks-work', refused, pair(mail_observation(w1, 'refused'), h.state))
    withdrawn = h.take(tag('withdraw', id=0), tag('withdraw', result=True), control=QUEUE_INSTEAD_OF_WITHDRAW)
    c.equal('direct-withdraw-removes-work', withdrawn, dict(processed=[], withdrawn=[0], queue=[]))
    h.take(ENV, mail_observation(cancel0, 'accepted'))
    h.take(ENV, mail_observation(SERVICE, tag('tooLate', id=0)))
    h.take(ENV, mail_observation(w1, 'accepted'))
    h.take(ENV, mail_observation(arrival('cancel', 2), 'accepted'))
    h.take(ENV, mail_observation(DEFER, 'deferred'))
    serviced = h.take(ENV, mail_observation(SERVICE, tag('processed', id=1)), control=SERVICE_STRANDS_HEAD)
    c.equal('supplied-service-removes-fifo-head', serviced,
            dict(processed=[1], withdrawn=[0], queue=[tag('cancel', id=2)]))
    c.equal('mailbox-store-diagnosis', h.stop(serviced)['justified'], True)

    # A cancel already in the FIFO may remove later queued work, but this is
    # not the direct withdraw path and must record the same terminal closure.
    h = History(runner, c, 'mailbox', **config)
    h.take(ENV, mail_observation(cancel0, 'accepted'))
    h.take(ENV, mail_observation(w0, 'accepted'))
    c.equal('served-cancel-withdraws-later-work', h.take(ENV, mail_observation(SERVICE, tag('withdrawn', id=0))),
            dict(processed=[], withdrawn=[0], queue=[]))
    h.take(ENV, mail_observation(w0, 'refused'))

    h = History(runner, c, 'mailbox-durable', **config)
    enqueued = h.take(ENV, tag('normal', observation=mail_observation(w0, 'accepted')))
    crashed = h.take(ENV, tag('crash'), control=CRASH_LOSES_ADMISSION)
    c.equal('admitted-work-survives-crash', crashed, dict(enqueued, cache=False))
    c.equal('store-diagnosis-ignores-cache', h.stop(enqueued['store'])['justified'], True)
    c.equal('accepted-work-survives-to-service',
            h.take(ENV, tag('normal', observation=mail_observation(SERVICE, tag('processed', id=0))))['store'],
            dict(processed=[0], withdrawn=[], queue=[]))


def remote_evidence(runner, c):
    send, completed = cmd('local', 'dispatch', key=0), reply('recipient', 'completed')
    evidence = tag('joined', report='committed')
    h = History(runner, c, 'remote-delegation', **remote_config(publicAck=False))
    pending = h.take(send, SENT)
    row = h.row(POLL)
    # Both marginals occur. Pairing completion with the unchanged, pending
    # wire is what must fail, even when the row itself is ready.
    c.equal('crossed-marginals-exist', [any(p['observation'] == completed for p in row['pairs']),
                                      any(p['successor'] == pending for p in row['pairs'])], [True, True])
    h.reject(POLL, completed, pending, control=CROSSED_MARGINALS)
    done = h.take(POLL, completed)
    lost = dict(pending, wire='idle')
    fenced = dict(pending, recipient=dict(pending['recipient'], revoked=True))
    c.equal('four-quiet-alternatives', sorted(map(key, h.check_belief()['belief'])),
            sorted(map(key, [pending, done, lost, fenced])))
    h.take(POLL, reply('recipient', evidence))
    yes = h.stop('committed', control=QUIET_STOP)
    no = h.stop('notCommitted')
    c.equal('quiet-is-not-evidence-for-effect', yes['justified'], False)
    c.equal('quiet-also-not-evidence-for-no-effect', no['justified'], False)
    other = History(runner, c, 'remote-delegation', **remote_config(publicAck=False))
    other.take(send, SENT)
    other.take(POLL, 'crash')
    other.take(POLL, reply('recipient', tag('joined', report='notCommitted')))
    c.equal('opposite-exact-traces-same-public-history', [other.public, other.state in yes['belief'],
             other.state['recipient']['committedKeys'], h.state['recipient']['committedKeys']],
             [h.public, True, [], [0]])

    for outcome, report, opposite in ((completed, 'committed', 'notCommitted'),
                                      ('crash', 'notCommitted', 'committed')):
        exact = History(runner, c, 'remote-delegation', **remote_config())
        exact.take(send, SENT)
        exact.take(POLL, outcome)
        endpoint = exact.take(POLL, reply('recipient', tag('joined', report=report)))
        verdict = exact.stop(report)
        c.equal('authoritative-report-singleton', [verdict['justified'], verdict['belief']], [True, [endpoint]])
        c.equal('opposite-report-rejected', exact.stop(opposite)['justified'], False)

    # Local revoke, receipt loss and recipient fencing are different cuts.
    local = History(runner, c, 'remote-delegation', **remote_config())
    local.take(send, SENT)
    local.take(cmd('local', 'revoke'), reply('local', 'revoked'))
    s = local.take(POLL, completed)
    c.equal('local-revoke-is-not-a-fence', [s['recipient']['revoked'], s['recipient']['committedKeys']], [False, [0]])
    local.take(cmd('local', 'localReceipt'), reply('local', 'rejected'))

    local = History(runner, c, 'remote-delegation', **remote_config())
    local.take(cmd('local', 'dispatch', key=1), SENT)
    local.take(POLL, completed)
    observed = local.take(cmd('local', 'localReceipt'), reply('local', 'received'))
    c.equal('receipt-records-addressed-key', [observed['local']['recorded'], observed['wire']], [1, 'idle'])
    local.take(POLL, reply('recipient', tag('joined', report='notCommitted')))
    c.equal('other-key-effect-is-not-query-effect', local.stop('notCommitted')['justified'], True)

    # Both capability configurations run as ordinary, compared Lean witnesses.
    for enabled in (False, True):
        fence = History(runner, c, 'remote-delegation', **remote_config(fenced=enabled))
        fence.take(send, SENT)
        fence.take(POLL, reply('recipient', 'fenced'))
        fenced_recipient = fence.take(POLL, completed, control=STALE_ADMISSION if enabled else None)['recipient']
        dedup = History(runner, c, 'remote-delegation', **remote_config(idempotent=enabled))
        dedup.take(send, SENT)
        dedup.take(POLL, completed)
        dedup.take(POLL, 'crash')
        dedup.take(send, SENT)
        dedup_recipient = dedup.take(POLL, completed, control=DUPLICATE_APPLICATION if enabled else None)['recipient']
        if enabled:
            c.equal('installed-fence-blocks-stale-application', fenced_recipient, dict(recipient(), revoked=True))
            c.equal('dedup-blocks-second-application', dedup_recipient, dict(recipient(), committedKeys=[0]))

    inflight = History(runner, c, 'durable-in-flight', keys=2, query=0, publicAck=True)
    launched = inflight.take(send, SENT)
    crashed = inflight.take(POLL, 'crash')
    c.equal('in-flight-crash-preserves-enqueue', crashed, dict(launched, localVol=None))
    early = tag('joined', report='notCommitted')
    inflight.reject_public(POLL, early, 'notCommitted', control=PREMATURE_JOIN)
    premature_effect = dict(crashed, recipient=dict(crashed['recipient'], revoked=True, joined=True))
    inflight.reject(POLL, reply('recipient', early), premature_effect)
    inflight.take(POLL, completed)
    inflight.take(POLL, reply('recipient', evidence))
    c.equal('drained-queue-authoritative-join', inflight.stop('committed')['justified'], True)


def composition(runner, c):
    h = History(runner, c, 'compositional-cert')
    c.equal('local-certificates', [h.facts[k] for k in ('leftSafety', 'rightSafety', 'leftObligation',
             'incompleteLeftSafety', 'deferralAsSupplyObligation', 'certificateSize')],
            [True, True, True, False, False, 4])
    h.take('right', dict(side='right', supplied=False))
    h.reject('right', dict(side='left', supplied=True), compose_state(True, True, False))
    left_only = h.take('left', dict(side='left', supplied=True), control=PEER_COUNTS_AS_OWN)
    c.equal('addressed-supply-does-not-complete-peer', left_only['rightDone'], False)
    both = h.take('right', dict(side='right', supplied=True), control=IGNORE_PEER_GATE)
    c.equal('peer-completion-updates-shared-gate', both, compose_state(False, True, True))
    c.equal('unit-projection-hides-completion', h.stop('bothDone')['justified'], False)


def split_winner(runner, c):
    h = History(runner, c, 'split-winner', keys=2, query=0)
    first, retry = CHILDREN
    for child in CHILDREN:
        h.take(cmd(child, 'grant'), reply(child, 'granted'))
    for child, outcome in ((first, 'applied'), (retry, 'deduplicated')):
        h.take(cmd(child, tag('dispatch', key=0)), reply(child, 'dispatched'))
        # The other child cannot run this attempt just because it has credit.
        other = retry if child == first else first
        h.take(cmd(other, 'commit'), reply(other, 'waiting'))
        h.take(cmd(child, 'commit'), reply(child, outcome), control=RETRY_ATTRIBUTION if child == first else None)
        if child == first:
            applied = h.state
            h.take(cmd(child, 'commit'), 'crash')
            c.equal('first-application-survives-wire-loss', h.state, dict(applied, wire=None))
    recorded = h.take(cmd(retry, 'recordWinner'), reply(retry, 'recorded'))
    # The prior addressed application is available in this exact audit trace;
    # the later single bookkeeping winner is a distinct coordinate.
    applications = [s['observation']['role'] for s in h.steps if isinstance(s['observation'], dict)
                    and s['observation']['reply'] == 'applied']
    winner = CHILDREN[recorded['ledger']['winner']]
    c.equal('first-effect-precedes-distinct-bookkeeping-winner', [applications, winner], [[first], retry])
    c.equal('one-effect-with-two-completions-and-stranded-credit',
            [recorded['ledger']['recipient']['committedKeys'], recorded['child1Done'], recorded['child2Done'],
             recorded['ledger']['parentBudget'], recorded['ledger']['c1Budget'], recorded['ledger']['c2Budget']],
            [[0], True, True, 0, 1, 1])
    refunded = h.take(cmd(first, 'refund'), reply(first, 'refunded'))
    c.equal('explicit-reclaim', [refunded['ledger']['parentBudget'], refunded['ledger']['c1Budget']], [1, 0])
    c.equal('refund-idempotent-without-new-grant', h.take(cmd(first, 'refund'), reply(first, 'refunded')), refunded)
    h.take(cmd(first, 'installFence'), reply(first, 'fenced'))
    h.take(cmd(first, 'joinAck'), reply(first, tag('joined', report='committed')))
    c.equal('split-audit-join', [h.stop(report)['justified'] for report in REPORTS], [True, False])


def generated_configs(rng):
    horizon, delay = rng.randint(1, 3), rng.randint(0, 3)
    capacity = rng.randrange(4)
    yield 'fence-tags', dict(holders=rng.randint(2, 4), horizon=horizon, delay=delay,
                             modulus=horizon + delay + rng.randint(0, 2))
    yield 'retention', dict(identities=4, capacity=rng.randrange(4), allow=rng.sample(range(4), rng.randint(1, 4)))
    yield 'mailbox', mail_config(capacity, rng.randint(0, capacity))
    yield 'mailbox-durable', mail_config(rng.randint(1, 4), 1)
    yield 'remote-delegation', remote_config(query=rng.randrange(2), fenced=rng.choice((False, True)),
                                             idempotent=rng.choice((False, True)), publicAck=rng.choice((False, True)))
    yield 'durable-in-flight', dict(keys=2, query=rng.randrange(2), publicAck=rng.choice((False, True)))
    yield 'split-winner', dict(keys=2, query=rng.randrange(2))
    yield 'compositional-cert', {}


def history_invariants(h):
    # Check closure with information not present in the bounded oracle state.
    if h.name == 'fence-tags':
        now, outstanding = 0, [None] * h.config['holders']
        window = h.config['horizon'] + h.config['delay']
        for step in h.steps:
            a, obs = step['command'], step['observation']
            if a['tag'] == 'acquire':
                now += 1
                outstanding[a['id']] = (now, False)
            elif obs == 'accepted':
                issued, spent = outstanding[a['id']]
                h.checks.equal('no-expired-or-repeated-acceptance', [now - issued < h.config['horizon'], spent], [True, False])
                outstanding[a['id']] = (issued, True)
        m = h.config['modulus']
        slots = [dict(tag=p[0] % m, spent=p[1]) if p and now - p[0] < window else None for p in outstanding]
        h.checks.equal('unbounded-fence-projection', h.state, dict(current=now % m, slots=slots))
    elif h.name == 'retention':
        receipts = [s['command']['id'] for s in reversed(h.steps) if s['observation'] == 'processed']
        h.checks.equal('retention-is-bounded-receipt-history', h.state['recent'], receipts[:h.config['capacity']])
    elif h.name == 'split-winner':
        ledger = h.state['ledger']
        h.checks.equal('conserved-credit', sum(ledger[k] for k in ('parentBudget', 'c1Budget', 'c2Budget')), 2)


def reports(h):
    if h.name == 'fence-tags':
        return [dict(id=0, live=live) for live in (True, False)]
    if h.name == 'retention':
        return [dict(id=0, status=status) for status in ('retained', 'unknown')]
    if h.name in MAILBOXES:
        return [h.state['store'] if h.name == 'mailbox-durable' else h.state]
    if h.name == 'compositional-cert':
        return ['leftDone', 'rightDone', 'bothDone']
    return list(REPORTS)


def generated(runner, c, seeds):
    for fixture in seeds:
        seed, length = fixture['seed'], fixture['steps']
        rng = random.Random(seed)
        for name, config in list(generated_configs(rng)):
            c.location = f'{name} seed={seed}'
            h = History(runner, c, name, **config)
            for i in range(length):
                c.location = f'{name} seed={seed} step={i}'
                command = rng.choice(h.commands)
                row = h.row(command)
                c.counts['generated_commands'] += 1
                if not row['ready']:
                    h.reject(command, 'impossible', h.state, ready=False)
                    continue
                pairs = unique(row['pairs'])
                selected = pairs[rng.choice(sorted(pairs))]
                h.reject(command, {'impossibleObservation': True}, selected['successor'])
                for alternative in pairs.values():
                    crossed = dict(selected, successor=alternative['successor'])
                    if (alternative['observation'] != selected['observation'] and key(crossed) not in pairs):
                        h.reject(command, crossed['observation'], crossed['successor'])
                        c.counts['generated_crossed_pairs'] += 1
                        break
                h.append(command, selected)
                history_invariants(h)
                c.counts['generated_steps'] += 1
            c.equal('generated-history-is-nonempty', bool(h.steps), True)
            for report in reports(h):
                h.stop(report)
            h.reject_public(h.steps[-1]['command'], {'impossiblePublicObservation': True}, reports(h)[0])
            c.counts['generated_histories'] += 1
        c.counts['seeds'] += 1


def read_seeds():
    seeds = json.loads((ROOT / 'tests/fixtures/oracle-seeds.json').read_text(encoding='utf-8'))
    if (not isinstance(seeds, list) or not seeds or
            any(not isinstance(s, dict) or set(s) != {'seed', 'steps'} or type(s['seed']) is not int
                or type(s['steps']) is not int or not 1 <= s['steps'] <= 30 for s in seeds) or
            len({s['seed'] for s in seeds}) != len(seeds)):
        raise InfrastructureError('expected distinct integer seeds with 1–30 commands each')
    return seeds


def outcome_index(row, observation):
    matches = [i for i, p in enumerate(row['pairs']) if p['observation'] == observation]
    if len(matches) != 1:
        raise InfrastructureError(f'control expected one outcome for {observation!r}, found {len(matches)}')
    return matches[0]


def outcome(row, observation):
    return row['pairs'][outcome_index(row, observation)]


def replace_outcome(row, observation, change):
    i = outcome_index(row, observation)
    pairs = row['pairs'].copy()
    pairs[i] = change(pairs[i])
    return dict(row, pairs=pairs)


def conflate_fresh_with_unknown(query, base, op, fields, _result):
    steps = fields['steps']
    return query(base, op, steps=steps[:-1] + [dict(steps[-1], publicObservation='unknown')],
                 report=fields['report'])


def admit_into_reserve(query, base, op, fields, result):
    work = arrival('work', 1)
    unreserved = query(dict(base, config=dict(base['config'], reserve=0)), op, **fields)
    accepted = outcome(unreserved, mail_observation(work, 'accepted'))
    return replace_outcome(result, mail_observation(work, 'refused'), lambda _: accepted)


def enqueue_instead_of_withdraw(query, base, op, fields, result):
    # Report a synchronous withdrawal but take the store from cancel admission.
    admitted = query(base, op, state=fields['state'], command=ENV)
    cancel = arrival('cancel', fields['command']['id'])
    queued = outcome(admitted, mail_observation(cancel, 'accepted'))['successor']
    return replace_outcome(result, tag('withdraw', result=True), lambda p: dict(p, successor=queued))


def bypass_fifo_head(query, base, op, fields, result):
    # A priority scheduler services the queued cancellation ahead of the work.
    state = fields['state']
    work, cancel = state['queue']
    priority = query(base, op, state=dict(state, queue=[cancel, work]), command=fields['command'])
    serviced = outcome(priority, mail_observation(SERVICE, tag('tooLate', id=cancel['id'])))
    return replace_outcome(result, mail_observation(SERVICE, tag('processed', id=work['id'])),
                           lambda _: serviced)


def lose_admitted_work(_query, _base, _op, _fields, result):
    def clear_queue(p):
        state = p['successor']
        return dict(p, successor=dict(state, store=dict(state['store'], queue=[])))

    return replace_outcome(result, tag('crash'), clear_queue)


def accept_crossed_trace(_query, _base, _op, fields, result):
    changed = dict(result, valid=True, physical=True, endpoint=fields['steps'][-1]['successor'])
    del changed['at']
    return changed


def justify_ambiguous_stop(_query, _base, _op, _fields, result):
    return dict(result, justified=True)


def disable_capability(capability, query, base, op, fields, _result):
    return query(dict(base, config=dict(base['config'], **{capability: False})), op, **fields)


def join_with_pending_work(query, base, _op, fields, result):
    # Preserve the actual durable enqueue and manufacture a quiescent report
    # anyway. The prefix belief supplies the post-local-crash state.
    prefix = query(base, 'belief', steps=fields['steps'][:-1])
    pending = [s for s in prefix['belief'] if s['recipientQueue'] is not None and s['localVol'] is None]
    if len(pending) != 1:
        raise InfrastructureError(f'control expected one crashed state with queued work, found {len(pending)}')
    state = pending[0]
    joined_state = dict(state, recipient=dict(state['recipient'], revoked=True, joined=True))
    return dict(result, compatible=True, belief=[joined_state], justified=True)


def treat_supply_as_aggregate(_query, _base, _op, fields, result):
    obs = dict(side=fields['command'], supplied=True)
    return replace_outcome(result, obs, lambda p: dict(p, successor=dict(p['successor'], rightDone=True)))


def ignore_shared_gate(_query, _base, _op, fields, result):
    obs = dict(side=fields['command'], supplied=True)
    gate = fields['state']['gate']
    return replace_outcome(result, obs, lambda p: dict(p, successor=dict(p['successor'], gate=gate)))


def misattribute_first_application(_query, _base, _op, _fields, result):
    first, retry = CHILDREN
    return replace_outcome(result, reply(first, 'applied'),
                           lambda p: pair(reply(retry, 'applied'), p['successor']))


def run_mutants(c, records):
    variants = (
        (FRESH_AFTER_EVICTION, fence_retention, conflate_fresh_with_unknown),
        (WORK_CONSUMES_RESERVE, mailboxes, admit_into_reserve),
        (QUEUE_INSTEAD_OF_WITHDRAW, mailboxes, enqueue_instead_of_withdraw),
        (SERVICE_STRANDS_HEAD, mailboxes, bypass_fifo_head),
        (CRASH_LOSES_ADMISSION, mailboxes, lose_admitted_work),
        (CROSSED_MARGINALS, remote_evidence, accept_crossed_trace),
        (QUIET_STOP, remote_evidence, justify_ambiguous_stop),
        (STALE_ADMISSION, remote_evidence, partial(disable_capability, 'fenced')),
        (DUPLICATE_APPLICATION, remote_evidence, partial(disable_capability, 'idempotent')),
        (PREMATURE_JOIN, remote_evidence, join_with_pending_work),
        (PEER_COUNTS_AS_OWN, composition, treat_supply_as_aggregate),
        (IGNORE_PEER_GATE, composition, ignore_shared_gate),
        (RETRY_ATTRIBUTION, split_winner, misattribute_first_application),
    )
    labels = {label for label, _, _ in variants}
    if len(labels) != len(variants) or labels != records.keys():
        raise InfrastructureError('each registered control must target one queried baseline exchange')
    for label, fixture, mutate in variants:
        checks = Checks()
        checks.location = fixture.__name__
        runner = Runner(records, (label, mutate))
        try:
            with runner:
                fixture(runner, checks)
        except Mismatch as exc:
            if exc.name != label or runner.applied != 1:
                raise InfrastructureError(f'{label}: unexpected rejection: {exc}') from exc
        else:
            if runner.applied != 1:
                raise InfrastructureError(f'{label}: did not exercise its control site')
            raise Mismatch(label, 'mutation survived')
        print(f'REJECT {label}')
        c.counts['rejected_mutants'] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants', action='store_true', help='also require each named Lean response control to be rejected')
    records = {} if parser.parse_args().mutants else None
    c = Checks()
    seeds = read_seeds()
    with Runner(records) as runner:
        for fixture in (fence_retention, mailboxes, remote_evidence, composition, split_winner):
            c.location = fixture.__name__
            fixture(runner, c)
            c.counts['witness_fixtures'] += 1
        generated(runner, c, seeds)
        c.equal('all-fixture-seeds-exercised', c.counts['seeds'], len(seeds))
    if records is not None:
        run_mutants(c, records)
    print(f'PASS Lean-model checks: {json.dumps(c.counts, sort_keys=True)}')


if __name__ == '__main__':
    try:
        main()
    except Mismatch as exc:
        print(f'FAIL named mismatch: {exc}', file=sys.stderr)
        sys.exit(1)
    except Exception as exc:
        print(f'ERROR harness/infrastructure: {type(exc).__name__}: {exc}', file=sys.stderr)
        sys.exit(2)
