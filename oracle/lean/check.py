"""Phase 1 protocol witnesses, using the pinned Lean runner as a subprocess."""
import json
from pathlib import Path
from subprocess import PIPE, Popen

PROTOCOL = 'core3-oracle/v1'
ROOT = Path(__file__).resolve().parents[2]


class Oracle:
    def __init__(self, process, name, **config):
        self.process = process
        self.request = dict(protocol=PROTOCOL, model=name, config=config)
        self.info = self.call('info')
        self.initial = self.info['initial']
        self.steps = []
        self.public = []
        self.state = self.initial

    def exchange(self, line):
        self.process.stdin.write(line + '\n')
        self.process.stdin.flush()
        response = json.loads(self.process.stdout.readline())
        assert response['protocol'] == PROTOCOL, response
        return response

    def call(self, op, **kwargs):
        response = self.exchange(json.dumps(dict(self.request, op=op, **kwargs)))
        assert response['ok'], response
        return response['result']

    def row(self, cmd):
        return self.call('successors', state=self.state, command=cmd)

    def take(self, cmd, obs):
        row = self.row(cmd)
        assert row['permitted'] and row['ready'], row
        pairs = [p for p in row['pairs'] if p['observation'] == obs]
        assert len(pairs) == 1, (obs, row)
        pair = pairs[0]
        self.state = pair['successor']
        self.steps.append(dict(command=cmd, observation=obs, successor=self.state))
        self.public.append(dict(command=cmd, publicObservation=pair['publicObservation']))
        return self.state

    def trace(self):
        assert self.call('trace', steps=self.steps) == dict(
            valid=True, physical=True, ready=True, endpoint=self.state)


def tagged(tag, **fields):
    return dict(tag=tag, **fields)


def command(role, action, **fields):
    return dict(role=role, command=action, **fields)


def reply(role, value):
    return dict(role=role, reply=value)


POLL = command('recipient', 'poll')
SEND = command('local', 'dispatch', key=0)
SENT = reply('local', 'sent')


def check_fence(process):
    o = Oracle(process, 'fence-tags', holders=2, horizon=1, delay=1, modulus=2)
    acquire = tagged('acquire', id=0)
    act = tagged('act', id=0)
    assert o.call('permitted', state=o.state)['commands'] == [acquire, tagged('acquire', id=1)]
    assert o.row(act) == dict(permitted=False, ready=False, pairs=[])
    assert o.take(acquire, 'acquired') == dict(current=1, slots=[dict(tag=1, spent=False), None])
    assert o.take(act, 'accepted')['slots'][0]['spent']
    o.take(act, 'spent')
    o.take(tagged('acquire', id=1), 'acquired')
    o.take(act, 'stale')
    assert o.take(tagged('acquire', id=1), 'acquired')['slots'][0] is None
    assert not o.row(act)['permitted']
    o.trace()


def check_retention(process):
    o = Oracle(process, 'retention', identities=2, capacity=1, allow=[0, 1])
    assert o.take(tagged('submit', id=0), 'processed') == dict(recent=[0])
    assert o.take(tagged('submit', id=0), 'retained') == dict(recent=[0])
    assert o.take(tagged('submit', id=1), 'processed') == dict(recent=[1])
    o.take(tagged('probe', id=0), 'unknown')
    o.trace()
    assert o.call('stop', report=dict(id=0, status='unknown'), steps=o.public)['justified']
    assert not o.call('stop', report=dict(id=0, status='retained'), steps=o.public)['justified']
    bogus = [dict(command=tagged('probe', id=0), publicObservation='fresh')]
    out = o.call('stop', report=dict(id=0, status='unknown'), steps=bogus)
    assert not out['compatible'] and not out['justified'], out


def check_mailboxes(process):
    work = tagged('work', id=0)
    arrive = tagged('arrive', item=work)
    reserve = tagged('arrive', item=tagged('cancel', id=0))
    service = tagged('service')
    env = tagged('environment')
    config = dict(capacity=2, reserve=1, commandIds=2, offers=[arrive, reserve, service])
    o = Oracle(process, 'mailbox', **config)
    accepted = tagged('environment', event=arrive, result='accepted')
    assert o.take(env, accepted) == dict(processed=[], withdrawn=[], queue=[work])
    o.take(env, tagged('environment', event=reserve, result='accepted'))
    withdrawn = o.take(tagged('withdraw', id=0), tagged('withdraw', result=True))
    assert withdrawn == dict(processed=[], withdrawn=[0], queue=[reserve['item']])
    o.take(env, tagged('environment', event=service, result=tagged('tooLate', id=0)))
    o.trace()

    idle = Oracle(process, 'mailbox', **dict(config, offers=[]))
    assert env in idle.call('permitted', state=idle.state)['commands']
    assert idle.row(env) == dict(permitted=True, ready=False, pairs=[])

    d = Oracle(process, 'mailbox-durable', **config)
    assert len(d.row(env)['pairs']) == 4
    enqueued = d.take(env, tagged('normal', observation=accepted))
    assert enqueued['cache'] and enqueued['store']['queue'] == [work]
    assert d.take(env, tagged('crash')) == dict(enqueued, cache=False)
    wrong = [d.steps[0], dict(d.steps[1], successor=dict(d.state, store=o.initial))]
    assert d.call('trace', steps=wrong) == dict(valid=False, physical=False, ready=True, at=1)
    d.take(env, tagged('normal', observation=tagged('environment', event=service,
                                                   result=tagged('processed', id=0))))
    d.trace()


def check_public_cut(process):
    for ack in (False, True):
        o = Oracle(process, 'remote-delegation', keys=2, query=0,
                   fenced=True, idempotent=True, publicAck=ack)
        o.take(SEND, SENT)
        pending = o.state
        row = o.row(POLL)
        assert len(row['pairs']) == 4, row
        o.take(POLL, reply('recipient', 'completed'))
        assert o.state['recipient']['committedKeys'] == [0]
        # These observations and states occur individually, but not in this pair.
        crossed = [o.steps[0], dict(o.steps[1], successor=pending)]
        assert o.call('trace', steps=crossed) == dict(valid=False, physical=False, ready=True, at=1)
        o.take(POLL, 'crash')
        joined = tagged('joined', report='committed')
        o.take(POLL, reply('recipient', joined))
        o.trace()
        yes = o.call('stop', steps=o.public, report='committed')
        no = o.call('stop', steps=o.public, report='notCommitted')
        assert yes['compatible'] and yes['justified'] is ack and not no['justified']
        if not ack:
            keys = {tuple(s['recipient']['committedKeys']) for s in yes['belief'] if s['recipient']['joined']}
            assert keys == {(), (0,)}, yes

    for fenced in (False, True):
        o = Oracle(process, 'remote-delegation', keys=1, query=0,
                   fenced=fenced, idempotent=True, publicAck=True)
        o.take(SEND, SENT)
        o.take(POLL, reply('recipient', 'fenced'))
        r = o.take(POLL, reply('recipient', 'completed'))['recipient']
        assert r['orphan'] is not fenced and r['committedKeys'] == ([] if fenced else [0])
        o.trace()

    for idempotent in (False, True):
        o = Oracle(process, 'remote-delegation', keys=1, query=0,
                   fenced=True, idempotent=idempotent, publicAck=True)
        o.take(SEND, SENT)
        o.take(POLL, reply('recipient', 'completed'))
        o.take(POLL, 'crash')
        o.take(SEND, SENT)
        r = o.take(POLL, reply('recipient', 'completed'))['recipient']
        assert r['dup'] is not idempotent and r['committedKeys'] == ([0] if idempotent else [0, 0])
        o.trace()


def check_in_flight(process):
    o = Oracle(process, 'durable-in-flight', keys=1, query=0, publicAck=True)
    o.take(SEND, SENT)
    s = o.take(POLL, 'crash')
    assert s['recipientQueue'] == 0 and s['localVol'] is None
    row = o.row(POLL)['pairs']
    assert not any(isinstance(p['observation'], dict) and isinstance(p['observation']['reply'], dict)
                   for p in row), row
    s = o.take(POLL, reply('recipient', 'completed'))
    assert s['recipientQueue'] is None and s['recipient']['committedKeys'] == [0]
    o.take(POLL, reply('recipient', tagged('joined', report='committed')))
    assert o.call('stop', steps=o.public, report='committed')['justified']
    o.trace()


def check_split(process):
    o = Oracle(process, 'split-winner', keys=1, query=0)
    c1, c2 = 'child1', 'child2'
    for child in (c1, c2):
        o.take(command(child, 'grant'), reply(child, 'granted'))
    o.take(command(c1, tagged('dispatch', key=0)), reply(c1, 'dispatched'))
    s = o.take(command(c1, 'commit'), reply(c1, 'applied'))
    assert s['child1Done'] and not s['child2Done'] and s['ledger']['winner'] is None
    o.take(command(c1, 'commit'), 'crash')
    o.take(command(c2, tagged('dispatch', key=0)), reply(c2, 'dispatched'))
    s = o.take(command(c2, 'commit'), reply(c2, 'deduplicated'))
    assert s['child2Done'] and s['ledger']['recipient']['committedKeys'] == [0]
    s = o.take(command(c2, 'recordWinner'), reply(c2, 'recorded'))
    assert s['ledger']['winner'] is True and s['ledger']['parentBudget'] == 0
    s = o.take(command(c1, 'refund'), reply(c1, 'refunded'))
    assert s['ledger']['parentBudget'] == 1 and s['ledger']['c1Budget'] == 0
    assert o.take(command(c1, 'refund'), reply(c1, 'refunded')) == s
    o.trace()


def check_composition(process):
    o = Oracle(process, 'compositional-cert')
    facts = o.info['facts']
    assert facts['leftSafety'] and facts['rightSafety'] and facts['leftObligation']
    assert not facts['deferralAsSupplyObligation'] and not facts['incompleteLeftSafety']
    assert not o.take('right', dict(side='right', supplied=False))['leftDone']
    o.take('left', dict(side='left', supplied=True))
    o.take('right', dict(side='right', supplied=True))
    assert o.state['leftDone'] and o.state['rightDone']
    o.trace()
    assert not o.call('stop', steps=o.public, report='bothDone')['justified']
    assert not o.exchange('not JSON')['ok']
    assert o.call('info') == o.info  # Bad input didn't terminate the stream.


def main():
    with Popen(['bash', 'oracle/lean/oracle.sh', 'run'], cwd=ROOT, stdin=PIPE, stdout=PIPE,
               text=True, encoding='utf-8') as process:
        for check in (check_fence, check_retention, check_mailboxes, check_public_cut,
                      check_in_flight, check_split, check_composition):
            check(process)
            print(f'PASS: {check.__name__}', flush=True)
        process.stdin.close()
        assert process.wait(timeout=10) == 0
        assert not process.stdout.read(), 'unexpected non-response output'


if __name__ == '__main__':
    main()
