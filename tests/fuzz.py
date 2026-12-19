"""Seeded differential mailbox and definition-input fuzzing on the loaded extension."""
from copy import deepcopy
from random import Random

from fixture import SqlError
from mailbox_suite import MailboxComparison, oracle_session

SEEDS = (0xc03a, 0xc03b, 0xc03c, 0xc03d)
LIMITS = ((0, 0), (2, 1), (3, 0), (5, 3))
EDGES_PER_SEED = 128
DEFINITIONS_PER_SEED = 32


def fuzz_mail(f, oracle, rng, capacity, reserve):
    n = 12
    mailbox = MailboxComparison(f, oracle, capacity, reserve, n)
    commands = ['work', 'work', 'cancel', 'withdraw', 'service', 'service', 'defer']
    seen = set()
    for i in range(EDGES_PER_SEED):
        act = rng.choice(commands)
        ident = rng.randrange(n) if act in {'work', 'cancel', 'withdraw'} else None
        result = mailbox.drive(act, ident)
        seen.add(result['tag'] if isinstance(result, dict) else result)
        if i % 17 == 0:
            mailbox.check_store()
    assert {'deferred', 'empty', 'refused'} <= seen
    if capacity > reserve:
        assert 'accepted' in seen and 'processed' in seen
    mailbox.check_store()


def fuzz_defs(f, rng, seed):
    name = f'fuzz-graph-{seed:x}'
    for i in range(DEFINITIONS_PER_SEED):
        start = f'n-{rng.getrandbits(32):08x}'
        choice = rng.randrange(1 << 20)
        value = dict(number=rng.getrandbits(63), tag=f'round-{i}')
        graph = dict(start=start, edges=[
            {'from': start, 'command': 'tick', 'to': 'done', 'kind': 'finish',
             'when': f'$.input.choice == {choice}', 'value': value},
            {'from': start, 'command': 'tick', 'to': 'done', 'kind': 'finish',
             'when': f'$.input.choice != {choice}', 'value': 'miss'},
        ])
        revision = f.call('ctl', 'publish', name=name, definition=graph)['revision']
        malformed = deepcopy(graph)
        form = i % 4
        if form == 0:
            del malformed['start']
        elif form == 1:
            malformed['edges'][0]['kind'] = f'not-a-primitive-{rng.getrandbits(31):08x}'
        elif form == 2:
            malformed['edges'] = {'instead': 'an object'}
        else:
            malformed['edges'][0]['when'] = '($invalid['
        try:
            f.call('ctl', 'publish', name=name, definition=malformed)
        except SqlError as error:
            assert error.sqlstate in {'22023', '22P02', '42601', '2203B'}, ('fuzz-invalid-definition', error)
        else:
            raise AssertionError(('fuzz-malformed-definition-accepted', seed, form, malformed))
        wants_match = rng.choice([False, True])
        chosen = choice if wants_match else choice + 1
        run = f.call('ctl', 'admit', name=name, input={'choice': chosen}, budget=0)
        out = f.call('ctl', 'step', run=run['run'], command='tick')
        assert run['revision'] == out['revision'] == revision, 'fuzz-invalid-publication-cannot-move-alias'
        assert out['status'] == 'done' and out['value'] == (value if wants_match else 'miss'), 'fuzz-pinned-guard'


def run(f):
    with oracle_session() as oracle:
        for seed, (capacity, reserve) in zip(SEEDS, LIMITS, strict=True):
            rng = Random(seed)
            fuzz_mail(f, oracle, rng, capacity, reserve)
            fuzz_defs(f, rng, seed)
            print(f'PASS fuzz seed={seed:#x} capacity={capacity} reserve={reserve} '
                  f'mail-steps={EDGES_PER_SEED} valid-definitions={DEFINITIONS_PER_SEED} '
                  f'invalid-definitions={DEFINITIONS_PER_SEED}', flush=True)
