#!/usr/bin/env python3
"""Fixed-command witnesses against the frozen oracle, not a controller certificate."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'tests'))
from oracle_suite import POLL, PROTOCOL, SENT, Runner, cmd, remote_config, reply, tag

OUTCOMES = {'committed': reply('recipient', 'completed'), 'notCommitted': 'crash'}
SEND = cmd('local', 'dispatch', key=0)


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def witness(runner, report, *, public_ack, crossed=False):
    base = dict(protocol=PROTOCOL, model='remote-delegation', config=remote_config(publicAck=public_ack))

    def call(op, **fields):
        print('oracle request:', json.dumps(dict(base, op=op, **fields)), flush=True)
        result = runner.call(base, op, **fields)
        print('oracle response:', json.dumps(dict(protocol=PROTOCOL, ok=True, result=result)), flush=True)
        return result

    info = call('info')
    require(info['model'] == base['model'] and info['config'] == base['config'], 'oracle changed model/config')
    state = info['initial']
    steps, public = [], []
    for command, observation in ((SEND, SENT), (POLL, OUTCOMES[report]),
                                 (POLL, reply('recipient', tag('joined', report=report)))):
        require(command in info['commands'], 'witness command missing from oracle menu')
        row = call('successors', state=state, command=command)
        pair, = [p for p in row['pairs'] if p['observation'] == observation]
        require(row['permitted'] and row['ready'], 'witness row not ready')
        if crossed and len(steps) == 1:
            require(any(p['successor'] == state for p in row['pairs']), 'pending marginal missing')
            rejected = call('trace', steps=steps + [dict(command=command, observation=observation, successor=state)])
            require(rejected == dict(valid=False, physical=False, ready=True, at=1), 'crossed pair was not rejected')
            print('PASS: checker control rejected completion observation crossed with pending successor', flush=True)
        state = pair['successor']
        steps.append(dict(command=command, observation=pair['observation'], successor=state))
        public.append(dict(command=command, publicObservation=pair['publicObservation']))
    require(call('trace', steps=steps) == dict(valid=True, physical=True, ready=True, endpoint=state),
            'whole paired trace not accepted')
    return call, public, state


def exposed(runner, report):
    call, public, endpoint = witness(runner, report, public_ack=True)
    expected = dict(compatible=True, ready=True, belief=[endpoint])
    require(call('belief', steps=public) == expected, 'exposed join was not singleton')
    for candidate in OUTCOMES:
        require(call('stop', steps=public, report=candidate) == dict(expected, justified=candidate == report),
                f'exposed {report} did not justify only its own report')
    print(f'PASS: authentic exposed join justifies only {report}', flush=True)


def assert_authoritative_join(report: str) -> None:
    """Premise comparison after verifying identity, provenance, success and drain outside the oracle."""
    with Runner() as runner:
        exposed(runner, report)


def main():
    with Runner() as runner:
        call, public, done = witness(runner, 'committed', public_ack=False, crossed=True)
        _, other_public, pending = witness(runner, 'notCommitted', public_ack=False)
        require(public == other_public and done != pending, 'hidden worlds do not share their public word')
        belief = call('belief', steps=public)
        require(belief['compatible'] and belief['ready'] and done in belief['belief'] and pending in belief['belief'],
                'hidden belief does not contain both endpoints')
        for report in OUTCOMES:
            require(call('stop', steps=public, report=report) == dict(belief, justified=False),
                    f'hidden history incorrectly justifies {report}')
        print(f'PASS: identical hidden public words, {len(belief["belief"])} compatible endpoints, neither definite stop justified',
              flush=True)
        for report in OUTCOMES:
            exposed(runner, report)


if __name__ == '__main__':
    main()
