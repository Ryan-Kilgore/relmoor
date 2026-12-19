"""Exercise external recipient fault triggers independently of the extension."""
from pathlib import Path
from tempfile import TemporaryDirectory

from fixture import Channel, PYTHON, ROOT, TESTS


def run():
    tmp = ROOT / '.local/t'
    tmp.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix='r-', dir=tmp) as d:
        path = Path(d) / 'external.sqlite'
        p = Channel(*PYTHON, TESTS / 'recipient.py', path)
        cap = dict(fenced=True, idempotent=True, readback=True, quiescence=True,
                   cancellation=False, attribution=True)

        def offer(operation, attempt, generation, key, capabilities=cap):
            dispatch = dict(operation=operation, attempt=attempt, generation=generation,
                            key=key, recipient='sim', payload={'result': key})
            assert p.request('offer', dispatch=dispatch, capabilities=capabilities) == {'pending': True}

        try:
            offer(1, 1, 1, 'strong')
            assert p.request('deliver', attempt=1, loseReceipt=True) == dict(lost=True, evidence=None)
            p.proc.kill()
            p.proc.wait(timeout=10)
            p.close()
            p = Channel(*PYTHON, TESTS / 'recipient.py', path)
            r = p.request('readback', recipient='sim', key='strong')['evidence']
            assert (r['kind'], r['firstAttempt']) == ('readbackPresent', 1)
            offer(1, 2, 2, 'strong')
            assert p.request('deliver', attempt=2)['evidence'] == dict(
                kind='deduplicated', value={'result': 'strong'}, firstAttempt=1, fence=False, drained=False)
            offer(1, 3, 2, 'strong')
            assert p.request('fence', recipient='sim', key='strong', generation=3) == dict(installed=True)
            assert p.request('join', recipient='sim', key='strong', generation=2) == dict(evidence=None)
            assert p.request('cancel', attempt=3) == dict(canceled=False)
            r = p.request('deliver', attempt=3)['evidence']
            assert r['kind'] == 'rejected' and r['fence'] and not r['drained']
            r = p.request('join', recipient='sim', key='strong', generation=2)['evidence']
            assert r['kind'] == 'joinedCommitted' and r['firstAttempt'] == 1 and r['fence'] and r['drained']

            weak = dict(cap, fenced=False, idempotent=False, attribution=False, quiescence=False)
            offer(2, 4, 1, 'weak', weak)
            before = p.request('readback', recipient='sim', key='weak')['evidence']
            assert before['kind'] == 'readbackAbsent' and not before['drained']
            assert p.request('fence', recipient='sim', key='weak', generation=2) == dict(installed=False)
            assert p.request('deliver', attempt=4)['evidence']['kind'] == 'applied'
            offer(2, 5, 2, 'weak', weak)
            r = p.request('deliver', attempt=5)['evidence']
            assert r['kind'] == 'applied' and r['firstAttempt'] is None
            assert p.request('join', recipient='sim', key='weak', generation=2) == dict(evidence=None)

            cancel_readback_off = dict(cap, cancellation=True, readback=False)
            offer(3, 6, 1, 'canceled', cancel_readback_off)
            assert p.request('cancel', attempt=6) == dict(canceled=True)
            assert p.request('readback', recipient='sim', key='canceled') == dict(evidence=None)
            assert p.request('join', recipient='sim', key='canceled', generation=1) == dict(evidence=None)
            p.request('fence', recipient='sim', key='canceled', generation=2)
            r = p.request('join', recipient='sim', key='canceled', generation=1)['evidence']
            assert r['kind'] == 'joinedNotCommitted' and r['fence'] and r['drained']

            result = p.request('inspect')
            assert [(x['operation'], x['attempt']) for x in result['effects']] == [(1, 1), (2, 4), (2, 5)]
            assert not result['pending'] and p.request('inspect')['calls'] == result['calls']
            print(f"PASS simulator fault triggers: {result['calls']} calls, three physical applications, zero pending")
        finally:
            p.close()
