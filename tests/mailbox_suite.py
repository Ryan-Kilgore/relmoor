"""Compare actual atomic SQL mailbox outcomes with paired Lean rows across restart."""
from contextlib import contextmanager
import json
from subprocess import PIPE, Popen

from fixture import ROOT


def tagged(tag, **fields):
    return dict(tag=tag, **fields)


class MailboxComparison:
    def __init__(self, f, oracle, capacity, reserve, identities):
        self.f, self.oracle = f, oracle
        self.id = f.call('ctl', 'mail_open', capacity=capacity, reserve=reserve)['mailbox']
        offers = [tagged('arrive', item=tagged(kind, id=i))
                  for kind in ('work', 'cancel') for i in range(identities)]
        offers += [tagged('service'), tagged('defer')]
        self.config = dict(capacity=capacity, reserve=reserve, commandIds=identities, offers=offers)
        self.state = self.ask('info')['initial']
        self.check_store()

    def ask(self, op, **fields):
        req = dict(protocol='core3-oracle/v1', model='mailbox', config=self.config, op=op, **fields)
        self.oracle.stdin.write(json.dumps(req) + '\n')
        self.oracle.stdin.flush()
        reply = json.loads(self.oracle.stdout.readline())
        assert reply['ok'], reply
        return reply['result']

    def check_store(self):
        assert self.f.call('ctl', 'mail_view', mailbox=self.id) == self.state, 'volatile-inbox/runtime-mailbox'

    def drive(self, command, ident=None):
        args = {} if ident is None else dict(id=ident)
        act = tagged('withdraw', id=ident) if command == 'withdraw' else tagged('environment')
        row = self.ask('successors', state=self.state, command=act)
        assert row['ready']
        actual = self.f.call('ctl', 'mail', mailbox=self.id, command=command, **args)
        notice = actual['observation']
        assert any((p['observation'], p['successor']) == (notice, actual['store']) for p in row['pairs']), (
            'drop-paired-outcome/runtime-mailbox', command, ident, self.state, actual, row)
        if command != 'withdraw':
            event = (tagged('arrive', item=tagged(command, id=ident))
                     if command in ('work', 'cancel') else tagged(command))
            assert notice['event'] == event, 'runtime-mailbox-selected-offer'
        self.state = actual['store']
        return notice['result']


@contextmanager
def oracle_session():
    with Popen(['bash', 'oracle/lean/oracle.sh', 'run'], cwd=ROOT, stdin=PIPE, stdout=PIPE,
               text=True, encoding='utf-8') as oracle:
        yield oracle
        oracle.stdin.close()
        assert oracle.wait(timeout=10) == 0 and not oracle.stdout.read()


def run(f):
    with oracle_session() as oracle:
        mailbox = MailboxComparison(f, oracle, capacity=2, reserve=1, identities=2)

        def drive(command, ident=None, expected=None):
            assert mailbox.drive(command, ident) == expected, 'bad-cancel-admission/runtime-mailbox'

        drive('work', 0, 'accepted')
        drive('work', 1, 'refused')
        drive('cancel', 0, 'accepted')
        f.restart()
        mailbox.check_store()
        drive('service', expected=tagged('processed', id=0))
        drive('service', expected=tagged('tooLate', id=0))
        drive('cancel', 1, 'accepted')
        drive('work', 1, 'accepted')
        drive('withdraw', 1, True)
        drive('service', expected=tagged('tooLate', id=1))
        drive('defer', expected='deferred')
    print('PASS runtime mailbox: paired FIFO/cancel rows against Lean after immediate restart', flush=True)
