#!/usr/bin/env python3
"""Compare consumer rows exhaustively in small scopes and exercise loaded SQL mailbox branches.

From the checkout root, with the pinned oracle and extension already built:
    python3 -I -B extension/tools/consumer_coverage.py
"""
import argparse
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from hashlib import file_digest
import json
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests'))
from fixture import DEFAULT_PG_CONFIG, Fixture
from oracle_suite import (CHILDREN, DEFER, ENV, MAILBOXES, POLL, PROTOCOL, REPORTS,
                          SERVICE, Mismatch, Runner, arrival, cmd, expected_row, key,
                          model_inputs, remote_config, tag, terminal, unique)


@dataclass(frozen=True)
class Case:
    label: str
    model: str
    config: dict
    row_depth: int | None = None
    sql: bool = False


def cases():
    yield Case('minimum-modulus', 'fence-tags', dict(holders=2, horizon=1, delay=1, modulus=2))
    yield Case('spare-tag', 'fence-tags', dict(holders=2, horizon=2, delay=1, modulus=4))
    yield Case('eviction', 'retention', dict(identities=2, capacity=1, allow=[0, 1]))
    yield Case('selective-miss-policy', 'retention', dict(identities=2, capacity=1, allow=[0]))
    offers = [arrival(kind, i) for kind in ('work', 'cancel') for i in range(2)] + [SERVICE, DEFER]
    box = dict(capacity=2, reserve=1, commandIds=2, offers=offers)
    yield Case('one-cancel-slot', 'mailbox', box, sql=True)
    yield Case('two-work-and-two-cancel-slots', 'mailbox', dict(box, capacity=4, reserve=2), sql=True)
    yield Case('no-environment-offers', 'mailbox', dict(box, offers=[]))
    yield Case('one-cancel-slot', 'mailbox-durable', box)
    yield Case('crash-only-environment', 'mailbox-durable', dict(box, offers=[]))
    yield Case('strong-visible-join', 'remote-delegation', remote_config())
    yield Case('strong-hidden-join', 'remote-delegation', remote_config(publicAck=False))
    yield Case('weak-fence-only', 'remote-delegation', remote_config(fenced=False))
    # With deduplication disabled a key can be appended arbitrarily often.
    yield Case('weak-idempotence-only', 'remote-delegation', remote_config(idempotent=False), row_depth=8)
    for ack in (True, False):
        yield Case('visible-join' if ack else 'hidden-join', 'durable-in-flight',
                   dict(keys=2, query=0, publicAck=ack))
    yield Case('two-children-two-keys', 'split-winner', dict(keys=2, query=0))
    yield Case('two-addressed-children', 'compositional-cert', {})


def check(obligation, actual, wanted, **context):
    if key(actual) != key(wanted):
        raise Mismatch(obligation, key(dict(context, actual=actual, expected=wanted)))


@dataclass
class Node:
    state: dict
    depth: int = 0
    parent: 'Node | None' = None
    command: object = None
    edge: dict | None = None

    def prefix(self):
        steps = []
        node = self
        while node.parent is not None:
            steps.append(dict(command=node.command, observation=node.edge['observation'], successor=node.state))
            node = node.parent
        return list(reversed(steps))


def tally(counter):
    """Expand canonical JSON bucket keys as structured observations."""
    return [dict(value=json.loads(value), count=count) for value, count in sorted(counter.items())]


def physical(case, ask):
    name, config = case.model, case.config
    initial, commands = model_inputs(name, config)
    check('initial-and-command-universe', {k: v for k, v in ask('info').items() if k != 'facts'},
          dict(model=name, config=config, initial=initial, commands=commands))
    root = Node(initial)
    pending = deque([root])
    nodes = {key(initial): root}
    expanded_at_depth, states_at_depth = Counter(), Counter({0: 1})
    totals = [Counter(rows=0, permitted=0, ready=0, outcomes=0) for _ in commands]
    observations = [Counter() for _ in commands]
    sql_rows = {}
    witnesses = {}
    while pending:
        node = pending.popleft()
        if case.row_depth is not None and node.depth > case.row_depth:
            break  # FIFO: every state at smaller depth has had all its rows checked.
        state = node.state
        expanded_at_depth[node.depth] += 1
        allowed = []
        entries = []
        for command, counts, observed in zip(commands, totals, observations, strict=True):
            permission, pairs = expected_row(name, config, state, command)
            ready = permission and bool(pairs)
            actual = ask('successors', state=state, command=command)
            check('paired-successor-row', dict(actual, pairs=sorted(map(key, actual['pairs']))),
                  dict(permitted=permission, ready=ready, pairs=sorted(map(key, pairs))),
                  state=state, command=command)
            if permission:
                allowed.append(command)
            counts.update(rows=1, permitted=int(permission), ready=int(ready), outcomes=len(actual['pairs']))
            for edge in actual['pairs']:
                observed[key({k: edge[k] for k in ('observation', 'publicObservation')})] += 1
                successor = edge['successor']
                ident = key(successor)
                if ident not in nodes:
                    child = Node(successor, node.depth + 1, node, command, edge)
                    nodes[ident] = child
                    pending.append(child)
                    states_at_depth[child.depth] += 1
                    if name == 'remote-delegation':
                        for flag in ('dup', 'orphan'):
                            if successor['recipient'][flag] and flag not in witnesses:
                                witnesses[flag] = child.prefix()
            if case.sql:
                entries.extend((command, edge) for edge in actual['pairs'])
        menu = ask('permitted', state=state)['commands']
        check('permitted-menu', sorted(map(key, menu)), sorted(map(key, allowed)), state=state)
        if case.sql:
            sql_rows[key(state)] = entries

    if name == 'remote-delegation':
        check('weak-capability-witnesses', sorted(witnesses),
              [flag for flag, option in (('dup', 'idempotent'), ('orphan', 'fenced')) if not config[option]])
    expanded = sum(expanded_at_depth.values())
    frontier = len(nodes) - expanded
    check('finite-closure' if case.row_depth is None else 'nonempty-unexpanded-frontier',
          frontier == 0, case.row_depth is None)
    report = dict(scope='complete-finite-configuration' if case.row_depth is None else 'depth-bounded',
                  row_depth_limit=case.row_depth, expanded_states=expanded, discovered_states=len(nodes),
                  unexpanded_frontier=frontier, states_by_shortest_depth=states_at_depth,
                  expanded_states_by_shortest_depth=expanded_at_depth,
                  totals={field: sum(counts[field] for counts in totals) for field in totals[0]},
                  commands=[dict(command=command, **counts, observations=tally(observed))
                            for command, counts, observed in zip(commands, totals, observations, strict=True)])
    if name == 'remote-delegation':
        report['shortest_capability_counterexamples'] = witnesses
    return report, (nodes.values(), sql_rows) if case.sql else None


def public_words(name):
    """Select words independently of any private outcome or actual scheduler."""
    if name == 'fence-tags':
        act = tag('act', id=0)
        acquire = [tag('acquire', id=i) for i in range(2)]
        return [[act], [acquire[0], act, act, acquire[1], act, acquire[1], act]]
    if name == 'retention':
        submit = [tag('submit', id=i) for i in range(2)]
        probe = [tag('probe', id=i) for i in range(2)]
        return [[probe[0], submit[0], submit[1], probe[0], submit[0], probe[1]]]
    if name in MAILBOXES:
        return [[ENV, ENV, ENV], [ENV, ENV, tag('withdraw', id=0)]]
    dispatch = [cmd('local', 'dispatch', key=i) for i in range(2)]
    if name == 'remote-delegation':
        return [[dispatch[0], POLL, POLL], [dispatch[1], POLL, cmd('local', 'localReceipt'),
                                           cmd('local', 'revoke'), POLL]]
    if name == 'durable-in-flight':
        return [[POLL], [dispatch[0], POLL, POLL, POLL], [dispatch[1], POLL, POLL]]
    if name == 'split-winner':
        first, second = CHILDREN
        return [[cmd(first, 'grant'), cmd(first, tag('dispatch', key=0)), cmd(first, 'commit'),
                 cmd(second, 'installFence'), cmd(second, 'joinAck')],
                [cmd(second, 'grant'), cmd(second, tag('dispatch', key=1)), cmd(second, 'commit'),
                 cmd(first, 'installFence'), cmd(first, 'joinAck')]]
    if name == 'compositional-cert':
        return [['right', 'left', 'right'], ['left', 'right', 'left', 'right']]
    raise ValueError(f'no public schedule for {name!r}')


def public_reports(name, config, initial, states):
    if name == 'fence-tags':
        return [dict(id=i, live=live) for i in range(config['holders']) for live in (True, False)]
    if name == 'retention':
        return [dict(id=i, status=status) for i in range(config['identities'])
                for status in ('retained', 'unknown')]
    if name in MAILBOXES:
        stores = [s['store'] if name == 'mailbox-durable' else s for s in (initial, *states)]
        stores.append(dict(processed=[0], withdrawn=[], queue=[]))  # An alternate well-typed diagnosis.
        return unique(stores).values()
    if name == 'compositional-cert':
        return ('leftDone', 'rightDone', 'bothDone')
    return REPORTS


def public(case, ask):
    name, config = case.model, case.config
    initial, _ = model_inputs(name, config)
    words = public_words(name)
    checked = set()
    counts = Counter(prefixes=0, incompatible=0, unready=0, ambiguous=0, stop_queries=0,
                     justified=0, unjustified=0)

    def inspect(steps, states, ready):
        ident = key(steps)
        if ident in checked:
            return
        checked.add(ident)
        expected = dict(compatible=bool(states), ready=ready, belief=sorted(map(key, states)))
        actual = ask('belief', steps=steps)
        check('public-belief', dict(actual, belief=sorted(map(key, actual['belief']))), expected, steps=steps)
        counts.update(prefixes=1, incompatible=int(not states), unready=int(not ready),
                      ambiguous=int(len(states) > 1))
        for report in public_reports(name, config, initial, states):
            justified = bool(states) and all(terminal(name, config, s, report) for s in states)
            actual = ask('stop', steps=steps, report=report)
            check('universal-terminal-report', dict(actual, belief=sorted(map(key, actual['belief']))),
                  dict(expected, justified=justified), steps=steps, report=report)
            counts.update(stop_queries=1, justified=int(justified), unjustified=int(not justified))

    inspect([], [initial], True)
    for word in words:
        frontier = [([], [initial], True)]
        for command in word:
            following = []
            for steps, states, ready in frontier:
                projected = defaultdict(dict)
                for state in states:
                    permitted, pairs = expected_row(name, config, state, command)
                    ready = ready and permitted and bool(pairs)
                    for edge in pairs:
                        s = edge['successor']
                        projected[key(edge['publicObservation'])][key(s)] = s
                for obs, successors in projected.items():
                    extended = steps + [dict(command=command, publicObservation=json.loads(obs))]
                    belief = list(successors.values())
                    inspect(extended, belief, ready)
                    following.append((extended, belief, ready))
                if not steps or not projected:
                    # null is not a public outcome of these adapters. At the root also check
                    # compatible=false independently of whether the selected command is ready.
                    inspect(steps + [dict(command=command, publicObservation=None)], [], ready)
            frontier = following
    return dict(scope='selected-fixed-command-prefixes', fixed_command_words=words, **counts)


def sql_arguments(command, event):
    if command != ENV:
        return dict(command='withdraw', id=command['id'])
    if event['tag'] == 'arrive':
        return dict(command=event['item']['tag'], id=event['item']['id'])
    return dict(command=event['tag'])


def runtime_mailbox(fixture, case, nodes, rows):
    config = case.config
    initial, commands = model_inputs(case.model, config)
    actions = [sql_arguments(command, None) for command in commands if command != ENV]
    actions += [sql_arguments(ENV, event) for event in config['offers']]
    menu = sorted(map(key, actions))
    observed = {ident: Counter() for ident in menu}
    replayed = branches = 0
    for node in nodes:
        entries = rows[key(node.state)]
        selected = [(sql_arguments(command, edge['observation'].get('event')), edge) for command, edge in entries]
        check('every-addressed-branch-once', sorted(key(args) for args, _ in selected), menu, state=node.state)
        prefix = node.prefix()
        fixture.request('begin', session='ctl')
        try:
            mailbox = fixture.call('ctl', 'mail_open', capacity=config['capacity'], reserve=config['reserve'])['mailbox']

            def view():
                return fixture.call('ctl', 'mail_view', mailbox=mailbox)

            def exercise(args, edge):
                actual = fixture.call('ctl', 'mail', mailbox=mailbox, **args)
                check('sql-paired-observation-and-store', actual,
                      dict(observation=edge['observation'], store=edge['successor']), prefix=prefix, action=args)
                check('sql-view-agrees-with-paired-store', view(), edge['successor'], prefix=prefix, action=args)
                return actual['observation']

            check('sql-initial-store', view(), initial)
            for step in prefix:
                exercise(sql_arguments(step['command'], step['observation'].get('event')), step)
                replayed += 1
            fixture.sql('ctl', 'SAVEPOINT branch')
            for args, edge in selected:
                notice = exercise(args, edge)
                observed[key(args)][key(notice)] += 1
                branches += 1
                fixture.sql('ctl', 'ROLLBACK TO SAVEPOINT branch')
                check('sql-branch-rollback-restores-store', view(), node.state, prefix=prefix, action=args)
        finally:
            fixture.request('rollback', session='ctl')
    check('sql-complete-scoped-branch-coverage', branches, len(nodes) * len(actions))
    return dict(label=case.label, config=config, scope='complete-finite-address-scope',
                checked_states=len(nodes), replayed_prefix_steps=replayed, checked_branches=branches,
                actions=[dict(action=json.loads(ident), observations=tally(counts))
                         for ident, counts in sorted(observed.items())])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pg-config', type=Path, default=DEFAULT_PG_CONFIG)
    parser.add_argument('--build-dir', type=Path, default=ROOT / 'build')
    args = parser.parse_args()
    started = monotonic()
    models, mailboxes = [], []
    try:
        with Runner() as runner:
            for case in cases():
                base = dict(protocol=PROTOCOL, model=case.model, config=case.config)

                def ask(op, **fields):
                    try:
                        return runner.call(base, op, **fields)
                    except Exception as exc:
                        exc.add_note(f'{case.model}/{case.label}: {op}, {fields!r}')
                        raise

                try:
                    graph, sql = physical(case, ask)
                    belief = public(case, ask)
                except Mismatch as exc:
                    exc.add_note(f'{case.model}/{case.label}, config={case.config!r}')
                    raise
                models.append(dict(model=case.model, label=case.label, config=case.config,
                                   physical=graph, public=belief))
                if sql is not None:
                    mailboxes.append((case, *sql))
        with Fixture(args.pg_config, args.build_dir) as fixture:
            version = fixture.sql('admin', 'SHOW server_version')['rows'][0][0]
            with (fixture.control / 'harness--1.0.sql').open('rb') as source:
                sql_digest = file_digest(source, 'sha256').hexdigest()
            database = dict(server_version=version, extension_binary_sha256=fixture.binary_digest(),
                            extension_sql_sha256=sql_digest,
                            branch_isolation='fresh mailbox per shortest prefix; rollback to savepoint per action',
                            mailboxes=[])
            for case, nodes, rows in mailboxes:
                try:
                    database['mailboxes'].append(runtime_mailbox(fixture, case, nodes, rows))
                except Mismatch as exc:
                    exc.add_note(f'PostgreSQL {case.model}/{case.label}, config={case.config!r}')
                    raise
    except Mismatch as exc:
        print(json.dumps(dict(status='fail', obligation=exc.name, message=str(exc), context=exc.__notes__)),
              file=sys.stderr)
        return 1
    print(json.dumps(dict(protocol='core3-phase6-consumer-coverage/v1', status='pass',
                          oracle_command=['bash', 'oracle/lean/oracle.sh', 'run'], models=models,
                          postgresql=database, elapsed_seconds=round(monotonic() - started, 3)), sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
