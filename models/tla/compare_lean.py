"""Compare TLC's exported edges and one Alloy witness to frozen Lean v1 rows."""
import json
from pathlib import Path
import re
from subprocess import PIPE, Popen
import sys
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[2]
LABEL = r'"(?:\\.|[^"\\])*"'
NODE = re.compile(rf'^(-?\d+) \[label=({LABEL})(,style = filled)?\];?$')
EDGE = re.compile(r'^(-?\d+) -> (-?\d+) \[label="(\w+)",color="\w+",fontcolor="\w+"\];$')
STUTTER = re.compile(r'^(-?\d+) -> \1 \[style="dashed"\];$')


def key(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'))


def graph(path):
    vertices, edges, initial = {}, [], None
    for line in path.read_text().splitlines():
        if match := NODE.fullmatch(line):
            node, description, first = match.groups()
            fields = json.loads(description).split('\n')
            assert node not in vertices and all(x.startswith('/\\ ') for x in fields), line
            vertices[node] = dict(x[3:].split(' = ', 1) for x in fields)
            if first:
                assert initial is None
                initial = node
        elif match := EDGE.fullmatch(line):
            edges.append(match.groups())
        elif re.match(r'^-?\d', line):
            assert STUTTER.fullmatch(line), line
    assert initial in vertices and edges
    assert vertices.keys() == {n for a, b, _ in edges for n in (a, b)}
    return vertices, edges, initial


def boolean(x):
    return {'TRUE': True, 'FALSE': False}[x]


def tagged(tag, **fields):
    return dict(tag=tag, **fields)


ARRIVE = {kind: tagged('arrive', item=tagged(kind, id=0)) for kind in ('work', 'cancel')}
ENV = tagged('environment')
WITHDRAW = tagged('withdraw', id=0)
MAIL_CONFIG = dict(capacity=2, reserve=1, commandIds=1,
                   offers=[*ARRIVE.values(), tagged('service'), tagged('defer')])


def mailbox_state(node):
    kinds = re.findall(r'\[kind \|-> "(work|cancel)", id \|-> 0\]', node['q'])
    assert node['q'] == '<<' + ', '.join('[kind |-> "' + k + '", id |-> 0]' for k in kinds) + '>>'
    numbers = {'{}': [], '{0}': [0]}
    return dict(cache=boolean(node['cache']), store=dict(
        queue=[tagged(k, id=0) for k in kinds],
        processed=numbers[node['processed']], withdrawn=numbers[node['withdrawn']]))


def mailbox_labels(action, node):
    obs = node['obs'].strip('"')
    if action == 'Crash':
        assert obs == 'crash'
        return [(c, tagged('crash')) for c in [ENV, WITHDRAW]]
    if action == 'Withdraw':
        return [(WITHDRAW, tagged('normal', observation=tagged(
            'withdraw', result={'withdrawTrue': True, 'withdrawFalse': False}[obs])))]
    if action == 'Arrive':
        kind, accepted = {k + a.capitalize(): (k, a) for k in ARRIVE
                          for a in ('accepted', 'refused')}[obs]
        event, result = ARRIVE[kind], accepted
    elif action == 'Defer':
        assert obs == 'deferred'
        event, result = tagged('defer'), 'deferred'
    else:
        assert action == 'Service'
        event = tagged('service')
        result = {'empty': 'empty', 'processed': tagged('processed', id=0),
                  'cancelWithdrawn': tagged('withdrawn', id=0), 'tooLate': tagged('tooLate', id=0)}[obs]
    return [(ENV, tagged('normal', observation=tagged('environment', event=event, result=result)))]


def compose_state(node):
    return {k: boolean(node[k]) for k in ('gate', 'leftDone', 'rightDone')}


def compose_labels(action, node):
    side, supply = {'LeftSupply': ('left', True), 'RightSupply': ('right', True),
                    'LeftDefer': ('left', False), 'RightDefer': ('right', False)}[action]
    assert node['obs'] == '"' + side + ('Supplied' if supply else 'Deferred') + '"'
    return [(side, dict(side=side, supplied=supply))]


def query(process, model, config, op, **fields):
    request = dict(protocol='core3-oracle/v1', model=model, config=config, op=op, **fields)
    process.stdin.write(key(request) + '\n')
    process.stdin.flush()
    response = json.loads(process.stdout.readline())
    assert response['ok'], response
    return response['result']


def compare_graph(process, path, model, config, project, label, extension=None):
    nodes, edges, initial = graph(path)
    states = {n: project(v) for n, v in nodes.items()}
    info = query(process, model, config, 'info')
    assert info['initial'] == states[initial]
    outgoing = {n: set() for n in nodes}
    skipped = 0
    for a, b, action in edges:
        if action == extension:
            assert states[a] == states[b] and nodes[a]['tick'] != nodes[b]['tick']
            skipped += 1
            continue
        for command, obs in label(action, nodes[b]):
            outgoing[a].add((key(command), key(obs), key(states[b])))
    cache = {}
    for node, state in states.items():
        s = key(state)
        if s not in cache:
            expected = set()
            for command in info['commands']:
                row = query(process, model, config, 'successors', state=state, command=command)
                assert row['permitted'] and row['ready']
                for p in row['pairs']:
                    public = 'unit' if model == 'compositional-cert' else p['observation']
                    assert p['publicObservation'] == public
                    expected.add((key(command), key(p['observation']), key(p['successor'])))
            cache[s] = expected
        missing, extra = cache[s] - outgoing[node], outgoing[node] - cache[s]
        assert not missing and not extra, dict(model=model, source=state, missing=missing, extra=extra)
    return dict(model=model, tlcStates=len(nodes), tlcEdges=len(edges),
                projectedStates=len(cache), projectedPairs=sum(map(len, cache.values())),
                runtimeOnlyEdges=skipped)


def recovery_roles(path):
    blocks = re.split(r'^State \d+: ', path.read_text(), flags=re.M)[1:]
    states = [dict(re.findall(r'^/\\ (\w+) = (.*)$', b, flags=re.M)) for b in blocks]
    states = {s['obs'].strip('"'): s for s in states}
    a, crash, b, end = (states[k] for k in ('applied', 'crashLostLocalReceipt', 'deduplicated', 'settled'))
    assert a['receipt'] == '{"A"}' and crash['receipt'] == '{}'
    assert b['receipt'] == '{"B"}' and end['receipt'] == b['receipt']
    assert all(s['first'] == '"A"' and s['applications'] == '1' for s in (a, crash, b, end))
    assert [s['winner'] for s in (a, crash, b, end)] == ['"none"'] * 3 + ['"B"']
    assert end['done'] == 'TRUE'
    return dict(first='A', acknowledgement='B', winner='B', effectCount=1, firstReceiptLost=True)


def alloy_roles(path):
    instance = ElementTree.parse(path).find('./instance')
    def tuples(parent):
        return {tuple(a.get('label') for a in t.findall('atom')) for t in parent.findall('tuple')}
    fields = {f.get('label'): tuples(f) for f in instance.findall('field')}
    [[effect, applying]] = fields['by']
    before = instance.find("./sig[@label='this/Before']/atom").get('label')
    after = instance.find("./sig[@label='this/After']/atom").get('label')
    [[_, operation, winner]] = [t for t in fields['selected'] if t[0] == before]
    [[_, recorded_op, first]] = [t for t in fields['first'] if t[0] == after]
    [[_, retry]] = [t for t in fields['acknowledgements'] if t[0] == before]
    assert (before, effect) in fields['effects'] and (after, effect) in fields['effects']
    assert operation == recorded_op and (applying, operation) in fields['op'] and (retry, operation) in fields['op']
    assert applying == first and retry == winner and applying != retry
    return dict(first='A', acknowledgement='B', winner='B', effectCount=len(fields['by']),
                atoms=dict(operation=operation, applying=applying, retry=retry, effect=effect))


def split_roles(process):
    with (ROOT / 'evidence/reports/phase-2-oracle.jsonl').open() as f:
        receipt = next(r for line in f if (r := json.loads(line))['name'] == 'first-applier-not-winner-explicit-reclaim')
    req = receipt['request']
    result = query(process, req['model'], req['config'], 'trace', steps=req['steps'])
    assert result == receipt['response']['result'] and result['valid']
    steps = {s['observation']['reply']: s for s in req['steps'] if isinstance(s['observation'], dict)}
    first, retry, winner = (steps[r] for r in ('applied', 'deduplicated', 'recorded'))
    assert first['observation']['role'] == 'child1'
    assert retry['observation']['role'] == winner['observation']['role'] == 'child2'
    assert winner['successor']['ledger']['winner'] is True
    keys = first['successor']['ledger']['recipient']['committedKeys']
    assert keys == retry['successor']['ledger']['recipient']['committedKeys'] == [0]
    # Lean's local completion bit survives; its wire, not TLC's receipt set, is the volatile coordinate.
    crash = next(s['successor'] for s in req['steps'] if s['observation'] == 'crash')
    assert crash['wire'] is None and crash['child1Done']
    return dict(first='A', acknowledgement='B', winner='B', effectCount=len(keys))


def main(graphs, recovery_trace, alloy_xml):
    with Popen(['bash', 'oracle/lean/oracle.sh', 'run'], cwd=ROOT, stdin=PIPE, stdout=PIPE,
               text=True, encoding='utf-8') as process:
        print(key(compare_graph(process, graphs / 'Mailbox.dot', 'mailbox-durable', MAIL_CONFIG,
                                mailbox_state, mailbox_labels)))
        print(key(compare_graph(process, graphs / 'Supply.dot', 'compositional-cert', {},
                                compose_state, compose_labels, 'RightTick')))
        lean, tla, alloy = split_roles(process), recovery_roles(recovery_trace), alloy_roles(alloy_xml)
        assert all(tla[k] == alloy[k] == v for k, v in lean.items())
        print(key(dict(model='split-winner-cut', lean=lean, tla=tla, alloy=alloy)))
        process.stdin.close()
        assert process.wait(timeout=10) == 0 and not process.stdout.read()


if __name__ == '__main__':
    main(*(Path(p) for p in sys.argv[1:]))
