"""Compare the audited AgentTurn inventory and traces to a packaged server."""
import json
import select
import subprocess

from mock_provider import start_mock_provider
from runtime_v2 import fixture, require

BEHAVIOR = {
    'doing|settle_one|move|doing': 'parallel',
    'canceling|settle_one|move|canceling': 'cancel',
}


def equal(where, expected, observed):
    if expected != observed:
        raise AssertionError(f'{where}: expected {expected!r}, observed {observed!r}')


def rejects(where, check, *args):
    try:
        check(*args)
    except AssertionError as error:
        if not str(error).startswith(where + ':'):
            raise
        print(f'PASS: rejected altered input at {where}', flush=True)
        return
    raise AssertionError(f'altered input passed {where}')


def catalog(edges, installed):
    equal('transition inventory', sorted(edges), sorted([*installed, *BEHAVIOR]))


def snapshot(f, execution):
    # One SELECT gives the phase, obligations and ordered continuation one MVCC snapshot.
    return json.loads(f.psql(f"""BEGIN READ ONLY;
        SELECT json_build_array(e.state,e.epoch,
          (SELECT json_agg(json_build_array(t.ordinal,t.epoch,t.operation,t.attempt,t.generation,
              o.obligation,t.joined_evidence IS NOT NULL) ORDER BY t.ordinal)
           FROM harness.app_tool t LEFT JOIN harness.operation o ON o.id=t.operation WHERE t.execution=e.id),
          (SELECT coalesce(json_agg((item->>'operation_id')::bigint ORDER BY ordinal),'[]')
           FROM harness.app_context_item WHERE execution=e.id AND source='tool'))
        FROM harness.app_execution e WHERE e.id={execution}; COMMIT;"""))


def compare(where, expected, observed, addresses, continuation):
    phase, epoch, pending = expected
    expected_tools = [[ordinal, 1, *address,
                       'open' if ordinal in pending else 'discharged', ordinal not in pending]
                      for ordinal, address in enumerate(addresses, 1)]
    equal(where, [phase, epoch, expected_tools, continuation], observed)


def observe(f, case, trace, faults):
    actions = ['dispatch', 'interrupt', 'settle', 'finish'] if case == 'cancel' else ['dispatch', 'settle', 'finish']
    equal(f'{case} checkpoint inventory', actions, list(trace))
    args = [f.assets / 'harness-m4-test', 'observe-' + case, f.private / 'ca.crt',
            f.port, f.private / 'pairing.key', f.evidence_key]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as runner:
        try:
            identity = None
            for action in actions:
                require(select.select([runner.stdout], [], [], 18)[0], f'{case} {action} deadline')
                words = runner.stdout.readline().split()
                require(len(words) == 8 and words[0] == action, f'{case} {action}: invalid dispatch record {words}')
                execution, *refs = map(int, words[1:])
                addresses = [refs[:3], refs[3:]]
                if identity is None:
                    identity = execution, addresses
                equal('execution and dispatched identities', identity, (execution, addresses))
                where = f'execution {execution} {case} {action}'
                observed = snapshot(f, execution)
                continued = [ref[0] for ref in addresses] if (case, action) == ('parallel', 'finish') else []
                compare(where, trace[action], observed, addresses, continued)
                if faults and action == 'settle':
                    phase, epoch, tools, context = observed
                    if case == 'parallel':
                        altered = [[*tool[:5], *other[5:]] for tool, other in zip(tools, reversed(tools))]
                        bad = [phase, epoch, altered, context]
                    else:
                        bad = ['canceled', epoch, tools, context]
                    rejects(where, compare, where, trace[action], bad, addresses, continued)
                print(f'PASS: {where} {observed}', flush=True)
                runner.stdin.write('continue\n')
                runner.stdin.flush()
            require(runner.wait(timeout=8) == 0, f'{case} runner failed')
        finally:
            if runner.poll() is None:
                runner.terminate()


def formal(assets, rows, faults=False):
    edges, traces = [], {'parallel': {}, 'cancel': {}}
    for line in rows.read_text().splitlines():
        if line.startswith('STATE '):
            case, action, phase, epoch, pending = line[6:].split('|')
            require(action not in traces[case], f'duplicate {case} {action}')
            traces[case][action] = (phase, int(epoch), {int(n) for n in pending.split(',') if n})
        else:
            edges.append(line)
    require(len(edges) == len(set(edges)), 'duplicate model transition')
    provider, port = start_mock_provider()
    try:
        with fixture(assets, evidence=True, environment={'RELMOOR_SPLIT_WORKERS': '1',
                     'RELMOOR_PROVIDER_TEST_BASE_URL': f'http://127.0.0.1:{port}'}) as f:
            installed = f.psql("""SELECT concat_ws('|',e.from_node,e.command,e.kind,e.to_node)
                FROM harness.edge e JOIN harness.definition_alias a ON a.revision=e.revision
                WHERE a.name='harness.application'""").splitlines()
            catalog(edges, installed)
            if faults:
                rejects('transition inventory', catalog, edges, installed[1:])
            for edge, case in BEHAVIOR.items():
                phase, _, _, dest = edge.split('|')
                preceding = 'interrupt' if case == 'cancel' else 'dispatch'
                equal(edge, (phase, dest), (traces[case][preceding][0], traces[case]['settle'][0]))
                observe(f, case, traces[case], faults)
    finally:
        provider.shutdown()
        provider.server_close()
