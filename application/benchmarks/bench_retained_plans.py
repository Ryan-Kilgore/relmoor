"""Exercise the current typed read SQL on a disposable, seeded PostgreSQL 19 cluster."""
import argparse
import ast
import hashlib
import json
import re
import statistics
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'application/harness'))
from bench_tool_audit import audit
from runtime_v2 import CREDENTIAL, fixture


def fragments(source):
    return ''.join(ast.literal_eval(piece) for piece in re.findall(r'"(?:[^"\\]|\\.)*"', source))


def sql_queries():
    pg = ROOT / 'extension/src/pg'
    files = ('tool.c', 'tool_offer.c', 'tool_render.c', 'identity.c', 'inference_begin.c', 'inference_final.c', 'admission.c')
    sources = '\n'.join((pg / file).read_text() for file in (*files, 'tool_internal.h'))
    recipient = re.search(r'^#define RECIPIENT_MATCH (.*)$', sources.replace('\\\n', ' '), re.M)
    match_sql = recipient[1]
    queries = {}
    statements = r'RETAINED_STATEMENT\((\w+), CURSOR_OPT_(CUSTOM|GENERIC)_PLAN,([^;]+)\);'
    read_plans = {
        'ingress', 'observer_active', 'binding_primitive', 'candidates_plan', 'candidate_executions',
        'execution_plan', 'authority_plan', 'grant_plan', 'ack_read_plan', 'context_plan', 'context_tool',
        'cap_plan', 'lock_execution', 'list_slots', 'check_residual', 'context_chunks',
        'pinned_primitives', 'eligible_primitives', 'begin_oldest', 'begin_older', 'begin_target',
        'begin_resume_target', 'begin_has_ready', 'begin_metadata', 'join_claim', 'join_run',
    }
    for name, _, expression in re.findall(statements, sources):
        if name in read_plans:
            queries[name] = fragments(expression.replace('RECIPIENT_MATCH', match_sql))
    if read_plans != queries.keys():
        raise ValueError(f'missing read-plan definitions: {read_plans - queries.keys()}')
    # These call sites retain SPIPlanPtr directly. Read the SQL from the
    # execution path so the probe cannot drift from a copied query.
    static_reads = {'hot_receipt_plan', 'cold_receipt_plan', 'scope_plan', 'session_lock_plan',
                    'active_plan', 'chunks_plan', 'epoch_state', 'context_size'}
    cached_calls = r'(?:session_)?select_plan\(&(\w+),\s*((?:"(?:[^"\\]|\\.)*"\s*)+)'
    cached = {name: fragments(sql) for name, sql in re.findall(cached_calls, sources) if name in static_reads}
    if static_reads != cached.keys():
        raise ValueError(f'missing SPI read-plan definitions: {static_reads - cached.keys()}')
    queries.update(cached)
    for name, label in (('context_plan', 'context'), ('cap_plan', 'capability'), ('ack_read_plan', 'ack')):
        queries[label] = queries.pop(name)
    # Include the managed-run validation from the transition function without
    # executing its mutating retained statements in the read-plan probe.
    managed = {name: fragments(sql) for name, _, sql in re.findall(statements, (pg / 'step.c').read_text())}
    queries['managed_run'] = managed['ledger']
    queries['obligations'] = managed['obligations']
    return queries


def collect(f, queries, inputs):
    results = {}
    for name, sql in queries.items():
        args = inputs[name]
        types = ','.join(t for t, _ in args)
        values = ','.join(v for _, v in args)
        results[name] = {}
        for mode in ('force_custom_plan', 'force_generic_plan'):
            explain = f'EXPLAIN (ANALYZE, BUFFERS, IO, FORMAT JSON) EXECUTE measured({values});'
            plans = f.psql(f'BEGIN; SET LOCAL plan_cache_mode={mode}; PREPARE measured({types}) AS {sql};\n'
                           + (explain + '\n') * 9 + 'ROLLBACK;')
            samples = []
            while plans:
                record, end = json.JSONDecoder().raw_decode(plans)
                samples.append(record[0])
                plans = plans[end:].lstrip()
            nodes = []
            scan_io = []
            def walk(node):
                label = ' '.join(filter(None, (node['Node Type'], node.get('Relation Name'), node.get('Index Name'))))
                nodes.append(label)
                if 'I/O Count' in node:
                    scan_io.append(dict(node=label, requests=node['I/O Count'], waits=node['I/O Waits'],
                                        average_size_blocks=node['Average I/O Size'],
                                        average_in_progress=node['Average I/Os In Progress']))
                for child in node.get('Plans', []):
                    walk(child)
            walk(samples[-1]['Plan'])
            results[name][mode] = dict(plan=nodes, execution_us=round(statistics.median(p['Execution Time'] for p in samples[1:])*1000, 1),
                                       planning_us=round(statistics.median(p['Planning Time'] for p in samples[1:])*1000, 1),
                                       rows=samples[-1]['Plan']['Actual Rows'], scan_io=scan_io,
                                       shared_blocks_read=samples[-1]['Plan']['Shared Read Blocks'],
                                       shared_blocks_hit=samples[-1]['Plan']['Shared Hit Blocks'])
    return results


def measure(f, assets, signed_history=1):
    command = [assets / 'bench-tool', '127.0.0.1', f.port, f.private / 'ca.crt',
               f.private / 'pairing.key', 'runtime-test', '1', '0', '1', '5', '8', f.evidence_key]
    dsn = f"host={f.state / 's'} user=core3_admin dbname=postgres"
    seed = f.directory / 'seed.csv'
    subprocess.run([*command, seed, '--one-turn'], stdout=subprocess.DEVNULL, check=True, timeout=30)
    if audit(dsn, seed)['verified_operations'] != 1:
        raise ValueError('expected one committed signed seed operation')
    row = json.loads(f.psql('SELECT row_to_json(q) FROM (SELECT g.*,t.execution,t.epoch FROM harness.app_v2_tool_grant g '
                           'JOIN harness.app_tool t USING(operation) LIMIT 1) q'))
    def param(t, v):
        return t, "'" + str(v).replace("'", "''") + "'"
    recipient = [param(t, row[k]) for t, k in zip('uuid uuid uuid bigint uuid bigint uuid bigint'.split(),
                 'owner workspace binding_id binding_version runner_id runner_incarnation observer_id observer_key_version'.split())]
    owner, ws, binding, bv, runner, rv, observer, ov = recipient
    sid, ex, epoch, operation, attempt, generation, nonce = [param(t, row[k]) for t, k in zip(
        'uuid bigint integer bigint bigint bigint bytea'.split(), 'session execution epoch operation attempt generation nonce'.split())]
    action = param('text', 'read_file')
    ingress = [binding, bv, owner, ws, param('integer',2), runner, rv, observer, ov, param('integer',1), param('uuid', CREDENTIAL)]
    rev = param('bigint', f.psql(f'SELECT revision FROM harness.run WHERE id={ex[1]}'))
    worker_oid = param('oid', f.psql("SELECT 'harness_app_worker'::regrole::oid"))
    recipient_oid = param('oid', f.psql("SELECT 'harness_app_recipient'::regrole::oid"))
    rendered_bytes, digest = f.psql(f"""SELECT rendered_bytes,output_ref->>'chunk_sha256'
        FROM harness.app_tool WHERE operation={operation[1]}""").split('|')
    receipt_id, receipt_digest = f.psql(f"""SELECT request_id,semantic_sha256 FROM harness.app_v2_request
        WHERE execution={ex[1]} AND kind=3""").split('|')
    receipt_args = [owner, ws, param('uuid', receipt_id), param('bytea', receipt_digest)]
    inputs = dict(begin_oldest=[ex], begin_older=[ex], begin_target=[ex], begin_resume_target=[ex],
                begin_has_ready=[ex], begin_metadata=[sid, ex],
                hot_receipt_plan=receipt_args, cold_receipt_plan=receipt_args, scope_plan=[sid, owner, ws],
                session_lock_plan=[sid], active_plan=[sid], chunks_plan=[operation],
                epoch_state=[ex], context_size=[ex, epoch],
                context_tool=[operation, ex, param('integer', rendered_bytes), param('text', digest)],
                join_claim=[operation, ex, attempt, generation, recipient_oid, worker_oid], join_run=[ex],
                pinned_primitives=[rev], eligible_primitives=[rev, owner, ws],
                candidate_executions=[owner, ws, param('bigint',0)], candidates_plan=recipient+[ex,param('integer',8),param('text[]','{read_file}'),
                param('bigint[]','{1}'),param('integer',0),epoch,param('boolean','true'),param('boolean','true')], lock_execution=[sid,ex,epoch,owner,ws],
                list_slots=[sid,ex,epoch,ws], check_residual=[ws,param('text','sample'),param('boolean','true')],
                execution_plan=[owner,ws,sid,ex], grant_plan=recipient+[sid,ex,operation,attempt,generation,nonce],
                authority_plan=[ex,operation,attempt,generation,worker_oid,param('boolean','true')],
                context=[param('bigint[]','{'+str(row['execution'])+'}')], context_chunks=[operation], capability=[ex,param('text','unused'),sid,action],
                ack=[sid,owner,ws], ingress=ingress, observer_active=[observer,ov], binding_primitive=[binding,action,param('integer',1)],
                managed_run=[ex],
                obligations=[ex,epoch,param('boolean','true')])
    queries = sql_queries()
    f.psql('ANALYZE')
    small = collect(f, queries, inputs)
    metadata = f.directory / 'tools.csv'
    verified = 0
    # An optional larger live history gives the planner a meaningful choice
    # between PK lookups and sequentially scanning signed tools and grants.
    while verified < signed_history:
        with (f.directory / 'timings.csv').open('w') as stream:
            subprocess.run([*command, metadata], stdout=stream, check=True, timeout=45)
        count = audit(dsn, metadata)['verified_operations']
        if not count:
            raise ValueError('signed history workload returned no operations')
        verified += count
    history_sessions = 1025  # One in scope and 1,024 unrelated active executions.
    history = (ROOT / 'application/benchmarks/bench_history.sql').read_text().replace(':history_rows', str(history_sessions))
    f.psql(history.replace('repeat(md5(h.session::text), 8192)', 'md5(h.session::text)'))
    # The session-history fixture alone leaves the attempt table tiny. Give
    # the permission check a realistic choice between its PK and a heap scan.
    attempts = int(f.psql("""WITH ops AS (
        INSERT INTO harness.operation(run,recipient,key,payload,capabilities,generation,worker,status,report,obligation)
        SELECT e.id,'plan-fixture',e.id::text || '/' || i,'{}','{}',1,'harness_app_worker'::regrole::oid,
               'settled','committed','discharged'
        FROM harness.app_execution e JOIN harness.app_session s ON s.id=e.session
        CROSS JOIN generate_series(1,8) AS n(i) WHERE s.model='synthetic-history' RETURNING id
    ), added AS (
        INSERT INTO harness.attempt(operation,generation,worker)
        SELECT id,1,'harness_app_worker'::regrole::oid FROM ops RETURNING 1
    ) SELECT count(*) FROM added;"""))
    if attempts != 8 * history_sessions:
        raise ValueError('incorrect retained-plan attempt population')
    f.psql('ANALYZE harness.operation; ANALYZE harness.attempt')
    if signed_history >= 1024:
        # A catalog of completed tools alone makes operation IS NULL look free.
        # Populate unrelated unoffered slots and their registration catalogs.
        target = json.loads(f.psql("""BEGIN;
            INSERT INTO harness.app_primitive(action,version,ordinal,capability,writes,path_scoped,schema)
            SELECT 'read_file', n, 1, 1, false, true, '{}' FROM generate_series(10001,11024) n;
            INSERT INTO harness.app_scope_coordinate(workspace,path,resource)
            SELECT workspace,id::text,id::text FROM harness.app_session WHERE model='synthetic-history';
            UPDATE harness.app_session SET capabilities=31 WHERE model='synthetic-history';
            INSERT INTO harness.app_inference(execution,epoch,state)
            SELECT e.id,e.epoch,'abandoned' FROM harness.app_execution e JOIN harness.app_session s
            ON s.id=e.session WHERE s.model='synthetic-history';
            INSERT INTO harness.app_tool(execution,epoch,ordinal,call_id,action,primitive_id,capability,arguments,resource_path)
            SELECT e.id,e.epoch,1,'plan-slot',p.action,p.primitive_id,p.capability,'{}',s.id::text
            FROM harness.app_execution e JOIN harness.app_session s ON s.id=e.session
            CROSS JOIN harness.app_primitive p WHERE s.model='synthetic-history' AND p.action='read_file' AND p.version=1;
            ANALYZE harness.app_primitive; ANALYZE harness.app_scope_coordinate; ANALYZE harness.app_tool;
            COMMIT;
            SELECT json_build_array(s.id,e.id,e.epoch,s.workspace) FROM harness.app_execution e
            JOIN harness.app_session s ON s.id=e.session WHERE s.model='synthetic-history' LIMIT 1"""))
        inputs['list_slots'] = [param(t, v) for t, v in zip(('uuid', 'bigint', 'integer', 'uuid'), target)]
        f.psql(f"""BEGIN;
            UPDATE harness.app_execution e SET epoch=8 FROM harness.app_session s
              WHERE e.session=s.id AND s.model='synthetic-history';
            INSERT INTO harness.app_inference(execution,epoch,state)
            SELECT e.id,x.epoch,'abandoned' FROM harness.app_execution e JOIN harness.app_session s ON s.id=e.session
            CROSS JOIN generate_series(2,8) AS x(epoch) WHERE s.model='synthetic-history';
            INSERT INTO harness.app_tool(execution,epoch,ordinal,call_id,action,primitive_id,capability,arguments,resource_path)
            SELECT e.id,k.epoch,k.ordinal,format('plan-slot-%s-%s',k.epoch,k.ordinal),
              p.action,p.primitive_id,p.capability,'{{}}',s.id::text
            FROM harness.app_execution e JOIN harness.app_session s ON s.id=e.session
            CROSS JOIN (SELECT epoch,ordinal FROM generate_series(1,8) epoch CROSS JOIN generate_series(1,4) ordinal
                        WHERE (epoch,ordinal)<>(1,1)) k
            CROSS JOIN harness.app_primitive p WHERE s.model='synthetic-history' AND p.action='read_file' AND p.version=1;
            INSERT INTO harness.app_v2_legacy_scope
            SELECT 'bench', 'legacy-plan-' || n, md5('owner-' || n)::uuid, md5('workspace-' || n)::uuid
            FROM generate_series(1,1024) n;
            INSERT INTO harness.app_v2_legacy_scope VALUES ('bench','mapped-plan',{owner[1]},{ws[1]});
            INSERT INTO harness.app_residual(operation,workspace,resource,writes)
            SELECT operation, 'legacy-plan-' || ordinal, 'ignored', true FROM (
                SELECT operation,row_number() OVER (ORDER BY operation) ordinal
                FROM harness.app_tool WHERE operation IS NOT NULL
            ) numbered;
            UPDATE harness.app_residual SET workspace='mapped-plan' WHERE operation={operation[1]};
            SET CONSTRAINTS harness.app_execution_v2_coordinates DEFERRED;
            UPDATE harness.app_execution SET v2_owner={owner[1]},v2_workspace={ws[1]} WHERE id={int(target[1])};
            UPDATE harness.app_v2_session SET owner={owner[1]},workspace={ws[1]} WHERE session='{target[0]}';
            UPDATE harness.app_session SET workspace={ws[1]} WHERE id='{target[0]}';
            UPDATE harness.app_execution e SET state='waiting'
            FROM harness.app_session s WHERE e.session=s.id AND s.model='synthetic-history';
            SELECT harness._app_v2_identity_write_lock();
            INSERT INTO harness.app_v2_binding(binding_id,binding_version,owner,workspace,role_mask,visibility_scope,pairing_key,revoked)
            SELECT md5('binding-' || n)::uuid,1,{owner[1]},{ws[1]},1,'workspace',sha256(int4send(n)),true
            FROM generate_series(1,1024) n;
            INSERT INTO harness.app_v2_binding_primitive
            SELECT md5('binding-' || n)::uuid,1,'read_file',10000+n FROM generate_series(1,1024) n;
            COMMIT;
            ANALYZE;
        """)
        inputs['list_slots'] = [param(t, v) for t, v in zip(('uuid', 'bigint', 'integer', 'uuid'),
                                                            (target[0], target[1], 8, row['workspace']))]
        inputs['candidates_plan'][8] = param('bigint', target[1])
        inputs['candidates_plan'][12] = param('integer', 2)
        candidate_types = ','.join(t for t, _ in inputs['candidates_plan'])
        inputs['candidates_plan'][13] = param('integer',8)
        candidate_values = ','.join(v for _, v in inputs['candidates_plan'])
        expected = [f'{ordinal}|read_file|1|' for ordinal in (3, 4)]
        prefix = f"PREPARE measured({candidate_types}) AS {queries['candidates_plan']};"
        result = f.psql(prefix + f"EXECUTE measured({candidate_values});").splitlines()
        if len(result) != 2 or any(not line.startswith(stem) for line, stem in zip(result, expected)):
            raise ValueError(f'candidate page lost current-epoch cursor order: {result}')
        inputs['candidates_plan'][9] = param('integer', 1)
        capped_values = ','.join(v for _, v in inputs['candidates_plan'])
        capped = f.psql(prefix + f"EXECUTE measured({capped_values});").splitlines()
        if len(capped) != 1 or not capped[0].startswith(expected[0]):
            raise ValueError(f'candidate plan exceeded page capacity: {capped}')
        residual_types = ','.join(t for t, _ in inputs['check_residual'])
        residual_values = ','.join(v for _, v in inputs['check_residual'])
        prefix = f"PREPARE measured({residual_types}) AS {queries['check_residual']};"
        if f.psql(f"{prefix} EXECUTE measured({residual_values});") != 't':
            raise ValueError('mapped residual probe failed')
        if f.psql(f"BEGIN; UPDATE harness.app_residual SET workspace={ws[1]},resource='sample' "
                  f"WHERE operation={operation[1]}; {prefix} EXECUTE measured({residual_values}); ROLLBACK;") != 't':
            raise ValueError('direct residual probe failed')
    populated = collect(f, queries, inputs)
    if 'Seq Scan attempt' in populated['authority_plan']['force_generic_plan']['plan']:
        raise ValueError('populated attempt check retained a sequential scan')
    if signed_history >= 1024:
        slots = populated['list_slots']['force_generic_plan']
        if slots['rows'] != 4 or any(node in slots['plan'] for node in
                                     ('Seq Scan app_primitive', 'Seq Scan app_scope_coordinate')):
            raise ValueError('populated offer must resolve one slot through indexed catalogs')
        required = {
            'candidate_executions': ('app_execution_v2_tool_candidates',),
            'candidates_plan': ('app_tool_pkey',),
            'grant_plan': ('app_tool_operation_key',),
            'context_chunks': ('app_tool_chunk_pkey',),
            'check_residual': ('app_residual_workspace', 'app_v2_legacy_scope_workspace'),
        }
        for name, indexes in required.items():
            nodes = populated[name]['force_generic_plan']['plan']
            if any('Seq Scan' in node or 'app_tool_execution_call_id_key' in node or
                   'Incremental Sort' in node for node in nodes):
                raise ValueError(f'{name} retained a forbidden path: {nodes}')
            for index in indexes:
                if not any(index in node for node in nodes):
                    raise ValueError(f'{name} did not use {index}: {nodes}')
        scoped = populated['candidate_executions']['force_generic_plan']
        if scoped['rows'] != 1:
            raise ValueError('candidate execution scan crossed workspace scope')
        if populated['grant_plan']['force_generic_plan']['rows'] != 1:
            raise ValueError('grant plan did not resolve the signed operation')
        for name in ('candidates_plan', 'grant_plan', 'context', 'list_slots', 'lock_execution'):
            scans = populated[name]['force_generic_plan']['plan']
            if any(scan in scans for scan in ('Seq Scan app_tool', 'Seq Scan app_v2_tool_grant', 'Seq Scan app_execution', 'Seq Scan app_v2_session', 'Seq Scan app_session')):
                raise ValueError(f'{name} scans retained ledger history')
    version = f.psql("SELECT extversion FROM pg_extension WHERE extname='harness'")
    def sha(path):
        with path.open('rb') as stream:
            return hashlib.file_digest(stream, 'sha256').hexdigest()

    return {'small': small, 'populated': populated, 'population': {
        'history_sessions': history_sessions, 'synthetic_attempts': attempts, 'audited_tool_operations': verified},
        'package': {'version': version, 'module_sha256': sha(assets / 'harness.so'),
                    'install_sha256': sha(assets / f'harness--{version}.sql')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    state = ROOT / '.local/application/structural-qualification'
    parser.add_argument('assets', type=Path, nargs='?', default=state / 'candidate')
    parser.add_argument('output', type=Path, nargs='?', default=state / 'populated-plans.json')
    parser.add_argument('--signed-history', type=int, default=1, help='minimum audited signed operations before measuring populated plans')
    opt = parser.parse_args()
    if opt.signed_history < 1:
        parser.error('--signed-history must be positive')
    assets = opt.assets.resolve()
    with subprocess.Popen([assets / 'fixture-provider','1','tool','8'], stdout=subprocess.PIPE, text=True) as provider:
        try:
            origin = provider.stdout.readline().strip()
            assert origin.startswith('http://127.0.0.1:')
            with fixture(assets, evidence=True, environment={'RELMOOR_PROVIDER_TEST_BASE_URL': origin}) as server:
                opt.output.write_text(json.dumps(measure(server, assets, opt.signed_history), indent=2) + '\n')
        finally:
            provider.terminate()
