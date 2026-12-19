"""Run narrow packaged v2 qualification cuts without the retired client bridge."""
import argparse
import csv
import json
import os
import select
import signal
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'harness'))
from worker_recovery import recovery
from bench_tool_audit import audit as audit_tool
from runtime_v2 import LOCAL, PG, fixture, require, wait_until
from sql_session import Session

ROOT = Path(__file__).resolve().parents[2]
TESTS = ROOT / 'application/tests'


def run(*args, timeout=15):
    subprocess.run(args, check=True, timeout=timeout)


def native(assets):
    with tempfile.TemporaryDirectory(prefix='v2-wire-', dir=LOCAL) as temp:
        private = Path(temp) / 'private'
        run(ROOT / 'scripts/application/identity.sh', private)
        run(sys.executable, '-B', TESTS / 'check_wire.py')
        run(assets / 'sdk-consumer', private / 'ca.crt')
        run(assets / 'harness-wire-test', ROOT / 'proto/vectors.json')
        other = Path(temp) / 'other'
        run(ROOT / 'scripts/application/identity.sh', other)
        run(assets / 'harness-raw-quic-test', private / 'tls.crt', private / 'tls.key', private / 'ca.crt',
            other / 'ca.crt', other / 'tls.key')
        run(assets / 'harness-quic-test', private / 'tls.crt', private / 'tls.key', private / 'ca.crt')
        run(assets / 'harness-quic-test', '--transport-trial', private / 'tls.crt', private / 'tls.key',
            private / 'ca.crt', timeout=60)
        print('PASS: native HARNESS-LANES TLS, stream isolation, and SDK reconnect', flush=True)


def psql(f, database, *args):
    run(PG / 'psql', '-Xq', '-h', f.state / 's', '-p', '5432', '-U', 'core3_admin',
        '-d', database, '-v', 'ON_ERROR_STOP=1', *args)


def dsn(f, database='postgres'):
    return f"host={f.state / 's'} port=5432 user=core3_admin dbname={database}"


def live(assets):
    for split in ('0', '1'):
        with fixture(assets, environment={'RELMOOR_SPLIT_WORKERS': split}) as f:
            f.worker()
            if split == '0':
                f.psql("""CREATE FUNCTION pg_temp.harness_memory_test() RETURNS void
                          AS 'harness', 'harness_memory_test' LANGUAGE C;
                          SELECT pg_temp.harness_memory_test();""")
                print('PASS: PostgreSQL memory resource telemetry and context reuse', flush=True)
            run(assets / 'harness-raw-quic-test', f.private / 'tls.crt', f.private / 'tls.key',
                f.private / 'ca.crt', f.port)
            require(f.psql('SELECT count(*) FROM harness.app_session') == '0', 'early data created durable state')
            f.psql("ALTER SYSTEM SET harness.max_attachments = 2;")
            f.restart()
            run(sys.executable, '-B', TESTS / 'server_v2_live.py', '--psql', PG / 'psql',
                '--client', assets / 'harness-quic-test', '--disposable-dsn', dsn(f), '--port', f.port,
                '--ca', f.private / 'ca.crt', '--cert', f.private / 'tls.crt', '--key', f.private / 'tls.key')
            psql(f, 'postgres', '-f', TESTS / 'v2_identity_snapshot.sql')
        print(f'PASS: registry snapshot invalidation, abort and commit (split={split})', flush=True)


def interposer(library):
    return ':'.join(str(part) for part in (os.environ.get('RELMOOR_IPC_SANITIZER_PRELOAD'),
                                           os.environ.get('LD_PRELOAD'), library) if part)

def measure_allocations(assets, mode):
    from mock_provider import start_mock_provider
    srv, port = start_mock_provider()
    srv.allocation_preview = True
    try:
        with tempfile.TemporaryDirectory(dir=LOCAL, prefix='worker-allocations-') as tmp:
            directory = Path(tmp)
            start, counts, report = (directory / n for n in ('start', 'counts.tsv', 'stacks.json'))
            counts.touch()
            with fixture(assets, evidence=True, environment={
                'RELMOOR_SPLIT_WORKERS': '1',
                'RELMOOR_PROVIDER_TEST_BASE_URL': f'http://127.0.0.1:{port}',
                'LD_PRELOAD': interposer(assets / 'native_allocations.so'),
                'RELMOOR_FIXTURE_ALLOC_START': str(start),
                'RELMOOR_FIXTURE_ALLOC_TRACE': str(counts),
                'RELMOOR_FIXTURE_ALLOC_STACKS': str(directory),
            }) as f:
                def workers():
                    return {r['pid'] for r in f.process_roles(True)
                            if r['backend_type'] in ('harness application', 'harness database')}

                pids = workers()
                run(assets / 'harness-m4-test', mode, f.private / 'ca.crt', f.port,
                    f.private / 'pairing.key', f.evidence_key, start, timeout=40)
                require(workers() == pids, 'worker restarted during allocation measurement')

            traces = sorted(directory.glob('alloc-*.trace'))
            require(start.is_file() and traces, 'steady-state allocation trace was not armed')
            worker_args = [arg for pid in sorted(pids) for arg in ('--pid', str(pid))]
            run(sys.executable, '-I', '-B', TESTS / 'allocation_stacks.py', '--object', assets / 'harness.so',
                '--counts', counts, '--output', report, *worker_args, *traces, timeout=120)
            data = json.loads(report.read_text())
            windows = data['windows']
            require(all(w['cut'] == 'whole-turn' and w['pid'] in pids for w in windows),
                    'unexpected allocation window or worker')
            calls = sum(w['calls'] for w in windows)
            if mode == 'allocations-control':
                print(f'OBSERVED: {calls} intercepted C++ new/new[] calls across {len(windows)} whole-turn windows '
                      f'(includes non-hot control operations)')
                return
            if calls:
                for stack in sorted(data['stacks'], key=lambda s: -s['calls'])[:12]:
                    print(f"{stack['calls']} allocations, {stack['bytes']} bytes", file=sys.stderr)
                    for frame in stack['frames']:
                        print(f"  {frame.get('function', '<unresolved>')}  {frame.get('location', '')}", file=sys.stderr)
                raise RuntimeError(f"{calls} intercepted C++ new/new[] calls in {len(windows)} steady-state whole-turn windows")
            print(f'PASS: zero intercepted C++ new/new[] calls across {len(windows)} whole-turn windows on {len(pids)} workers')
    finally:
        srv.shutdown()
        srv.server_close()

def allocations(assets):
    measure_allocations(assets, 'allocations')
    measure_allocations(assets, 'allocations-control')


def buffered(assets):
    from runtime_v2 import coordinate
    with tempfile.TemporaryDirectory(dir=LOCAL, prefix='buffered-') as tmp:
        directory = Path(tmp)
        library, blocked = assets / 'channel_pressure.so', directory / 'blocked'
        with fixture(assets, evidence=True, environment={'LD_PRELOAD': interposer(library),
                     'HARNESS_TEST_BUFFERED_ROW':str(blocked), 'RELMOOR_SPLIT_WORKERS':'1'}) as f:
            f.psql((TESTS / 'buffered_replay.sql').read_text())
            with subprocess.Popen([assets / 'harness-replay-floor-test', f.port,
                    f.private / 'ca.crt', f.private / 'pairing.key'], stdout=subprocess.PIPE, text=True) as peer:
                try:
                    wait_until(blocked.exists, timeout=8)
                    sibling, expired = coordinate(0x41,1), coordinate(0x41,2)
                    f.psql(f"SELECT harness._app_v2_record_archive('{expired}',1,3,'file:///fixture',sha256('x'::bytea))")
                    require(select.select([peer.stdout],[],[],8)[0] and peer.stdout.readline().strip() == 'expired',
                            'expired attachment waited for replay credit')
                    f.psql(f"SELECT harness._app_v2_append_status('{sibling}',id,6) "
                           f"FROM harness.app_execution WHERE session='{sibling}'")
                    require(peer.wait(timeout=8) == 0, 'sibling replay or cursor changed')
                finally:
                    if peer.poll() is None: peer.terminate()
    print('PASS: retained floor retired a buffered page without new credit and its sibling delivered the next row')


@contextmanager
def hold_primary_flush(f, hold):
    walwriter = int(f.psql("SELECT pid FROM pg_stat_activity WHERE backend_type='walwriter'"))
    writer = os.pidfd_open(walwriter)
    try:
        signal.pidfd_send_signal(writer, signal.SIGSTOP)
        try:
            stat = Path(f'/proc/{walwriter}/stat')
            wait_until(lambda: stat.read_text().rsplit(')', 1)[1].split()[0] == 'T', timeout=5)
            hold.touch()
            yield
        finally:
            hold.unlink(missing_ok=True)
            try:
                signal.pidfd_send_signal(writer, signal.SIGCONT)
            except ProcessLookupError:
                pass  # The postmaster may already have reaped it in the crash cut.
    finally:
        os.close(writer)


def check_flush_cut(f, cut, crash):
    listener = f.worker()
    database = int(f.psql("SELECT pid FROM pg_stat_activity WHERE backend_type='harness database'"))
    flush_sql = "SELECT pg_current_wal_flush_lsn() - '0/0'::pg_lsn"
    premature = cut / 'premature'
    cmd = [f.assets / 'harness-m4-test', 'observe-terminal', f.private / 'ca.crt', f.port,
           f.private / 'pairing.key', f.evidence_key]

    # A summary commit can request a flush covering Prompt before the DB
    # worker has even queued START. Exclude that writer, not the outbox inserts.
    with Session([PG / 'psql', '-XAtq', '-v', 'ON_ERROR_STOP=1', '-d', dsn(f)]) as publisher:
        publisher.execute('BEGIN; SELECT pg_advisory_xact_lock(4859972357858808::bigint);')
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as client:
            try:
                require(select.select([client.stdout], [], [], 8)[0] and client.stdout.readline() == 'bound 0\n',
                        'terminal client did not finish Open before the flush cut')
                with hold_primary_flush(f, cut / 'hold'):
                    client.stdin.write('continue\n')
                    client.stdin.flush()

                    def staged(*kinds):
                        require(client.poll() is None and not premature.exists(), 'output escaped before WAL flush')
                        values = [(cut / k).read_text().strip() if (cut / k).exists() else '' for k in kinds]
                        return [int(v, 16) for v in values] if all(values) else None

                    batch, = wait_until(lambda: staged('batch'), timeout=8)
                    f.ping()  # Wake the I/O reactor while the real primary flush is held.
                    control, start, replay = wait_until(lambda: staged('control', 'start', 'replay'), timeout=8)
                    require(batch >= max(control, start, replay), 'batch omitted an outbound WAL fence')
                    require(int(f.psql(flush_sql)) < min(control, start, replay) and not premature.exists(),
                            'WAL was flushed during the hold')
                    if crash:
                        os.kill(database, signal.SIGKILL)
                        wait_until(lambda: f"(PID {database}) was terminated by signal 9" in
                                   (f.state / 'postgres.log').read_text())
                if crash:
                    f.worker(listener)
                    require(client.wait(timeout=22) != 0, 'old association survived the pre-flush crash')
                else:
                    require(client.wait(timeout=22) == 0, 'flush did not release all pending output')
                    require(int(f.psql(flush_sql)) >= batch, 'primary did not flush the held batch')
                require(not premature.exists(), 'output was consumed before primary flush')
            finally:
                if client.poll() is None:
                    client.terminate()


def primary_flush_gate(assets):
    from mock_provider import start_mock_provider

    provider, port = start_mock_provider()
    try:
        for crash in (False, True):
            with tempfile.TemporaryDirectory(dir=LOCAL, prefix='flush-gate-') as temp:
                cut = Path(temp)
                with fixture(assets, evidence=True, environment={
                    'LD_PRELOAD': interposer(assets / 'channel_pressure.so'),
                    'HARNESS_TEST_FLUSH_CUT': temp,
                    'RELMOOR_SPLIT_WORKERS': '1',
                    'RELMOOR_PROVIDER_TEST_BASE_URL': f'http://127.0.0.1:{port}',
                }) as f:
                    check_flush_cut(f, cut, crash)
        print('PASS: real primary flush held CONTROL, START and replay with live Ping, then released or fenced them on crash')
    finally:
        provider.shutdown()
        provider.server_close()

def pressure(assets):
    primary_flush_gate(assets)
    from mock_provider import start_mock_provider
    srv, port = start_mock_provider()
    srv.pressure = True
    try:
        with tempfile.TemporaryDirectory(dir=LOCAL, prefix='pressure-') as tmp:
            directory = Path(tmp)
            library = assets / 'channel_pressure.so'
            settlement_hold, metadata = directory / 'settlement-control', directory / 'settlement.csv'
            with fixture(assets, evidence=True, environment={
                    'LD_PRELOAD': interposer(library), 'HARNESS_TEST_HOLD_CONTROL': str(settlement_hold),
                    'RELMOOR_SPLIT_WORKERS': '1', 'RELMOOR_PROVIDER_TEST_BASE_URL': f'http://127.0.0.1:{port}',
            }) as f:
                run(assets / 'harness-m4-test', 'settlement-loss', f.private / 'ca.crt',
                    f.port, f.private / 'pairing.key', f.evidence_key, settlement_hold, metadata, timeout=25)
                require(audit_tool(dsn(f), metadata)['verified_operations'] == 2 and
                        f.psql("SELECT concat_ws(',', count(*), count(completion)) FROM harness.app_tool") == '2,2',
                        'Tool reset or association loss changed exact committed outcomes')
                print('PASS: Tool reset retained the Control receipt; association loss did not invent one', flush=True)
            hold, full, fail = (directory / name for name in ('hold','full','fail'))
            loss = directory / 'lose-committed'
            control, replay, replayed = (directory / n for n in ('control', 'replay', 'replayed'))
            recovering, resume = directory / 'recovering', directory / 'hold-recovery'
            replay.touch()
            with fixture(assets, evidence=True, environment={'LD_PRELOAD': interposer(library),
                    'HARNESS_TEST_HOLD_CONTROL':str(control), 'HARNESS_TEST_REPLAY_COMPLETION':str(replay),
                    'HARNESS_TEST_REPLAYED':str(replayed), 'HARNESS_TEST_HOLD_RECOVERY':str(resume),
                    'HARNESS_TEST_RECOVERING':str(recovering), 'RELMOOR_SPLIT_WORKERS':'1',
                    'RELMOOR_PROVIDER_TEST_BASE_URL':f'http://127.0.0.1:{port}'}) as f:
                run(assets / 'harness-m4-test', 'outcomes', f.private / 'ca.crt', f.port,
                    f.private / 'pairing.key', f.evidence_key, control, timeout=25)
                require(replayed.exists(), 'the signed completion did not traverse exact SQL replay')
                require(f.psql("""SELECT concat_ws(',', count(*), count(runner_report), count(completion),
                    count(*) FILTER (WHERE last_chunk=1)) FROM harness.app_tool""") == '4,1,2,4',
                    'unsigned observation, chunks or signed settlements diverged')
                print('PASS: 47 held RPCs and 17 statuses, unsigned observation, invalid proof, exact replay and restored capacity')
                f.psql('ALTER SYSTEM SET harness.db_workers = 2')
                f.restart()
                primary_sql = """SELECT pid FROM pg_locks WHERE locktype='advisory' AND granted AND objsubid=1
                    AND (classid::bigint << 32) + objid::bigint = 4859972357858806"""
                primary = int(wait_until(lambda: f.psql(primary_sql)))
                secondary_sql = f"SELECT pid FROM pg_stat_activity WHERE backend_type='harness database' AND pid<>{primary}"
                secondary = int(wait_until(lambda: f.psql(secondary_sql)))
                with Session([PG / 'psql','-XAtq','-h',f.state / 's','-U','core3_admin','-d','postgres']) as observer:
                    observer_pid = observer.execute('SELECT pg_backend_pid();')
                    resume.touch()
                    try:
                        f.psql(f'SELECT pg_terminate_backend({secondary})')
                        wait_until(recovering.exists)
                        f.psql(f'SELECT pg_terminate_backend({primary})')
                        wait_until(lambda: f.psql(primary_sql) not in ('', str(primary)))
                    finally:
                        resume.unlink(missing_ok=True)
                    wait_until(lambda: 'Primary DB worker changed during secondary recovery' in
                               (f.state / 'postgres.log').read_text())
                    require(observer.execute('SELECT pg_backend_pid();') == observer_pid, 'SQL observer reconnected')
                f.ping()
                print('PASS: primary restart inside secondary recovery fenced the stale generation and preserved the observer')
            hold.touch()
            with fixture(assets, evidence=True, environment={'LD_PRELOAD': interposer(library),
                    'HARNESS_TEST_HOLD_DISPATCH':str(hold), 'HARNESS_TEST_FULL_DISPATCH':str(full),
                    'HARNESS_TEST_RECREATED':str(directory / 'recreated'), 'HARNESS_TEST_FAIL_ENDPOINT':str(fail), 'HARNESS_TEST_LOSE_COMMITTED_OFFER':str(loss), 'RELMOOR_SPLIT_WORKERS':'1',
                    'RELMOOR_PROVIDER_TEST_BASE_URL':f'http://127.0.0.1:{port}'}) as f:
                # Sequence increments survive rollback. Fail the third grant insert once,
                # after two permits have been prepared, and count every subsequent insert.
                f.psql("""CREATE SEQUENCE public.offer_inserts;
                    CREATE FUNCTION public.abort_offer_once() RETURNS trigger LANGUAGE plpgsql AS $$
                    BEGIN
                        IF nextval('public.offer_inserts')=3 THEN RAISE EXCEPTION 'fixture offer abort'; END IF;
                        RETURN NEW;
                    END $$;
                    CREATE TRIGGER abort_offer BEFORE INSERT ON harness.app_v2_tool_grant
                    FOR EACH ROW EXECUTE FUNCTION public.abort_offer_once();""")
                with subprocess.Popen([assets / 'harness-m4-test', 'parallel', f.private / 'ca.crt', f.port,
                        f.private / 'pairing.key', f.evidence_key, '4']) as client:
                    try:
                        wait_until(full.exists, timeout=8)
                        wait_until(lambda: f.psql("SELECT count(*) FROM harness.app_tool WHERE operation IS NOT NULL") == '3')
                        require(f.psql("SELECT count(DISTINCT xmin::text) FROM harness.app_v2_tool_grant") == '1',
                                'three fitting grants did not commit together')
                        require(f.psql("SELECT count(*) FROM harness.app_tool WHERE operation IS NULL") == '1',
                                'fourth grant consumed a durable attempt under pressure')
                        require(f.psql("SELECT last_value FROM public.offer_inserts") == '6',
                                'aborted prefix leaked attempts or failed to retry')
                        require(f.psql("SELECT count(*) FROM harness.attempt a JOIN harness.operation o "
                                       "ON a.operation=o.id WHERE o.recipient='app-external-runner'") == '3',
                                'aborted dispatch left a durable attempt')
                        hold.unlink()
                        require(client.wait(timeout=16) == 0, 'released lane failed to deliver four fresh dispatches')
                    finally:
                        if client.poll() is None: client.terminate()
                require(f.psql("SELECT count(*) FROM harness.app_tool WHERE completion IS NOT NULL") == '4',
                        'settlement count diverged after releasing the slow consumer')
                with Session([PG / 'psql','-XAtq','-h',f.state / 's','-U','core3_admin','-d','postgres']) as observer:
                    observer_pid = observer.execute('SELECT pg_backend_pid();')
                    previous = f.worker()
                    fail.touch()
                    probe = subprocess.run([assets / 'harness-worker-probe', f.port,
                        f.private / 'ca.crt', f.private / 'pairing.key', '1'], timeout=12)
                    require(probe.returncode != 0, 'a callback failure allowed the admission to continue')
                    f.worker(previous)
                    wait_until((directory / 'recreated').exists)
                    require(observer.execute('SELECT pg_backend_pid();') == observer_pid, 'worker fault interrupted SQL observer')
                    log = (f.state / 'postgres.log').read_text()
                    require('Cannot restore DB worker channel' in log,
                            'worker failed without its deferred diagnostic')
                loss.touch()
                args = [f.private / 'ca.crt', f.port, f.private / 'pairing.key', f.evidence_key, '2']
                with subprocess.Popen([assets / 'harness-m4-test', 'parallel', *args]) as interrupted:
                    try:
                        wait_until(lambda: not loss.exists(), timeout=10)
                        require(interrupted.wait(timeout=18) != 0, 'pre-publication worker loss delivered a fresh grant')
                    finally:
                        if interrupted.poll() is None:
                            interrupted.terminate()
                wanted = f.psql("SELECT concat_ws(',',operation,attempt,generation) FROM harness.app_tool "
                                "WHERE completion IS NULL ORDER BY operation").splitlines()
                require(len(wanted) == 2, 'worker loss did not leave two recoverable grants')
                got = subprocess.check_output([assets / 'harness-m4-test', 'recover-batch', *args], text=True, timeout=15)
                require(sorted(got.splitlines()) == sorted(wanted), 'recovery changed a committed attempt identity')
                print('PASS: abort withdrew staged permits and post-commit worker loss reconciled both original attempts')
                print('PASS: mixed grants, one batched commit before pressure, reverse settlement and worker-local recovery')
    finally:
        srv.shutdown()
        srv.server_close()


def streaming(assets):
    # Each HTTP response is larger than libcurl's write buffer. Eight concurrent
    # sessions must all reach their durable final and acknowledge their own cursor.
    with subprocess.Popen([assets / 'fixture-provider', '1', '32', '1024', '0', '--hold-final'],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as provider:
        try:
            origin = provider.stdout.readline().strip()
            require(origin.startswith('http://127.0.0.1:'), 'missing SSE fixture endpoint')
            with fixture(assets, evidence=True, environment={'RELMOOR_PROVIDER_TEST_BASE_URL': origin}) as f:
                metadata = f.directory / 'stream.csv'
                with subprocess.Popen([assets / 'harness-stream-test', f.port, f.private / 'ca.crt',
                        f.private / 'pairing.key', metadata], stdout=subprocess.PIPE, text=True) as client:
                    try:
                        require(select.select([client.stdout], [], [], 15)[0] and client.stdout.readline() == 'pong\n',
                                'no correlated Pong while provider held the streaming responses')
                        wait_until(lambda: f.psql("SELECT count(*) FROM harness.app_inference "
                                                 "WHERE epoch=1 AND state='started'") == '8', timeout=5)
                        provider.stdin.write('x')
                        provider.stdin.flush()
                        require(client.wait(timeout=12) == 0, 'streaming client failed to drain')
                    finally:
                        if client.poll() is None:
                            client.terminate()
                from bench_stream_audit import audit
                result = audit(dsn(f), metadata)
                require(result['verified_sessions'] == 8 and result['model_events'] == 8 and result['model_bytes'] == 8 * 32768,
                        'some concurrent SSE sessions did not finish')
                require(f.psql("""SELECT concat_ws(',', count(*) FILTER (WHERE labels @> '{"even_stream":"checked"}'
                    AND NOT labels ? 'odd_stream'), count(*) FILTER (WHERE labels @> '{"odd_stream":"checked"}'
                    AND NOT labels ? 'even_stream')) FROM harness.app_v2_session""") == '4,4',
                        'concurrent Prompt labels were lost or leaked into another request')
                print(f'PASS: concurrent SSE progress and exact durable replay {result}', flush=True)
        finally:
            provider.terminate()


def runner(assets):
    with subprocess.Popen([assets / 'fixture-provider', '1', 'tool', '8'],
                          stdout=subprocess.PIPE, text=True) as provider:
        try:
            origin = provider.stdout.readline().strip()
            require(origin.startswith('http://127.0.0.1:'), 'missing bench provider endpoint')
            for split in ('0', '1'):
                for deferred in (False, True):
                    with tempfile.TemporaryDirectory(dir=LOCAL, prefix='runner-fence-') as fence, \
                            fixture(assets, evidence=True, environment={
                                'RELMOOR_SPLIT_WORKERS': split, 'RELMOOR_PROVIDER_TEST_BASE_URL': origin,
                                **({'LD_PRELOAD': interposer(assets / 'channel_pressure.so'),
                                    'HARNESS_TEST_RUNNER_FENCE': fence} if split == '1' else {})
                            }) as f:
                        f.psql("""
                            CREATE TABLE public.fusion_probe (execution bigint, kind text, epoch integer, xid xid8);
                            CREATE FUNCTION public.fusion_probe_row() RETURNS trigger LANGUAGE plpgsql AS $$
                            BEGIN
                                IF TG_TABLE_NAME = 'app_v2_request' THEN
                                    IF NEW.kind = 3 THEN
                                        INSERT INTO public.fusion_probe VALUES (NEW.execution, 'prompt', NULL, pg_current_xact_id());
                                    END IF;
                                ELSIF TG_TABLE_NAME = 'app_inference' THEN
                                    INSERT INTO public.fusion_probe VALUES (NEW.execution, 'begin', NEW.epoch, pg_current_xact_id());
                                ELSIF OLD.completion IS NULL AND NEW.completion IS NOT NULL THEN
                                    INSERT INTO public.fusion_probe VALUES (NEW.execution, 'settle', NULL, pg_current_xact_id());
                                END IF;
                                RETURN NEW;
                            END $$;
                            CREATE TRIGGER fusion_prompt AFTER INSERT ON harness.app_v2_request
                                FOR EACH ROW EXECUTE FUNCTION public.fusion_probe_row();
                            CREATE TRIGGER fusion_begin AFTER INSERT ON harness.app_inference
                                FOR EACH ROW EXECUTE FUNCTION public.fusion_probe_row();
                            CREATE TRIGGER fusion_settle AFTER UPDATE ON harness.app_tool
                                FOR EACH ROW EXECUTE FUNCTION public.fusion_probe_row();
                        """)
                        if deferred:
                            f.psql("""
                                CREATE SEQUENCE public.fusion_epoch1;
                                CREATE SEQUENCE public.fusion_epoch2;
                                CREATE FUNCTION public.fusion_fail_once() RETURNS trigger LANGUAGE plpgsql AS $$
                                BEGIN
                                    IF NEW.epoch = 1 AND nextval('public.fusion_epoch1') = 1 OR
                                       NEW.epoch = 2 AND nextval('public.fusion_epoch2') = 1 THEN
                                        RAISE lock_not_available;
                                    END IF;
                                    RETURN NEW;
                                END $$;
                                CREATE TRIGGER fusion_defer BEFORE INSERT ON harness.app_inference
                                    FOR EACH ROW EXECUTE FUNCTION public.fusion_fail_once();
                            """)
                        metadata = f.directory / 'recovered.csv'
                        run(assets / 'harness-runner-test', f.private / 'ca.crt', f.port,
                            f.private / 'pairing.key', f.evidence_key, metadata,
                            *((fence,) if split == '1' else ()), timeout=25)
                        require(audit_tool(dsn(f), metadata)['verified_operations'] == 1,
                                'reconciliation did not produce exactly one durable signed observation')
                        if split == '1':
                            print('PASS: same-binding CLIENT survived runner supersession and held stale signed report', flush=True)
                        with metadata.open(newline='') as stream:
                            execution = int(next(csv.DictReader(stream))['execution_id'])
                        probe = json.loads(f.psql(f"""SELECT json_agg(json_build_array(kind, epoch, xid::text)
                            ORDER BY CASE kind WHEN 'prompt' THEN 0 WHEN 'begin' THEN epoch * 2 - 1 ELSE 2 END)
                            FROM public.fusion_probe WHERE execution={execution}"""))
                        require(len(probe) == 4 and [r[:2] for r in probe] ==
                                [['prompt', None], ['begin', 1], ['settle', None], ['begin', 2]],
                                f'unexpected durable fusion probes: {probe}')
                        require((probe[0][2] == probe[1][2]) != deferred and
                                (probe[2][2] == probe[3][2]) != deferred and probe[0][2] != probe[2][2],
                                f'incorrect transaction fusion: {probe}')
                        events = json.loads(f.psql(f"""SELECT json_agg(json_build_array(kind, phase) ORDER BY sequence)
                            FROM harness.app_event WHERE execution={execution}
                            AND (kind='tool_observation' OR (kind='status' AND phase IN (1,2)))"""))
                        require(events == [['status', 1], ['status', 2], ['tool_observation', None], ['status', 2]],
                                f'incorrect accepted/inference/observation order: {events}')
                        require(f.psql(f"SELECT state FROM harness.app_execution WHERE id={execution}") == 'completed',
                                'signed tool turn did not complete')
                        if deferred:
                            require(f.psql("SELECT last_value FROM public.fusion_epoch1") == '2' and
                                    f.psql("SELECT last_value FROM public.fusion_epoch2") == '2',
                                    'optional failures did not fire once for each epoch')
                    print(f'PASS: signed fusion and recovery (split={split}, deferred={deferred})', flush=True)
        finally:
            provider.terminate()


def persistence(assets):
    with fixture(assets) as f:
        f.psql('CREATE DATABASE v2_persistence;')
        psql(f, 'v2_persistence', '-c', 'CREATE EXTENSION harness', '-f', TESTS / 'v2_identity.sql',
             '-f', TESTS / 'server_v2_sessions.sql', '-f', TESTS / 'tool_v2_persistence.sql')
        run(sys.executable, '-B', TESTS / 'server_v2_session_race.py', '--psql', PG / 'psql',
            '--disposable-dsn', dsn(f, 'v2_persistence'))
    print('PASS: v2 tool/identity/session persistence and exact concurrent retry', flush=True)


def catalog(assets):
    from sql_identity import check_catalog
    from summary_outbox import check_publication
    with fixture(assets) as f:
        check_catalog(f)
        require(f.psql("SELECT extversion FROM pg_extension WHERE extname='harness'") == '0.0.1',
                'initial catalog has the wrong package version')
        require(f.psql("SELECT count(*) FROM pg_extension_update_paths('harness') WHERE path IS NOT NULL") == '0',
                'initial package must ship without a migration from a previous catalog')
        require(f.psql("""SELECT count(*) FROM pg_proc
            WHERE pronamespace='harness'::regnamespace AND proname IN
            ('_app_recover','_app_events','_app_runner_lock','_app_runner','_app_record_chunk','_app_ack_cursor')""") == '0',
            'initial catalog installed retired worker entry points')
        check_publication(f)
    print('PASS: initial catalog identity', flush=True)


def ipc(assets):
    for mode in ('lanes', 'recheck', 'routing'):
        with tempfile.TemporaryDirectory(prefix='v2-ipc-', dir=LOCAL) as temp:
            owned = Path(temp)
            data, sock = owned / 'data', owned / 's'
            sock.mkdir()
            run(PG / 'initdb', '-D', data, '--no-sync', '--encoding=UTF8', '--no-locale',
                '--auth-local=trust', '--auth-host=reject')
            env = os.environ.copy()
            env.pop('HARNESS_IPC_RECHECK', None)
            env.pop('HARNESS_IPC_ROUTING', None)
            if mode == 'routing':
                env['HARNESS_IPC_ROUTING'] = '1'
            if mode == 'recheck':
                env['HARNESS_IPC_RECHECK'] = '1'
                module = str(assets / 'split_v2_ipc.so')
                env['LD_PRELOAD'] = ':'.join(part for part in (
                    env.get('RELMOOR_IPC_SANITIZER_PRELOAD'), env.get('LD_PRELOAD'), module) if part)
            log = owned / 'server.log'
            with log.open('wb') as output, subprocess.Popen([PG / 'postgres', '-D', data,
                '-c', 'listen_addresses=', '-c', f'unix_socket_directories={sock}',
                '-c', f'dynamic_library_path={assets}:$libdir', '-c', 'harness.enabled=off',
                '-c', 'shared_preload_libraries=harness,split_v2_ipc'], env=env, stdout=output, stderr=output) as server:
                def observe():
                    trace = log.read_text(errors='replace')
                    require(server.poll() is None and 'RELMOOR split IPC cut failed' not in trace, trace)
                    marker = ('RELMOOR split routing survived pending generation retirement' if mode == 'routing'
                              else 'RELMOOR split IPC discriminators passed')
                    return marker in trace
                try:
                    wait_until(observe, timeout=8)
                finally:
                    if server.poll() is None:
                        server.send_signal(signal.SIGINT)
                        try:
                            server.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            server.send_signal(signal.SIGQUIT)
                            server.wait(timeout=5)
    print('PASS: bounded IPC, failed registration and two-worker pending-generation retirement', flush=True)


def main():
    cases = {'native': native, 'live': live, 'runner': runner, 'persistence': persistence, 'catalog': catalog, 'ipc': ipc, 'recovery': recovery, 'streaming': streaming, 'pressure': pressure, 'primary-flush': primary_flush_gate, 'buffered': buffered, 'allocations': allocations}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--formal-rows', type=Path)
    parser.add_argument('--negative-controls', action='store_true')
    parser.add_argument('case', choices=(*cases, 'formal'))
    opt = parser.parse_args()
    LOCAL.mkdir(parents=True, exist_ok=True)
    assets = opt.build.resolve(strict=True)
    if opt.case == 'formal':
        if opt.formal_rows is None:
            parser.error('formal requires --formal-rows')
        from agent_turn_live import formal
        formal(assets, opt.formal_rows, opt.negative_controls)
    else:
        cases[opt.case](assets)


if __name__ == '__main__':
    main()
