#!/usr/bin/env python3
"""M4.0 (1..N DB workers) + M4.1 (parallel batched tools) + long-running tool verification."""
import argparse
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'harness'))
from mock_provider import start_mock_provider
from runtime_v2 import LOCAL, PG, fixture, require, wait_until

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / '.local/application/test-build'


def run_test(binary, *args, timeout=60):
    res = subprocess.run([str(binary), *map(str, args)], capture_output=True, text=True, timeout=timeout)
    if res.returncode != 0:
        raise RuntimeError(f'{binary.name} {args[0]} failed ({res.returncode}):\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}')
    print(res.stdout.strip(), flush=True)


def result_worker_recovery(build, origin):
    library = build / 'channel_pressure.so'
    preload = ':'.join(filter(None, (os.environ.get('LD_PRELOAD'), str(library))))
    for cut in ('UNCOMMITTED', 'COMMITTED'):
        with tempfile.TemporaryDirectory(dir=LOCAL, prefix='result-cut-') as directory:
            marker = Path(directory) / 'lose-result'
            with fixture(build, environment={
                'RELMOOR_SPLIT_WORKERS': '1',
                'RELMOOR_PROVIDER_TEST_BASE_URL': origin,
                'LD_PRELOAD': preload,
                f'HARNESS_TEST_LOSE_{cut}_RESULT': str(marker),
            }) as f:
                f.worker()
                f.psql('ALTER SYSTEM SET harness.db_workers = 2')
                f.restart()
                f.seed_bench()
                primary = int(f.psql("""SELECT pid FROM pg_locks WHERE locktype='advisory'
                    AND granted AND objsubid=1 AND (classid::bigint << 32) + objid::bigint = 4859972357858806"""))
                secondary = int(wait_until(lambda: f.psql(f"""SELECT pid FROM pg_stat_activity
                    WHERE backend_type='harness database' AND pid <> {primary}""")))
                f.psql("""CREATE TABLE public.result_writer(execution bigint PRIMARY KEY, pid integer);
                    CREATE FUNCTION public.record_result_writer() RETURNS trigger LANGUAGE plpgsql AS $$
                    BEGIN
                        IF NEW.state='succeeded' THEN
                            INSERT INTO public.result_writer VALUES (NEW.execution, pg_backend_pid());
                        END IF;
                        RETURN NEW;
                    END $$;
                    CREATE TRIGGER record_result_writer AFTER UPDATE OF state ON harness.app_inference
                    FOR EACH ROW EXECUTE FUNCTION public.record_result_writer();""")
                marker.touch()
                run_test(build / 'harness-m4-test', 'terminal', f.private / 'ca.crt', f.port,
                         f.private / 'pairing.key', f.evidence_key)
                require(not marker.exists() and not f.psql(f'SELECT pid FROM pg_stat_activity WHERE pid={secondary}'),
                        'RESULT cut did not retire the destination worker')
                require(f.psql(f'SELECT pid FROM pg_stat_activity WHERE pid={primary}') == str(primary),
                        'RESULT cut retired the START worker')
                require(f.psql("""SELECT concat_ws(',', count(*), count(*) FILTER
                    (WHERE epoch=1 AND worker_index=0 AND state='succeeded'))
                    FROM harness.app_inference""") == '12,12', 'lost RESULT changed an inference epoch or START worker')
                first_writer = f.psql('SELECT pid FROM public.result_writer ORDER BY execution LIMIT 1')
                require(first_writer == str(primary if cut == 'UNCOMMITTED' else secondary),
                        'first RESULT committed on the wrong side of the worker exit')
                require(f.psql("""SELECT count(*) FROM harness.app_event
                    WHERE kind='assistant_message'
                    AND harness._app_v2_context_display(execution,epoch,display_start,display_count,display_bytes)='pong'""") == '12',
                    'RESULT replay lost or duplicated assistant output')
                print(f'PASS: RESULT worker exit ({cut.lower()}) preserved exact terminal outcomes and START capacity')


def main(build=BUILD):
    binary = build / 'harness-m4-test'
    srv, prov_port = start_mock_provider()
    origin = f'http://127.0.0.1:{prov_port}'
    try:
        result_worker_recovery(build, origin)
        # 1. Parallel 4-tool batch + mid-batch cancel + long-running tool (>2x idle timeout)
        with fixture(build, environment={
            'RELMOOR_SPLIT_WORKERS': '1',
            'RELMOOR_PROVIDER_TEST_BASE_URL': origin,
        }) as f:
            f.worker()
            f.psql("ALTER SYSTEM SET harness.quic_idle_timeout_ms = 1500;")
            f.restart()
            f.seed_bench()
            run_test(binary, 'parallel', f.private / 'ca.crt', f.port,
                     f.private / 'pairing.key', f.evidence_key, '4')
            run_test(binary, 'cancel-long', f.private / 'ca.crt', f.port,
                     f.private / 'pairing.key', f.evidence_key)
            run_test(binary, 'long-tool', f.private / 'ca.crt', f.port,
                     f.private / 'pairing.key', f.evidence_key, '3500')
            f.psql("ALTER SYSTEM SET harness.db_workers = 2;")
            f.restart()
            f.psql("""CREATE TABLE public.inference_writers(execution bigint, epoch integer, pid integer);
                CREATE FUNCTION public.record_inference_writer() RETURNS trigger LANGUAGE plpgsql AS $$
                BEGIN
                    IF NEW.state='succeeded' THEN
                        INSERT INTO public.inference_writers VALUES (NEW.execution, NEW.epoch, pg_backend_pid());
                    END IF;
                    RETURN NEW;
                END $$;
                CREATE TRIGGER record_inference_writer AFTER UPDATE OF state ON harness.app_inference
                FOR EACH ROW EXECUTE FUNCTION public.record_inference_writer();""")
            run_test(binary, 'parallel', f.private / 'ca.crt', f.port,
                     f.private / 'pairing.key', f.evidence_key, '1')
            require(f.psql("""SELECT i.worker_index=0 AND w.pid<>l.pid
                FROM harness.app_inference i JOIN public.inference_writers w USING (execution,epoch)
                CROSS JOIN pg_locks l WHERE i.epoch=1 AND l.locktype='advisory' AND l.granted AND l.objsubid=1
                AND (l.classid::bigint << 32) + l.objid::bigint = 4859972357858806""") == 't',
                    'tool-bearing RESULT did not run on the credited secondary worker')
            require(f.psql("""SELECT count(*) FROM harness.app_inference i JOIN harness.app_tool t USING (execution,epoch)
                JOIN harness.app_event e ON (e.execution,e.epoch)=(i.execution,i.epoch) AND e.kind='usage'
                JOIN harness.app_v2_tool_grant g ON g.operation=t.operation
                WHERE i.execution=(SELECT max(execution) FROM public.inference_writers) AND g.xmin=e.xmin""") == '1',
                    'first tool grant did not commit with its provider result')
            print('PASS: a forwarded tool-bearing RESULT fused its first offer on the credited worker', flush=True)
            run_test(binary, 'cancel-long', f.private / 'ca.crt', f.port,
                     f.private / 'pairing.key', f.evidence_key)

        # 2. M4.0: 4 concurrent DB workers + multi-tool batches across 4 pairs
        with fixture(build, environment={
            'RELMOOR_SPLIT_WORKERS': '1',
            'RELMOOR_PROVIDER_TEST_BASE_URL': origin,
        }) as f:
            f.worker()
            f.psql("ALTER SYSTEM SET harness.db_workers = 4;")
            f.restart()
            f.seed_bench(shared_observer=True)
            n_db = int(f.psql("SELECT count(*) FROM pg_stat_activity WHERE backend_type LIKE 'harness database%';").strip())
            require(n_db == 4, f'expected 4 harness database workers, found {n_db}')
            print(f'PASS: verified {n_db} concurrent harness database workers online', flush=True)
            run_test(binary, 'multi-worker', f.private / 'ca.crt', f.port,
                     f.private / 'pairing.key', f.evidence_key, '4', '15', '4')
    finally:
        srv.shutdown()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=BUILD)
    main(parser.parse_args().build.resolve())
