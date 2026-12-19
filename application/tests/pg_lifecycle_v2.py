"""Interrupt current typed admissions under a held PG lock and verify the durable cut."""
import argparse
import os
from pathlib import Path
import signal
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'harness'))
from runtime_v2 import PG, coordinate, fixture, require, wait_until
from runtime_cluster import process_identity
from sql_session import Session


def check(assets, method):
    with fixture(assets, evidence=True, environment={'RELMOOR_SPLIT_WORKERS':'1'}) as f:
        if method:
            f.psql(f"ALTER SYSTEM SET io_method='{method}'")
            f.restart()
            require(f.psql('SHOW io_method') == method, 'wrong PostgreSQL I/O method')
        args = [assets / 'harness-worker-probe',f.port,f.private / 'ca.crt',f.private / 'pairing.key']
        for n, interrupt in enumerate(('pg_cancel_backend','pg_terminate_backend'),1):
            with Session([PG / 'psql','-XAtq','-h',f.state / 's','-U','core3_admin','-d','postgres']) as lock:
                holder = int(lock.execute("BEGIN; LOCK harness.app_session IN ACCESS EXCLUSIVE MODE; SELECT pg_backend_pid();"))
                with subprocess.Popen([*args,str(n)], stdout=subprocess.PIPE,text=True) as client:
                    try:
                        pid = int(wait_until(lambda: f.psql(f"SELECT pid FROM pg_stat_activity WHERE backend_type='harness database' "
                                                            f"AND {holder}=ANY(pg_blocking_pids(pid))")))
                        require(f.psql(f"SELECT {interrupt}({pid})") == 't', 'worker signal failed')
                        status = client.communicate(timeout=10)
                        if n == 1:
                            require(client.returncode == 0 and status[0].strip() == 'unavailable' and process_identity(pid),
                                    'ordinary cancellation failed to preserve the DB worker')
                        else:
                            wait_until(lambda: not process_identity(pid))
                            require(client.returncode != 0, 'terminated admission received an unexpected receipt')
                        require(lock.execute('SELECT pg_backend_pid();') == str(holder), 'lock holder lost its connection')
                        lock.execute("ROLLBACK; SELECT 'done';")
                    finally:
                        if client.poll() is None: client.terminate()
            rid = coordinate(0x68,n)
            require(f.psql(f"SELECT count(*) FROM harness.app_v2_request WHERE request_id='{rid}'") == '0',
                    'interrupted Open committed')
            if n == 2:
                wait_until(lambda: f.psql(f"SELECT EXISTS (SELECT FROM pg_locks WHERE locktype='advisory' AND granted "
                                          f"AND objsubid=1 AND (classid::bigint << 32)+objid::bigint=4859972357858806 AND pid<>{pid})") == 't')
                wait_until(lambda: int(f.psql(f"SELECT public.bench_v2_binding_stamp('{coordinate(0x42,0)}')") or 0) > 0)
            session = subprocess.check_output([*args,str(n)],text=True,timeout=10).strip()
            require(subprocess.check_output([*args,str(n)],text=True,timeout=10).strip() == session and
                    f.psql(f"SELECT session FROM harness.app_v2_request WHERE request_id='{rid}'") == session,
                    'replayed Open did not retain its single receipt')
        f.psql('SELECT pg_reload_conf()')
        require(f.psql("SELECT count(*) FROM harness.app_session") == '2','unexpected durable session count')
        workers = list(map(int,f.psql("SELECT pid FROM pg_stat_activity WHERE backend_type IN "
                                      "('harness database','harness io','harness application')").splitlines()))
        io = f.worker()
        workers = set(workers+[io])
        marker = f.state / 'pgdata/postmaster.pid'
        pid = int(marker.read_text().splitlines()[0])
        require(pid > 1 and (pid, process_identity(pid)[1]) in f.cluster.postmasters, 'unexpected postmaster identity')
        os.kill(pid,signal.SIGKILL)
        wait_until(lambda: all(not process_identity(p) for p in workers | {pid}),timeout=8)
        if marker.exists():
            require(int(marker.read_text().splitlines()[0]) == pid, 'postmaster marker changed')
            marker.unlink()
        print('PASS: SQL cancel, SIGTERM, exact Open replay, surviving lock holder and postmaster-death cleanup')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--build',required=True,type=Path)
    parser.add_argument('--io-method',choices=('worker','io_uring'))
    opt = parser.parse_args()
    check(opt.build.resolve(),opt.io_method)
