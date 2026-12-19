#!/usr/bin/env python3
"""Exercise the real SSL/AIO PostgreSQL kit and the worker's QUIC in one process tree."""
import argparse
from pathlib import Path
import select
import shlex
import socket
import subprocess as sp
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'harness'))
from runtime_cluster import CLUSTER, PG, loaded
from runtime_v2 import fixture, require


def quote(path):
    return "'" + str(path).replace("'", "''") + "'"


def run(build, io_method):
    with fixture(build, evidence=True) as f:
        previous = f.worker()
        sp.run([CLUSTER, 'stop'], env=f.env, check=True, timeout=10)
        conf = f.state / 'application.conf'
        pgdata = f.state / 'pgdata'
        with socket.socket() as address:
            address.bind(('127.0.0.1', 0))
            port = address.getsockname()[1]
        hba = pgdata / 'pg_hba.conf'
        hba.write_text('hostssl postgres core3_admin 127.0.0.1/32 trust\n' + hba.read_text())
        with conf.open('a') as config:
            config.write(f"\nlisten_addresses = '127.0.0.1'\nport = {port}\nio_method = {io_method}\nssl = on\n"
                         f"ssl_cert_file = {quote(f.private / 'tls.crt')}\n"
                         f"ssl_key_file = {quote(f.private / 'tls.key')}\n")
        # A test-only second launch with the same installed fixture and
        # database; cluster.sh intentionally enables no TCP admin listener.
        sp.run([PG / 'pg_ctl', '-D', pgdata, '-l', f.state / 'postgres.log',
                '-o', '-c ' + shlex.quote(f'config_file={conf}'), '-w', 'start'], env=f.env, check=True, timeout=25)
        admin_env = dict(f.env, PGSSLMODE='verify-full', PGSSLROOTCERT=str(f.private / 'ca.crt'),
                         PGHOSTADDR='127.0.0.1', PGGSSENCMODE='disable')
        admin_env.pop('PGSERVICE', None)
        with sp.Popen([PG / 'psql', '-XAt', '-v', 'ON_ERROR_STOP=1', '-h', 'localhost', '-p', str(port),
                       '-U', 'core3_admin', '-d', 'postgres'], stdin=sp.PIPE, stdout=sp.PIPE, text=True,
                      env=admin_env) as admin:
            def query(sql):
                admin.stdin.write(sql + ';\n')
                admin.stdin.flush()
                require(select.select([admin.stdout], [], [], 8)[0], 'PG TLS probe deadline')
                return admin.stdout.readline().strip()

            sql = ("SELECT concat_ws('|', current_setting('server_version'), current_setting('io_method'), "
                   "(SELECT extname FROM pg_extension WHERE extname = 'harness'), "
                   "(SELECT concat_ws(':', ssl, version) FROM pg_stat_ssl WHERE pid = pg_backend_pid()))")
            # Keep a verified PG TLS backend connected during the QUIC handshake.
            observed = query(sql)
            require(observed.startswith(f'19.0|{io_method}|harness|t:TLSv1.'), f'wrong verified PostgreSQL TLS result: {observed}')
            # A split listener has no database connection and never appears
            # in pg_stat_activity. Use the restarted fixture's listener PID.
            worker = f.worker(previous)
            f.ping()
            print(f'PASS: {observed}; authenticated QUIC Hello and Ping/Pong', flush=True)
            postmaster = int((pgdata / 'postmaster.pid').read_text().splitlines()[0])
            process = Path(f'/proc/{worker}')
            parent = next(line for line in (process / 'status').read_text().splitlines() if line.startswith('PPid:'))
            require(int(parent.split()[1]) == postmaster and
                    b'postgres: harness application' in (process / 'cmdline').read_bytes(),
                    'QUIC listener is not the restarted PostgreSQL worker')
            def crypto(pid):
                files = loaded(pid)
                result = []
                for prefix in ('libssl.so.3', 'libcrypto.so.3'):
                    matches = [item for item in files if item[0].startswith(prefix)]
                    require(len(matches) == 1, f'expected one {prefix} file identity: {files}')
                    result.extend(matches)
                return result
            postmaster_crypto, worker_crypto = crypto(postmaster), crypto(worker)
            require(postmaster_crypto == worker_crypto, 'worker and postmaster used different OpenSSL file identities')
            print(f'PASS: one shared OpenSSL ABI in each process: {worker_crypto}', flush=True)
            try:
                admin.stdin.write('\\q\n')
                admin.stdin.flush()
                require(admin.wait(timeout=5) == 0, 'verified PostgreSQL TLS connection exited nonzero')
            finally:
                if admin.poll() is None:
                    admin.kill()
        start = time.monotonic()
        sp.run([CLUSTER, 'stop'], env=f.env, check=True, timeout=10)
        print(f'PASS: isolated cluster fast stop in {time.monotonic() - start:.3f} s', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', required=True, type=Path)
    parser.add_argument('--io-method', required=True, choices=('worker', 'io_uring'))
    args = parser.parse_args()
    run(args.build.resolve(), args.io_method)


if __name__ == '__main__':
    main()
