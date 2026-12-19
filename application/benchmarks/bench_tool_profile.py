"""Measure nested SPI statements, function time and WAL in a disposable PG19 fixture."""
import argparse
import csv
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

ROOT = Path.cwd()
sys.path[:0] = [str(ROOT / 'application/benchmarks'), str(ROOT / 'application/harness')]
import bench_orchestrator as bench
from bench_tool_audit import audit
from runtime_v2 import Cluster, PG, fixture


def snapshot(f):
    statements = f.psql("""SELECT json_agg(s) FROM (
        SELECT queryid, toplevel, userid, query, plans, calls, total_plan_time, total_exec_time, rows,
               shared_blks_hit, shared_blks_read, wal_bytes, generic_plan_calls, custom_plan_calls
        FROM public.pg_stat_statements(true)
        WHERE dbid=(SELECT oid FROM pg_database WHERE datname=current_database())) s""")
    functions = f.psql("""SELECT json_agg(s) FROM (
        SELECT funcid::regprocedure::text AS func, calls, total_time, self_time
        FROM pg_stat_user_functions WHERE schemaname='harness') s""")
    wal = f.psql("""SELECT json_agg(s) FROM (
        SELECT a.backend_type, io.context, io.writes, io.write_time, io.fsyncs, io.fsync_time, io.write_bytes
        FROM pg_stat_activity a CROSS JOIN LATERAL pg_stat_get_backend_io(a.pid) io
        WHERE io.object='wal' AND a.backend_type IN ('harness application','harness summary publisher')) s""")
    return [json.loads(value) for value in (statements, functions, wal)]


def differences(before, after, keys):
    def key(row):
        return tuple(row[k] for k in keys)
    prior = {key(row): row for row in before}
    for row in after:
        old = prior.get(key(row), {})
        yield {k: v if k in (*keys, 'query') or v is None else v - old.get(k, 0)
               for k, v in row.items()}


def foreground_wal(server, pid, generation):
    bench.flush_fixture_stats(server, generation)
    return json.loads(server.psql(f"""SELECT json_build_array(sum(fsyncs),sum(fsync_time),sum(writes),sum(write_time))
        FROM pg_stat_get_backend_io({pid}) WHERE object='wal'"""))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('server_build', type=Path)
    parser.add_argument('benchmark_build', type=Path)
    parser.add_argument('pgss', type=Path, help='built PG19 contrib/pg_stat_statements directory')
    parser.add_argument('output', type=Path)
    parser.add_argument('--chunks', type=int, choices=(1, 8), default=1)
    parser.add_argument('--native', action='store_true', help='sample the foreground worker with system perf in a separate run')
    args = parser.parse_args()
    server, benchmark, pgss = (p.resolve(strict=True) for p in
                               (args.server_build, args.benchmark_build, args.pgss))
    lib = pgss / 'pg_stat_statements'
    if not lib.with_suffix('.so').is_file():
        parser.error('pg_stat_statements.so is required')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    if args.native:
        os.environ['RELMOOR_BENCH_TOOL_PROVIDER_TRACE'] = str(out / 'http.csv')
    bench.PG, bench.Cluster = PG, Cluster
    os.environ['RELMOOR_SPLIT_WORKERS'] = '0'
    caps = bench.bench_discovery.discover()
    if args.native and caps['perf']['tier'] not in (1, 2):
        parser.error(f"foreground call graph unavailable: {caps['perf'].get('reason')}")
    pg = set(caps['affinity']['default_pg_cpus'])
    client = set(caps['affinity']['default_client_cpus'])
    client_list = ','.join(str(cpu) for cpu in sorted(client))
    provenance = dict(server_revision=(server/'source-commit.txt').read_text().strip(),
                      server_sha256=bench.binary_sha256(server/'harness.so'),
                      client_sha256=bench.binary_sha256(benchmark/'bench-tool'),
                      chunks=args.chunks, server_cpus=sorted(pg), client_cpus=sorted(client))
    factory = bench.cluster_factory(benchmark / 'fixture-provider', pg, client, 0, 0, 0, 'on',
                                    caps['shared_memory']['dynamic_shared_memory_type'], profile=not args.native, chunks=args.chunks)

    class Instrumented(factory):
        def _start(self):
            # ALTER SYSTEM and the extension load affect only this disposable cluster.
            library = str(lib).replace("'", "''")
            with (self.data / 'postgresql.auto.conf').open('a') as settings:
                settings.write(f"shared_preload_libraries='harness,{library}'\n"
                               "pg_stat_statements.track='all'\npg_stat_statements.track_planning=on\n")
            super()._start()

    cluster = factory if args.native else Instrumented
    with fixture(server, cluster_type=cluster, evidence=True) as f:
        provenance['postgres'] = json.loads(f.psql("""SELECT json_object_agg(name,setting) FROM pg_settings
            WHERE name IN ('server_version','synchronous_commit','fsync','track_io_timing','track_wal_io_timing',
                           'wal_sync_method','jit','io_method','track_functions','pg_stat_statements.track_planning')"""))
        (out/'provenance.json').write_text(json.dumps(provenance, indent=2))
        if not args.native:
            declaration = (pgss / 'pg_stat_statements--1.12--1.13.sql').read_text()
            start = declaration.index('CREATE FUNCTION pg_stat_statements(')
            end = declaration.index('CREATE VIEW', start)
            f.psql(declaration[start:end].replace('MODULE_PATHNAME', str(lib).replace("'", "''")))

        def run(tag, seconds):
            metadata = out / f'{tag}-meta.csv'
            with (out / f'{tag}.csv').open('w') as timing:
                subprocess.run(['taskset', '-c', client_list, benchmark / 'bench-tool', '127.0.0.1',
                                f.port, f.private / 'ca.crt', f.private / 'pairing.key',
                                'runtime-test', '1', '0', str(seconds), '5', str(args.chunks), f.evidence_key, metadata,
                                *(['--profile-csv', out/'turns.csv'] if args.native and tag == 'measured' else [])],
                               stdout=timing, timeout=90, check=True)
            return metadata

        run('warm', 2)
        if args.native:
            pid = int(f.psql("SELECT pid FROM pg_stat_activity WHERE backend_type='harness application'"))
            prior_wal = foreground_wal(f, pid, 901)
            event, cmd = bench.bench_discovery.perf_record_command(caps['perf'], pid, out/'perf.data',
                'dwarf,16384', frequency=1999, clock='mono')
            with (out/'perf.log').open('w') as log, subprocess.Popen(cmd, stderr=log) as recorder:
                try:
                    metadata = run('measured', 2)
                finally:
                    recorder.send_signal(signal.SIGINT)
                    recorder.wait(timeout=20)
            final_wal = foreground_wal(f, pid, 902)
            wal = dict(zip(('fsyncs', 'fsync_ms', 'writes', 'write_ms'),
                           [end - start for start, end in zip(prior_wal, final_wal)]))
            (out/'foreground-wal.json').write_text(json.dumps(wal, indent=2))
            perf = caps['perf']['path']
            with (out/'measured.csv').open() as stream:
                boundaries = [int(row['value']) for row in csv.DictReader(stream)
                              if row['kind'] in ('epoch_start_ns', 'epoch_end_ns')]
            start, stop = min(boundaries), max(boundaries)
            if stop - start != 10_000_000_000:
                raise ValueError('expected ten seconds of native timing epochs')
            times = ','.join(f'{at // 1_000_000_000}.{at % 1_000_000_000:09d}' for at in (start, stop))
            for filename, arguments in [('self.txt', ['--no-children', '--call-graph', 'none']),
                                        ('callers.txt', ['--children', '--call-graph', 'graph,0.5,caller']),
                                        ('modules.txt', ['--sort', 'dso', '--no-children', '--call-graph', 'none'])]:
                with (out/filename).open('w') as report:
                    subprocess.run([perf, 'report', '--stdio', '-i', out/'perf.data', '--time', times, '--percent-limit', '0.5', *arguments], stdout=report, check=True)
            from bench_tool_stacks import summarize
            summarize(perf, out, times)
            (out/'perf-command.json').write_text(json.dumps(dict(event=event, command=cmd), default=str, indent=2))
        else:
            bench.flush_fixture_stats(f, 1)
            before = snapshot(f)
            metadata = run('measured', 3)
            bench.flush_fixture_stats(f, 2)
            after = snapshot(f)
        result = audit(f"host={f.state / 's'} user=core3_admin dbname=postgres", metadata)
        with metadata.open() as stream:
            assert result['verified_operations'] == sum(1 for _ in csv.DictReader(stream))
        (out / 'audit.json').write_text(json.dumps(result, indent=2) + '\n')
        if args.native:
            return
        for name, old, new, keys in zip(('sql', 'functions', 'wal'), before, after,
                                       (('queryid', 'toplevel', 'userid'), ('func',), ('backend_type', 'context')),
                                       strict=True):
            delta = [row for row in differences(old, new, keys) if row.get('calls', 1) > 0]
            (out / f'{name}.json').write_text(json.dumps(delta, indent=2) + '\n')


if __name__ == '__main__':
    main()
