"""Isolated warm signed-tool baseline and a separate correlated profile."""
from collections import defaultdict
from contextlib import contextmanager
import csv
import json
import os
from pathlib import Path
import sys
import subprocess
import tempfile
import time

sys.path.append(str(Path(__file__).resolve().parents[1] / 'harness'))

from bench_orchestrator import binary_sha256, dump, epoch_frequency_checks, latency_summary, process_stop
from bench_telemetry import Telemetry
from bench_tool_audit import audit
from fixture_provider_stage_trace import TOOL_ADMISSION, TOOL_CHUNK, TOOL_SETTLEMENT, init, load
from runtime_v2 import PG, fixture


EPOCHS = 5
WARM_SECONDS = 10
CHUNK_BYTES = 16 * 1024


@contextmanager
def fixture_environment(worker, directory, profile):
    previous = os.environ.copy()
    try:
        for name in ('LD_PRELOAD', 'RELMOOR_FIXTURE_STAGE_TRACE', 'RELMOOR_BENCH_TOOL_PROVIDER_TRACE'):
            os.environ.pop(name, None)
        os.environ['RELMOOR_SPLIT_WORKERS'] = str(int(worker == 'split'))
        if profile:
            trace = directory / 'server.trace'
            init(trace)
            os.environ['RELMOOR_FIXTURE_STAGE_TRACE'] = str(trace)
            os.environ['RELMOOR_BENCH_TOOL_PROVIDER_TRACE'] = str(directory / 'provider.csv')
        yield
    finally:
        os.environ.clear()
        os.environ.update(previous)


def summarize(values):
    result = latency_summary(values)
    if len(values) < 1000:
        result.pop('p99_9', None)
    return result


def timing_summary(path, seconds, audited):
    warm = drain = None
    epochs = [defaultdict(list) for _ in range(EPOCHS)]
    with path.open(newline='') as stream:
        for row in csv.DictReader(stream):
            kind, value = row['kind'], int(row['value'])
            if kind == 'warm_completions':
                warm = value
            elif kind == 'drain_completions':
                drain = value
            else:
                epoch = int(row['epoch'])
                if not 0 <= epoch < EPOCHS:
                    raise ValueError('invalid native epoch')
                epochs[epoch][kind].append(value)
    result = []
    for epoch in epochs:
        if epoch['epoch_seconds'] != [seconds] or not all(
                len(epoch[field]) == 1 and epoch[field][0] > 0 for field in ('completions', 'bytes', 'events')):
            raise ValueError('missing or empty native timing epoch')
        latencies = {kind: summarize(epoch[kind]) for kind in ('turn_ns', 'dispatch_ns', 'settlement_ns')}
        counts = {v['n'] for v in latencies.values()}
        if len(counts) != 1 or not (0 < min(counts) <= epoch['completions'][0]):
            raise ValueError('inconsistent measured tool-turn samples')
        result.append({'completions': epoch['completions'][0], 'bytes': epoch['bytes'][0],
                       'events': epoch['events'][0], 'turns_per_second': epoch['completions'][0] / seconds,
                       'latencies': latencies})
    if not warm or drain is None or warm + drain + sum(e['completions'] for e in result) != audited:
        raise ValueError('signed audit count does not match warm, measured and drained turns')
    return {'warm_completions': warm, 'drain_completions': drain, 'epochs': result}


def csv_rows(path):
    with path.open(newline='') as stream:
        return list(csv.DictReader(stream))


def correlate(directory, chunks):
    trace, reserved, overflow, unpublished = load(directory / 'server.trace')
    if overflow or unpublished:
        raise ValueError(f'incomplete server trace: {reserved=}, {overflow=}, {unpublished=}')
    server = defaultdict(list)
    for mark in trace:
        if mark.kind in (TOOL_ADMISSION, TOOL_CHUNK, TOOL_SETTLEMENT):
            server[mark.execution, mark.kind].append(mark)
    provider = {}
    for row in csv_rows(directory / 'provider.csv'):
        key = (int(row['turn']), int(row['continuation']))
        if key in provider:
            raise ValueError(f'duplicate provider phase {key}')
        provider[key] = int(row['request_read_ns']), int(row['terminal_send_start_ns'])
    ledger = {(int(r['execution_id']), int(r['operation_id'])) for r in csv_rows(directory / 'signed.csv')}
    client_rows = csv_rows(directory / 'client.csv')
    if len(client_rows) != len(ledger) or len(provider) != 2 * len(ledger):
        raise ValueError('client/provider trace count does not match audited ledger')
    correlated = []
    epochs = [defaultdict(list) for _ in range(EPOCHS)]
    for raw in client_rows:
        epoch = None if raw['epoch'] == '-' else int(raw['epoch'])
        c = {k: int(v) for k, v in raw.items() if k != 'epoch'}
        turn, execution, operation = c['turn'], c['execution'], c['operation']
        ledger.remove((execution, operation))
        initial, initial_send = provider.pop((turn, 0))
        continuation, continuation_send = provider.pop((turn, 1))
        admission, = server.pop((execution, TOOL_ADMISSION))
        settlement, = server.pop((execution, TOOL_SETTLEMENT))
        writes = server.pop((execution, TOOL_CHUNK))
        if (len(writes) != chunks or [r.key for r in writes] != list(range(1, chunks + 1)) or
                any(r.bytes != CHUNK_BYTES for r in writes) or
                any(r.tag != operation or r.pid != admission.pid for r in [*writes, settlement])):
            raise ValueError(f'bad ingest or settlement addresses for execution {execution}')
        last = writes[-1]
        fused = (last.start, last.end) == (settlement.start, settlement.end)
        chunk_boundary = settlement.start if fused else last.end
        if not (c['start_ns'] <= admission.start <= admission.end <= initial <= initial_send <= c['dispatch_ns'] <=
                c['read_hashed_ns'] <= c['first_chunk_ns'] <= c['last_chunk_ns'] <= last.start <= chunk_boundary <=
                settlement.start <= settlement.end <= continuation <= c['continuation_ns'] <= c['terminal_ns'] <= c['finished_ns'] and
                c['first_chunk_ns'] <= writes[0].start and all(
                    left.end <= right.start or (left.start, left.end) == (right.start, right.end)
                    for left, right in zip(writes, writes[1:])) and
                admission.end <= c['admitted_ns'] <= c['finished_ns'] and
                writes[-1].end <= c['last_replayed_ns'] <= c['continuation_ns'] and
                c['last_chunk_ns'] <= c['submitted_ns'] <= settlement.start and
                settlement.end <= c['settled_ns'] <= c['finished_ns'] and
                continuation <= continuation_send <= c['terminal_ns']):
            raise ValueError(f'noncausal tool trace for execution {execution}: {c}, {admission=}, {initial=}, '
                             f'{initial_send=}, {writes=}, {settlement=}, {continuation=}, {continuation_send=}')
        stages = {
            'prompt_to_admission_start': admission.start - c['start_ns'],
            'admission_sql_call': admission.end - admission.start,
            'admission_return_to_provider_request_read': initial - admission.end,
            'provider_request_read_to_terminal_send': initial_send - initial,
            'provider_terminal_send_to_client_grant': c['dispatch_ns'] - initial_send,
            'grant_to_client_read_and_hash': c['read_hashed_ns'] - c['dispatch_ns'],
            'client_read_and_hash_to_chunk_boundary': chunk_boundary - c['read_hashed_ns'],
            'chunk_boundary_to_settlement_start': settlement.start - chunk_boundary,
            'settlement_only_sql_call': 0 if fused else settlement.end - settlement.start,
            'final_chunk_and_settlement_sql_call': settlement.end - settlement.start if fused else 0,
            'settlement_return_to_continuation_request_read': continuation - settlement.end,
            'continuation_request_read_to_durable_final': c['continuation_ns'] - continuation,
            'durable_final_to_client_finished': c['finished_ns'] - c['continuation_ns'],
        }
        wall = c['finished_ns'] - c['start_ns']
        if sum(stages.values()) != wall:
            raise ValueError(f'timeline did not partition turn {turn}')
        observations = {
            'turn': wall, 'prompt_to_grant': c['dispatch_ns'] - c['start_ns'],
            'prompt_to_admitted_reply': c['admitted_ns'] - c['start_ns'],
            'chunk_sql_calls_total': sum(end - start for start, end in {(r.start, r.end) for r in writes}),
            'first_chunk_enqueue_to_last_chunk_replayed': c['last_replayed_ns'] - c['first_chunk_ns'],
            'completion_enqueue_to_settlement_ack': c['settled_ns'] - c['submitted_ns'],
        }
        if epoch is not None:
            if not 0 <= epoch < EPOCHS:
                raise ValueError('invalid profile epoch')
            for name, value in (stages | observations).items():
                epochs[epoch][name].append(value)
        correlated.append({'epoch': epoch, 'client': c, 'db_pid': admission.pid,
                           'admission_sql_ns': [admission.start, admission.end],
                           'chunk_sql_ns': [[r.start, r.end] for r in writes],
                           'settlement_sql_ns': [settlement.start, settlement.end],
                           'initial_provider_ns': [initial, initial_send],
                           'continuation_provider_ns': [continuation, continuation_send],
                           'wall_segments_ns': stages, 'overlapping_observations_ns': observations})
    if server or provider or ledger:
        raise ValueError('uncorrelated server, provider or ledger records')
    if any(not e for e in epochs):
        raise ValueError('an instrumented epoch has no correlated turns')
    dump(directory / 'correlated-turns.json', correlated)
    return {'correlated_turns_including_warmup_and_drain': len(correlated),
            'epochs': [{name: summarize(values) for name, values in e.items()} for e in epochs],
            'note': 'Wall segments partition each turn between observed timestamps. They do not isolate CPU, fsync, '
                    'transport, or queueing inside a span; overlapping observations and group percentiles are not additive.'}


def run_case(directory, build, provider, tool, chunks, worker, sync, seconds, profile, pg_cpus, client_cpus,
             dynamic_shm, factory, sessions=1, before_timing=None, after_timing=None, open_fixture=None):
    directory.mkdir()
    print(f'{directory.name}: {chunks * 16} KiB, {worker}, synchronous_commit={sync}, {EPOCHS}×{seconds}s', flush=True)
    open_fixture = open_fixture or fixture
    factory_class = factory(provider, pg_cpus, client_cpus, 0, 0, 0, sync, dynamic_shm, chunks=chunks)
    with fixture_environment(worker, directory, profile), open_fixture(build, cluster_type=factory_class, evidence=True) as f:
        if f.psql('SHOW synchronous_commit') != sync or f.psql('SHOW fsync') != 'on':
            raise RuntimeError('unexpected PostgreSQL durability settings')
        roles = f.process_roles(worker == 'split')
        pids = sorted(r['pid'] for r in roles)
        dump(directory / 'process-roles.json', {'observed_before_workload': roles})
        dsn = f"host={f.state / 's'} port=5432 user=core3_admin dbname=postgres"
        metadata = directory / 'signed.csv'
        output = directory / 'timing.csv'
        command = [str(tool), 'localhost', f.port, str(f.private / 'ca.crt'),
                   str(f.private / 'pairing.key'), 'runtime-test', str(sessions), str(WARM_SECONDS), str(seconds),
                   str(EPOCHS), str(chunks), str(f.evidence_key), str(metadata)]
        if profile:
            command.extend(['--profile-csv', str(directory / 'client.csv')])
        with Telemetry(pids, dsn) as telemetry, output.open('w') as out, (directory / 'client.stderr').open('w') as err:
            before = telemetry.snapshot()
            telemetry.sample()
            affinity = os.sched_getaffinity(0)
            try:
                os.sched_setaffinity(0, client_cpus)
                env = dict(os.environ)
                if before_timing:
                    env['RELMOOR_BENCH_WARM_BARRIER'] = '1'
                child = subprocess.Popen(command, stdout=out, stderr=err, env=env,
                                         stdin=subprocess.PIPE if before_timing else None)
            finally:
                os.sched_setaffinity(0, affinity)
            try:
                deadline = time.monotonic() + WARM_SECONDS + EPOCHS * seconds + 70
                released = not before_timing
                while time.monotonic() < deadline:
                    if not released and 'WARM DRAINED' in (directory / 'client.stderr').read_text():
                        before_timing(f)
                        telemetry.sample()
                        child.stdin.write(b'\n')
                        child.stdin.close()
                        released = True
                    try:
                        code = child.wait(timeout=1)
                        break
                    except subprocess.TimeoutExpired:
                        telemetry.sample()
                else:
                    raise RuntimeError("signed tool probe timed out")
            except BaseException:
                process_stop(child)
                raise
            if code:
                raise RuntimeError(f"tool probe failed ({code}); see {directory / 'client.stderr'}")
            telemetry.sample()
            if after_timing:
                after_timing(f)
            after = telemetry.snapshot()
            thermal = epoch_frequency_checks(output, telemetry.samples, EPOCHS, pg_cpus | client_cpus, pg_cpus)
            dump(directory / 'telemetry.json', {'before': before, 'after': after, 'delta': telemetry.delta(before, after),
                                                'samples': telemetry.samples, 'epoch_frequency_checks': thermal})
        checked = audit(dsn, metadata)
        dump(directory / 'audit.json', checked)
        if any(int(r['chunk_count']) != chunks or int(r['chunk_bytes']) != chunks * CHUNK_BYTES for r in csv_rows(metadata)):
            raise ValueError('signed bytes do not match the requested workload size')
    result = timing_summary(output, seconds, checked['verified_operations'])
    for epoch, check in zip(result['epochs'], thermal, strict=True):
        epoch['frequency_valid'] = check['valid']
    result.update({'wire': 'harness', 'ledger_synchronous_commit': 'on',
                   'audited': checked['verified_operations'], 'chunks': chunks, 'tool_bytes': chunks * CHUNK_BYTES,
                   'workers': worker, 'synchronous_commit': sync, 'epoch_seconds': seconds,
                   'warm_seconds': WARM_SECONDS, 'profiled': profile, 'sessions': sessions})
    if profile:
        result['stages'] = correlate(directory, chunks)
    dump(directory / 'summary.json', result)
    return result


def run(args, capabilities, pg_cpus, client_cpus, factory):
    timing_build, profile_build = (path.resolve(strict=True) for path in (args.build, args.tool_profile_build))
    provider = Path(args.provider).resolve(strict=True) if args.provider else timing_build / 'fixture-provider'
    tool = timing_build / 'bench-tool'
    builds = {'timing': timing_build, 'profile': profile_build}
    for mode, build in builds.items():
        flag = 'ON' if mode == 'profile' else 'OFF'
        if f'RELMOOR_BENCH_STAGE_PROFILE:BOOL={flag}' not in (build / 'CMakeCache.txt').read_text().splitlines():
            raise ValueError(f'{build}: expected RELMOOR_BENCH_STAGE_PROFILE={flag}; rebuild with bench-build.sh')
    for executable in (provider, tool):
        if not os.access(executable, os.X_OK):
            raise ValueError(f'not executable: {executable}')
    args.output_dir.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix='tool-baseline-', dir=args.output_dir)).resolve()
    dump(directory / 'capabilities.json', capabilities)
    dump(directory / 'build.json', {'binaries': {'provider': binary_sha256(provider), 'tool': binary_sha256(tool),
         'postgres': binary_sha256(PG / 'postgres'), **{mode: binary_sha256(build / 'harness.so') for mode, build in builds.items()}},
         'pg_cpus': sorted(pg_cpus), 'client_cpus': sorted(client_cpus)})
    print(f"Tool baseline: {directory} (system perf tier {capabilities['perf']['tier']}; no perf used)", flush=True)
    results = {}
    for worker in ('single', 'split') if args.workers == 'both' else (args.workers,):
        for sync in ('on', 'off') if args.sync == 'both' else (args.sync,):
            for mode in ('profile', 'timing'):
                profile = mode == 'profile'
                # Bound the intrusive pass without changing the offered workload per session.
                seconds = min(args.tool_epoch_seconds, 5) if profile else args.tool_epoch_seconds
                for chunks in (1, 8):
                    name = f'{worker}-sync-{sync}-{chunks * 16}kib-{mode}'
                    results[name] = run_case(directory / name, builds[mode], provider, tool, chunks, worker, sync,
                                             seconds, profile, pg_cpus, client_cpus,
                                             capabilities['shared_memory']['dynamic_shared_memory_type'], factory)
    dump(directory / 'summary.json', {'qualification': 'diagnostic: one warm session; not a saturation or performance claim',
                                      'cases': results})
