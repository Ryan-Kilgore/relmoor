"""Phase 6 profile of the regular extension build on the frozen PG19 fixture."""

from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import dataclass
from hashlib import file_digest
import json
import os
from pathlib import Path
import platform
import sqlite3
import sys
from threading import Barrier
from time import monotonic, perf_counter_ns, sleep

# The supported invocation uses -I, which deliberately excludes local imports.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'tests'))
import fixture


WARMUP = 16
MEASURED = 128
COMMIT_PROBE = 16
LOCK_PROBE = 8
RECOVERY_PER_STATE = 8
REPLAY = 32
WORKERS = ('work_a', 'work_b')
GRAPH = 'phase6-profile'
PAYLOAD = {'workload': GRAPH}
CAPABILITIES = dict(fenced=True, idempotent=True, readback=True, quiescence=True,
                    cancellation=True, attribution=True)
QUEUED_SQL = ('claim', 'dispatch', 'settle')
RECIPIENT = ('offer', 'deliver', 'fence', 'join')
MEMORY_SQL = '''SELECT pg_backend_pid(), count(*) AS contexts,
       sum(total_bytes) AS allocated_bytes, sum(free_bytes) AS free_bytes,
       sum(used_bytes) AS used_bytes, sum(total_nblocks) AS total_nblocks,
       sum(free_chunks) AS free_chunks
FROM pg_catalog.pg_backend_memory_contexts'''
WAL_SQL = '''SELECT (SELECT row_to_json(w) FROM pg_catalog.pg_stat_wal AS w),
       (SELECT json_agg(i ORDER BY i.backend_type, i.context)
        FROM (SELECT backend_type, context, writes, write_bytes, write_time,
                     fsyncs, fsync_time, stats_reset
              FROM pg_catalog.pg_stat_io WHERE object = 'wal') AS i)'''


@dataclass(frozen=True)
class Ready:
    run: int
    operation: int
    at_ns: int


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def ms(ns):
    return ns / 1_000_000


def distribution(samples):
    ordered = sorted(samples)
    n = len(ordered)
    return {'count': n, **{f'p{p}_ms': ms(ordered[(p * n + 99) // 100 - 1])
                           for p in (50, 95, 99)}}


def timed(samples, stage, request, *args, **kwargs):
    start = perf_counter_ns()
    out = request(*args, **kwargs)
    samples[stage].append(perf_counter_ns() - start)
    return out


def populate(f, count):
    ready = []
    for _ in range(count):
        run = f.call('ctl', 'admit', name=GRAPH, input={}, budget=0)['run']
        operation = f.call('ctl', 'step', run=run, command='send')['operation']
        ready.append(Ready(run, operation, perf_counter_ns()))
    return ready


def queue_wave(f, workers, samples, method, args):
    jobs = []
    for worker, fields in zip(workers, args, strict=True):
        job = f'{method}:{worker}'
        start = perf_counter_ns()
        f.request('queue', job=job, session=worker, method=method, args=fields)
        jobs.append((job, start))
    results = []
    for job, start in jobs:
        result = f.request('collect', job=job)
        end = perf_counter_ns()
        samples[method].append(end - start)
        results.append((result, start, end))
    return results


def check_claim(claim, worker, operation):
    require(claim is not None and claim['worker'] == worker and claim['operation'] == operation,
            f'{worker} did not claim operation {operation}: {claim!r}')


def token(claim):
    return dict(operation=claim['operation'], generation=claim['generation'])


def record_joined(f, samples, sent):
    def external(op, **args):
        return timed(samples, op, f.recipient, op, **args)

    require(external('offer', dispatch=sent, capabilities=CAPABILITIES)['pending'],
            'recipient did not enqueue offer')
    applied = external('deliver', attempt=sent['attempt'])['evidence']
    require(applied['kind'] == 'applied' and applied['firstAttempt'] == sent['attempt'],
            f'expected one first application: {applied!r}')
    identity = dict(recipient=sent['recipient'], key=sent['key'])
    require(external('fence', generation=sent['generation'] + 1, **identity)['installed'],
            'recipient fence was not installed')
    joined = external('join', generation=sent['generation'], **identity)['evidence']
    require(joined and joined['kind'] == 'joinedCommitted' and joined['drained'],
            f'recipient did not establish quiescence: {joined!r}')
    evidence = timed(samples, 'record_evidence', f.call, 'receipt', 'record_evidence',
                     operation=sent['operation'], attempt=sent['attempt'], evidence=joined)
    return dict(**token(sent), attempt=sent['attempt'], evidence=evidence['evidence'])


def drain(f, workers, ready):
    samples = defaultdict(list)
    start = perf_counter_ns()
    for offset in range(0, len(ready), len(workers)):
        batch = ready[offset:offset + len(workers)]
        sessions = workers[:len(batch)]
        claims = queue_wave(f, sessions, samples, 'claim',
                            [dict(operation=item.operation) for item in batch])
        for item, worker, (claim, started, ended) in zip(batch, sessions, claims, strict=True):
            check_claim(claim, worker, item.operation)
            samples['ready_to_claim_submit'].append(started - item.at_ns)
            samples['ready_to_claim_collect'].append(ended - item.at_ns)
            samples['drain_start_to_claim_submit'].append(started - start)
        tokens = [token(claim) for claim, _, _ in claims]
        sends = queue_wave(f, sessions, samples, 'dispatch', tokens)
        settlements = []
        for expected, (sent, _, _) in zip(tokens, sends, strict=True):
            require(token(sent) == expected and sent['payload'] == PAYLOAD,
                    f'dispatch mismatch: {sent!r}')
            settlements.append(record_joined(f, samples, sent))
        results = queue_wave(f, sessions, samples, 'settle', settlements)
        for expected, (_, submitted, _), (result, _, ended) in zip(
                settlements, claims, results, strict=True):
            require(result == dict(operation=expected['operation'], report='committed',
                                   obligation='discharged', firstAttempt=expected['attempt']),
                    f'settlement did not complete operation: {result!r}')
            samples['claim_submit_to_settle_collect'].append(ended - submitted)
    elapsed = perf_counter_ns() - start
    stages = {}
    for stage, times in samples.items():
        n = len(times)
        db = n if stage in (*QUEUED_SQL, 'record_evidence') else 0
        bridge = 2 * n if stage in QUEUED_SQL else db
        external = n if stage in RECIPIENT else 0
        stages[stage] = dict(**distribution(times), postgres_statement_exchanges=db,
                             driver_request_response_exchanges=bridge,
                             sqlite_recipient_request_response_exchanges=external)
    exchanges = {key: sum(stage[key] for stage in stages.values())
                 for key in ('postgres_statement_exchanges', 'driver_request_response_exchanges',
                             'sqlite_recipient_request_response_exchanges')}
    return dict(completed=len(ready), batch_elapsed_ms=ms(elapsed),
                completed_per_second=len(ready) * 1_000_000_000 / elapsed,
                stages=stages, drain_only_exchanges=exchanges)


def settings(f):
    rows = f.sql('admin', '''SELECT name, current_setting(name) FROM pg_catalog.pg_settings
        WHERE name IN ('server_version', 'fsync', 'synchronous_commit', 'full_page_writes',
                       'wal_sync_method', 'wal_level', 'track_wal_io_timing', 'shared_buffers',
                       'checkpoint_timeout', 'max_wal_size', 'autovacuum', 'listen_addresses',
                       'unix_socket_permissions', 'wal_compression', 'track_io_timing')
        ORDER BY name''')['rows']
    return dict(rows)


def table_config(f):
    rows = f.sql('admin', '''SELECT c.relname, c.relpersistence, to_json(c.reloptions)
        FROM pg_catalog.pg_class AS c JOIN pg_catalog.pg_namespace AS n ON n.oid = c.relnamespace
        WHERE n.nspname = 'harness' AND c.relkind = 'r' ORDER BY c.relname''')['rows']
    require(bool(rows) and all(persistence == 'p' for _, persistence, _ in rows),
            f'expected persistent harness tables: {rows!r}')
    return [dict(table=name, persistence='permanent', reloptions=json.loads(options) if options else None)
            for name, _, options in rows]


def enable_instrumentation(f, workers):
    f.sql('admin', 'ALTER SYSTEM SET track_wal_io_timing = on')
    require(f.sql('admin', 'SELECT pg_catalog.pg_reload_conf()')['rows'] == [['t']],
            'could not reload fixture PostgreSQL settings')
    deadline = monotonic() + 5
    sessions = ('admin', 'ctl', 'receipt', *workers)
    while not all(f.sql(session, 'SHOW track_wal_io_timing')['rows'] == [['on']]
                  for session in sessions):
        require(monotonic() < deadline, 'track_wal_io_timing did not become active on all sessions')
        sleep(0.001)
    roles = ', '.join(workers)
    f.sql('admin', f'GRANT SELECT ON pg_catalog.pg_backend_memory_contexts TO {roles}')
    f.sql('admin', f'GRANT EXECUTE ON FUNCTION pg_catalog.pg_get_backend_memory_contexts() TO {roles}')
    f.sql('admin', 'GRANT EXECUTE ON FUNCTION pg_catalog.pg_stat_force_next_flush() TO '
          + ', '.join(sessions[1:]))
    f.sql('admin', "SET stats_fetch_consistency = 'snapshot'")


def memory(f, workers):
    report = {}
    for worker in workers:
        result = f.sql(worker, MEMORY_SQL)
        row, = result['rows']
        pid = int(row[0])
        require(pid == f.pids[worker], f'memory queried in wrong backend: {pid}')
        report[worker] = {'pid': pid, **dict(zip(result['columns'][1:], map(int, row[1:]), strict=True))}
    return report


def wal(f, writers):
    # Make each participating backend publish pending counters before the observer reads them.
    for writer in writers:
        f.sql(writer, 'SELECT pg_catalog.pg_stat_force_next_flush()')
    (record, io), = f.sql('admin', WAL_SQL)['rows']
    return dict(cluster_wal=json.loads(record), wal_io=json.loads(io))


def deltas(before, after, names):
    require(before['stats_reset'] == after['stats_reset'], 'PostgreSQL stats reset within the sample')
    out = {}
    for name in names:
        a, b = before[name], after[name]
        require((a is None) == (b is None), f'counter support changed: {name}')
        require(a is None or b >= a, f'non-monotone PostgreSQL cumulative counter: {name}')
        out[name] = None if a is None else b - a
    return out


def wal_report(before, after):
    records = deltas(before['cluster_wal'], after['cluster_wal'],
                     ('wal_records', 'wal_fpi', 'wal_bytes', 'wal_fpi_bytes', 'wal_buffers_full'))
    require(records['wal_bytes'] > 0, f'measured drain did not report WAL bytes: {records!r}')
    rows = []
    for a, b in zip(before['wal_io'], after['wal_io'], strict=True):
        key = {column: a[column] for column in ('backend_type', 'context')}
        require(all(b[column] == value for column, value in key.items()), 'WAL IO rows changed')
        rows.append(dict(**key, **deltas(a, b, ('writes', 'write_bytes', 'write_time', 'fsyncs', 'fsync_time'))))
    require(sum(row['writes'] or 0 for row in rows) > 0, 'measured drain did not report WAL writes')
    return dict(before=before, after=after, cluster_wal_delta=records, wal_io_delta=rows)


def recipient_delta(before, after):
    require(before['pending'] == after['pending'] == [], 'unexpected pending recipient offers')
    return dict(outbound_calls=after['calls'] - before['calls'],
                physical_effects=len(after['effects']) - len(before['effects']))


def replay(f, ready):
    runs = [item.run for item in ready[:REPLAY]]
    expected = [{key: output[key] for key in ('run', 'revision', 'observations', 'value')}
                for output in (f.call('ctl', 'view_run', run=run) for run in runs)]
    require(all(len(item['observations']) == 1 for item in expected), 'incomplete histories for replay')
    before = f.recipient('inspect')
    samples = defaultdict(list)
    start = perf_counter_ns()
    for run, value in zip(runs, expected, strict=True):
        result = timed(samples, 'replay', f.call, 'audit', 'replay', run=run)
        require(result == value, f'run {run} replay diverged from recorded state')
    elapsed = perf_counter_ns() - start
    after = f.recipient('inspect')
    require(before == after, 'replay produced recipient activity')
    return dict(histories=len(runs), batch_elapsed_ms=ms(elapsed), latency=distribution(samples['replay']),
                postgres_statement_exchanges=len(runs), control_view_exchanges=len(runs),
                simulator_inspections=2, recipient_calls_before=before['calls'],
                recipient_calls_after=after['calls'], **recipient_delta(before, after))


def inspect(f, ready):
    return [f.call('audit', 'inspect', run=item.run) for item in ready]


def recovery(f, workers):
    ready = populate(f, 2 * RECOVERY_PER_STATE)
    queued, claimed = ready[:RECOVERY_PER_STATE], ready[RECOVERY_PER_STATE:]
    prior_claims = []
    for index, item in enumerate(claimed):
        worker = workers[index % len(workers)]
        claim = f.call(worker, 'claim', operation=item.operation)
        check_claim(claim, worker, item.operation)
        prior_claims.append(claim)
    before = inspect(f, ready)
    require([view['operations'][0]['status'] for view in before] ==
            ['queued'] * len(queued) + ['claimed'] * len(claimed), 'incorrect pre-restart workload')
    recipient_before = f.recipient('inspect')
    start = perf_counter_ns()
    f.restart()
    restarted = perf_counter_ns()
    require(inspect(f, ready) == before, 'durable queue/history changed during restart')
    verified = perf_counter_ns()
    require(f.recipient('inspect') == recipient_before, 'restart touched the independent recipient')
    for claim in prior_claims:
        revoked = f.call('ctl', 'revoke', operation=claim['operation'])
        require(revoked == dict(operation=claim['operation'], generation=claim['generation'] + 1),
                f'failed to revoke pre-crash claimed work: {claim!r}')
    revoked_at = perf_counter_ns()
    result = drain(f, workers, ready)
    drained_at = perf_counter_ns()
    after = inspect(f, ready)
    require(all(view['operations'][0]['status'] == 'settled' for view in after),
            'recovery left an unsettled operation')
    for view, claim in zip(after[len(queued):], prior_claims, strict=True):
        require(view['operations'][0]['generation'] == claim['generation'] + 1,
                'recovery did not reclaim with the new generation')
    external = recipient_delta(recipient_before, f.recipient('inspect'))
    require(external == dict(outbound_calls=4 * len(ready), physical_effects=len(ready)),
            f'unexpected recovered recipient traffic: {external!r}')
    return dict(pre_crash_queue_states=dict(queued=len(queued), claimed=len(claimed)),
                immediate_stop_start_reconnect_ms=ms(restarted - start),
                verify_persisted_state_ms=ms(verified - restarted),
                verify_persisted_state_sql_exchanges=len(ready),
                recipient_check_and_revoke_ms=ms(revoked_at - verified),
                revoke_sql_exchanges=len(prior_claims),
                restart_to_drain_complete_ms=ms(drained_at - start),
                final_check_sql_exchanges=len(ready), drain=result, **external)


def commit_probe(f, workers):
    # The frozen driver has only synchronous COMMIT. Separate channels allow the
    # backend exchanges to overlap without extending the frozen driver protocol.
    ready = populate(f, COMMIT_PROBE)
    with ExitStack() as stack:
        channels = []
        for worker in workers:
            channel = fixture.Channel(*fixture.PYTHON, fixture.TESTS / 'driver.py',
                                      '--libpq', f.libpq, '--socket', f.socket, '--port', str(f.port), env=f.env)
            stack.callback(channel.close)
            channel.request('connect', session=worker, role=worker)
            channels.append(channel)
        executor = stack.enter_context(ThreadPoolExecutor(max_workers=len(workers)))
        samples, waves = [], []
        for offset in range(0, COMMIT_PROBE, len(workers)):
            batch = ready[offset:offset + len(workers)]
            for worker, channel, item in zip(workers, channels, batch, strict=True):
                require(channel.request('begin', session=worker)['tag'] == 'BEGIN', 'BEGIN failed')
                claim = channel.request('call', session=worker, method='claim',
                                        args={'operation': item.operation})
                check_claim(claim, worker, item.operation)
            barrier = Barrier(len(workers), timeout=5)

            def commit(worker, channel):
                barrier.wait()
                start = perf_counter_ns()
                result = channel.request('commit', session=worker)
                end = perf_counter_ns()
                require(result['tag'] == 'COMMIT', f'{worker} COMMIT did not succeed')
                return start, end

            pending = [executor.submit(commit, worker, channel) for worker, channel in zip(workers, channels)]
            results = [future.result() for future in pending]
            samples.extend(end - start for start, end in results)
            waves.append(max(end for _, end in results) - min(start for start, _ in results))
    require(all(view['operations'][0]['status'] == 'claimed' for view in inspect(f, ready)),
            'COMMIT probe claims were not durable')
    elapsed = sum(waves)
    return dict(transactions=len(ready), commit_only=distribution(samples), commit_wave_span=distribution(waves),
                total_commit_wave_span_ms=ms(elapsed), commits_per_second_in_wave_spans=len(ready) * 1e9 / elapsed,
                commit_sql_exchanges=len(ready), begin_sql_exchanges_excluded=len(ready),
                claim_sql_exchanges_excluded=len(ready), check_sql_exchanges_excluded=len(ready))


def lock_probe(f):
    # Claim uses SKIP LOCKED. Hold a dispatch row lock instead, then confirm
    # that a legitimate same-operation revoke is waiting on that exact backend.
    ready = populate(f, LOCK_PROBE)
    waiter, holder = f.pids['ctl'], f.pids['work_a']
    waiting = f'''SELECT a.wait_event, l.locktype,
           ((extract(epoch FROM clock_timestamp() - l.waitstart)) * 1000)::double precision
    FROM pg_catalog.pg_locks AS l JOIN pg_catalog.pg_stat_activity AS a USING (pid)
    WHERE l.pid = {waiter} AND NOT l.granted AND l.waitstart IS NOT NULL
      AND a.wait_event_type = 'Lock' AND {holder} = ANY (pg_catalog.pg_blocking_pids(l.pid))'''
    samples, barrier_ns, events = defaultdict(list), [], Counter()
    polls = 0
    for item in ready:
        claim = f.call('work_a', 'claim', operation=item.operation)
        check_claim(claim, 'work_a', item.operation)
        require(f.request('begin', session='work_a')['tag'] == 'BEGIN', 'lock holder BEGIN failed')
        sent = f.call('work_a', 'dispatch', **token(claim))
        require(token(sent) == token(claim), 'lock holder did not dispatch expected operation')
        start = perf_counter_ns()
        f.request('queue', job='blocked-revoke', session='ctl', method='revoke',
                  args={'operation': item.operation})
        deadline = monotonic() + 5
        while True:
            rows = f.sql('admin', waiting)['rows']
            polls += 1
            if rows:
                (event, locktype, elapsed), = rows
                require(float(elapsed) >= 0, f'invalid lock wait age: {elapsed}')
                events[(event, locktype)] += 1
                barrier_ns.append(round(float(elapsed) * 1_000_000))
                break
            require(monotonic() < deadline, 'no lock wait on the expected holder backend')
            sleep(0.001)
        releasing = perf_counter_ns()
        result = timed(samples, 'holder_commit', f.request, 'commit', session='work_a')
        require(result['tag'] == 'COMMIT', 'lock holder COMMIT failed')
        revoked = f.request('collect', job='blocked-revoke')
        ended = perf_counter_ns()
        require(revoked == dict(operation=item.operation, generation=claim['generation'] + 1),
                f'contender did not revoke the addressed operation after release: {revoked!r}')
        samples['contender_wall'].append(ended - start)
        samples['holder_commit_submit_to_collect'].append(ended - releasing)
    return dict(contests=len(ready), observed_wait_events=[dict(wait_event=e, locktype=l, count=n)
                                                            for (e, l), n in sorted(events.items())],
                sampled_wait_age_at_barrier=distribution(barrier_ns),
                **{stage: distribution(times) for stage, times in samples.items()},
                postgres_statement_exchanges={'claim': len(ready), 'begin': len(ready),
                    'dispatch': len(ready), 'revoke': len(ready), 'commit': len(ready), 'observer_poll': polls},
                driver_exchanges_for_revoke=2 * len(ready))


def profile(workers):
    with fixture.Fixture() as f:
        enable_instrumentation(f, workers)
        config = settings(f)
        require(all(config[key] == 'on' for key in ('fsync', 'synchronous_commit', 'track_wal_io_timing')),
                f'expected durable, timed WAL writes: {config!r}')
        tables = table_config(f)
        definition = {'start': 'start', 'edges': [{
            'from': 'start', 'command': 'send', 'to': 'waiting', 'kind': 'effect',
            'recipient': 'sim', 'payload': PAYLOAD, 'capabilities': CAPABILITIES,
        }]}
        revision = f.call('ctl', 'publish', name=GRAPH, definition=definition)['revision']
        drain(f, workers, populate(f, WARMUP))
        ready = populate(f, MEASURED)
        before_recipient = f.recipient('inspect')
        writers = ('admin', 'ctl', 'receipt', *workers)
        before_memory = memory(f, workers)
        before_wal = wal(f, writers)
        measured = drain(f, workers, ready)
        after_wal = wal(f, writers)
        after_memory = memory(f, workers)
        external = recipient_delta(before_recipient, f.recipient('inspect'))
        require(external == dict(outbound_calls=4 * MEASURED, physical_effects=MEASURED),
                f'measured drain did not independently apply all effects: {external!r}')
        with (f.control / 'harness--1.0.sql').open('rb') as install:
            sql_digest = file_digest(install, 'sha256').hexdigest()
        return dict(workers=list(workers), definition_revision=revision,
                    postgres_settings=config, harness_tables=tables, installed_extension_sha256=f.binary_digest(),
                    installed_sql_sha256=sql_digest,
                    populated_measured_runs=MEASURED, measured_population_sql_exchanges=2 * MEASURED,
                    measured=dict(**measured, **external), wal=wal_report(before_wal, after_wal),
                    memory=dict(before=before_memory, after=after_memory, delta={
                        worker: {key: after_memory[worker][key] - value
                                 for key, value in before_memory[worker].items() if key != 'pid'}
                        for worker in workers}),
                    replay=replay(f, ready), recovery=recovery(f, workers),
                    commit_probe=commit_probe(f, workers), lock_probe=lock_probe(f))


def main():
    build = fixture.ROOT / 'build'
    for name in ('CMakeCache.txt', 'cmake_install.cmake', 'harness.so', 'harness--1.0.sql'):
        require((build / name).is_file(), f'expected regular CMake build artifact: build/{name}')
    cache = (build / 'CMakeCache.txt').read_text()
    build_type, = [line.split('=', 1)[1] for line in cache.splitlines()
                   if line.startswith('CMAKE_BUILD_TYPE:')]
    with (build / 'harness.so').open('rb') as artifact:
        sha256 = file_digest(artifact, 'sha256').hexdigest()
    with (build / 'harness--1.0.sql').open('rb') as install:
        sql_sha256 = file_digest(install, 'sha256').hexdigest()
    profiles = [profile(WORKERS[:n]) for n in (1, 2)]
    require(all(run['installed_extension_sha256'] == sha256 for run in profiles),
            'staged fixture module differs from the regular build')
    require(all(run['installed_sql_sha256'] == sql_sha256 for run in profiles),
            'staged fixture install SQL differs from the regular build')
    report = dict(
        schema='harness-phase6-profile/v1',
        environment=dict(platform=platform.platform(), processor=platform.machine(),
                         affinity_logical_cpus=len(os.sched_getaffinity(0)), python=platform.python_version(),
                         sqlite=sqlite3.sqlite_version, cmake_build_type=build_type,
                         extension_sha256=sha256, extension_sql_sha256=sql_sha256,
                         data_location='checkout-local .local/t',
                         sqlite_recipient_synchronous='FULL',
                         transport='PostgreSQL Unix socket; Python JSONL pipes for driver and SQLite recipient'),
        workload=dict(warmup_runs=WARMUP, measured_runs=MEASURED, explicit_commit_runs=COMMIT_PROBE,
                      lock_contests=LOCK_PROBE, recovery_queued_runs=RECOVERY_PER_STATE,
                      recovery_claimed_runs=RECOVERY_PER_STATE, replay_histories=REPLAY),
        methodology=dict(
            order='Fresh fixture per worker count; warmup, populate, drain, replay, restart/recover, COMMIT, lock.',
            flow='Independent addressed effects in waves of worker width. Submit all per-stage SQL before collecting in order. Claim/dispatch/settle are autocommit. SQLite offer/deliver/fence/join and receipt ingestion are serialized between dispatch and settle. A completion is a committed, discharged settlement, not a finished graph.',
            latency='Client perf_counter_ns; nearest-rank p50/p95/p99 in ms. Queue-to-collect stage timing includes driver and collection ordering; synchronous stages span request through response. Batch wall excludes setup, WAL/memory probes, and simulator inspections.',
            scheduling='Readiness timestamp is the client acknowledgment of the committed enqueue (step). Ready-to-submit includes remaining prepopulation, pre-drain probes and earlier waves. Drain-start-to-submit isolates in-drain scheduling; ready-to-collect also includes claim request and response.',
            exchanges='Completed stage operations imply one SQL/libpq statement exchange each; queue and collect are two JSONL driver exchanges, not two SQL exchanges. SQLite exchanges are separate. Main drain totals exclude the fixed population, warmup and instrumentation; no wire-packet count is inferred.',
            wal='Stats forced from participating backends before each snapshot. pg_stat_wal and pg_stat_io WAL are cluster-wide and may include background activity. IO time fields are milliseconds. Null denotes a counter unsupported by that backend/context, not zero.',
            memory='Own-backend pg_backend_memory_contexts aggregates sampled after population and after drain on the same worker sessions. Counts are live contexts/allocator blocks/free chunks, not total allocation calls; the sampling query contributes to its own snapshot.',
            commit='COMMIT only on separate frozen-driver connections, released by a thread barrier per wave. BEGIN and writing claim precede each timed commit. Output includes observed commit-wave spans, not transaction throughput.',
            locks='Hold dispatch open, then wait for the revoke waiter to name the exact holder in pg_blocking_pids. Sample PostgreSQL waitstart age before release (lower bound), plus client contention round trip and release-to-collect wall; this is not a baseline lock tax.',
            recovery='Immediate PostgreSQL stop/start/reconnect; exact persisted snapshots compared, followed by explicit local revoke/reclaim of claimed work and settlement of all crash inputs. Recipient process/SQLite is not restarted.',
            replay='First fixed slice of completed histories read through the auditor against recorded public state. Validate unchanged actual outbound calls/effects in the independent recipient.'),
        profiles=profiles)
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))


if __name__ == '__main__':
    main()
