#!/usr/bin/env python3
"""Opt-in disposable-fixture benchmark; results are not a full battery."""
import argparse
import csv
import hashlib
from contextlib import ExitStack
from itertools import pairwise
import json
import math
import os
from pathlib import Path
import select
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from urllib.parse import urlsplit
import signal

sys.path.append(str(Path(__file__).resolve().parents[1] / 'harness'))

import bench_discovery
import bench_stats
from bench_telemetry import Postgres, Telemetry

ROOT = Path(__file__).resolve().parents[2]


def dump(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n')

def binary_sha256(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def core_set(value, allowed):
    try:
        result = set(bench_discovery.cpus(value))
    except ValueError as exc:
        raise ValueError(f'invalid CPU list {value!r}: {exc}') from exc
    if not result or not result <= set(allowed):
        raise ValueError(f'CPU list {value!r} must be nonempty and within affinity {allowed}')
    return result


def process_stop(proc):
    if proc.poll() is None:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
    if proc.stdout:
        proc.stdout.close()


def cluster_factory(provider_bin, pg_cpus, client_cpus, frames, size, delay, sync, dynamic_shm,
                    profile=False, chunks=2, history=None):
    class BenchCluster(Cluster):
        def start(self):
            old = os.sched_getaffinity(0)
            try:
                os.sched_setaffinity(0, client_cpus)
                workload = ['mixed', str(frames), str(size), str(delay), str(chunks)] if frames else ['tool', str(chunks)]
                self.provider = subprocess.Popen([str(provider_bin), '1', *workload],
                                                stdout=subprocess.PIPE, text=True)
                if not select.select([self.provider.stdout], [], [], 8)[0]:
                    raise RuntimeError('native provider startup timed out')
                origin = self.provider.stdout.readline().strip()
                if urlsplit(origin).hostname != '127.0.0.1' or not urlsplit(origin).port:
                    raise RuntimeError('native provider did not announce a loopback origin')
                self.env['RELMOOR_PROVIDER_TEST_BASE_URL'] = origin
                os.sched_setaffinity(0, pg_cpus)
                self.state.mkdir(parents=True, exist_ok=True)
                if history is None:
                    wal_options = []
                    if wal_root := os.environ.get('RELMOOR_BENCH_WAL_ROOT'):
                        self.wal = tempfile.mkdtemp(prefix='relmoor-wal-', dir=wal_root)
                        wal_options = ['--waldir', self.wal]
                    subprocess.run([PG / 'initdb', '-D', self.data, '-U', 'core3_admin',
                                    '--auth-local=trust', '--auth-host=reject', '--encoding=UTF8',
                                    '--no-locale', *wal_options], env=self.env, check=True, timeout=90)
                else:
                    from bench_history import clone
                    clone(history, self.data)
                # Read by postgres even when cluster.sh supplies config_file.
                # effective_cache_size is a planner estimate, not an allocation.
                (self.data / 'postgresql.auto.conf').write_text(
                    "shared_buffers = '4GB'\n"
                    "effective_cache_size = '12GB'\n"
                    "maintenance_work_mem = '1GB'\n"
                    "work_mem = '64MB'\n"
                    "max_wal_size = '8GB'\n"
                    "min_wal_size = '2GB'\n"
                    "checkpoint_timeout = '15min'\n"
                    "wal_buffers = '64MB'\n"
                    "track_io_timing = on\n"
                    "track_wal_io_timing = on\n"
                    "shared_memory_type = 'mmap'\n"
                    f"dynamic_shared_memory_type = '{dynamic_shm}'\n"
                    f"track_functions = '{'all' if profile else 'none'}'\n"
                    f"synchronous_commit = '{sync}'\n")
                super().start()
            except BaseException:
                if hasattr(self, 'provider'):
                    process_stop(self.provider)
                raise
            finally:
                os.sched_setaffinity(0, old)

        def stop(self):
            try:
                super().stop()
                if hasattr(self, 'wal'):
                    shutil.rmtree(self.wal)
            finally:
                if hasattr(self, 'provider'):
                    process_stop(self.provider)
    return BenchCluster


def latency_summary(values):
    if not values:
        return {'n': 0}
    ordered = sorted(values)
    mean = statistics.fmean(values)
    deviation = (math.sqrt(math.fsum((value - mean) ** 2 for value in values) / (len(values) - 1))
                 if len(values) > 1 else None)
    return {'n': len(values), 'mean': mean, 'stddev': deviation,
            'cv_percent': deviation * 100 / abs(mean) if deviation is not None and mean else None,
            'min': ordered[0], 'p50': bench_stats.percentile(ordered, .5),
            'p90': bench_stats.percentile(ordered, .9), 'p95': bench_stats.percentile(ordered, .95),
            'p99': bench_stats.percentile(ordered, .99), 'p99_9': bench_stats.percentile(ordered, .999),
            'max': ordered[-1]}


def latency_metrics(latencies, thermal_valid):
    metrics, summaries, unavailable = {}, {}, {}
    for name, groups in latencies.items():
        summaries[name] = [latency_summary(group) for group in groups]
        if any(not group for group in groups):
            unavailable[name] = 'at least one epoch has no samples'
            continue
        for field in ('mean', 'p50', 'p90', 'p95', 'p99', 'p99_9', 'max'):
            epoch_values = [summary[field] for summary in summaries[name]]
            metrics[name + '_' + field] = {'unit': 'ns', 'direction': 'lower',
                'epochs': [{'value': value, 'thermal_valid': thermal_valid[i]} for i, value in enumerate(epoch_values)],
                'epoch_mean_ci95': bench_stats.describe(epoch_values)['mean_ci95']}
    return metrics, summaries, unavailable


def ping_jitter_metrics(groups, thermal_valid):
    """Consume RTT samples after their summaries; adjacent differences stay within each epoch."""
    for i, group in enumerate(groups):
        groups[i] = [abs(second - first) for first, second in pairwise(group)]
    return latency_metrics({'ping_jitter_ns': groups}, thermal_valid)


def parse_csv(path, duration, epochs, thermal_valid, pings=False):
    counts = {name: [None] * epochs for name in ('durable_bytes', 'preview_bytes', 'preview_events', 'events', 'completions')}
    timing = ('durable_final_ns', 'preview_ttft_ns', 'preview_gap_ns', 'preview_jitter_ns')
    if pings:
        counts['ping_censored'] = [None] * epochs
    latencies = {name: [[] for _ in range(epochs)] for name in timing + (('ping_ns',) if pings else ())}
    warm = None
    with path.open(newline='') as stream:
        for row in csv.DictReader(stream):
            kind, value = row['kind'], int(row['value'])
            if kind == 'warm_completions':
                warm = value
            elif kind in counts:
                counts[kind][int(row['epoch'])] = value
            elif kind in latencies:
                latencies[kind][int(row['epoch'])].append(value)
    if not warm or any(any(x is None for x in values) for values in counts.values()):
        raise RuntimeError('probe had no completed warmup or incomplete epoch totals')
    metrics = {}
    for name, values in counts.items():
        metrics[name + '_per_second'] = {'unit': 'bytes/s' if name.endswith('_bytes') else '1/s', 'direction': 'higher',
                                         'epochs': [{'value': x / duration, 'thermal_valid': thermal_valid[i]}
                                                    for i, x in enumerate(values)]}
    latency, summaries, unavailable = latency_metrics(latencies, thermal_valid)
    metrics.update(latency)
    if pings:
        jitter, jitter_summaries, jitter_unavailable = ping_jitter_metrics(latencies['ping_ns'], thermal_valid)
        metrics.update(jitter)
        summaries.update(jitter_summaries)
        unavailable.update(jitter_unavailable)
    return metrics, summaries, unavailable

def _qualification(args, valid):
    if args.mode == 'profile':
        return 'invalid: profiling pass; not a timing run'
    if args.mode == 'full':
        if not valid:
            return 'invalid: host conditions failed'
        return 'valid: full single-arm run (paired comparison requires --compare)'
    return 'invalid: diagnostic subset; full battery and qualified comparison absent'


def epoch_frequency_checks(path, samples, epochs, cpus, pg_cpus=None):
    """Bracket native CLOCK_MONOTONIC epoch boundaries with observer samples.

    Evaluates active-core peak frequency on PostgreSQL CPUs (when provided, so a
    boosted client core cannot mask throttled server cores), requires intra-epoch
    and cross-epoch stability within 10%, and enforces a 95 C temperature ceiling.
    """
    windows = [{'start': None, 'end': None} for _ in range(epochs)]
    with path.open(newline='') as stream:
        for row in csv.DictReader(stream):
            if row['kind'] in ('epoch_start_ns', 'epoch_end_ns'):
                key = 'start' if row['kind'] == 'epoch_start_ns' else 'end'
                windows[int(row['epoch'])][key] = int(row['value'])
    active_cpus = sorted(pg_cpus) if pg_cpus else sorted(cpus)
    results = []
    for window in windows:
        start, end = window['start'], window['end']
        if start is None or end is None or start >= end:
            raise RuntimeError('probe did not provide valid monotonic epoch boundaries')
        before = [s for s in samples if s['timestamp']['monotonic_ns'] <= start]
        during = [s for s in samples if start < s['timestamp']['monotonic_ns'] < end]
        after = [s for s in samples if s['timestamp']['monotonic_ns'] >= end]
        result = {'start_ns': start, 'end_ns': end, 'valid': False, 'cpus': {},
                  'active_cpus': active_cpus, 'active_peak_median_khz': None,
                  'active_peak_min_khz': None, 'max_temp_millidegrees_c': None,
                  'cross_epoch_checked': False}
        if not before or not during or not after:
            result['reason'] = 'missing before, during, or after frequency sample'
            results.append(result)
            continue
        selected = [before[-1], *during, after[0]]
        if start - selected[0]['timestamp']['monotonic_ns'] > 2_000_000_000 or \
                selected[-1]['timestamp']['monotonic_ns'] - end > 2_000_000_000:
            result['reason'] = 'frequency samples do not bracket the epoch closely'
            results.append(result)
            continue
        per_sample_peaks = []
        max_temp = None
        missing_cpu = None
        for cpu in sorted(cpus):
            cpu_path = f'/sys/devices/system/cpu/cpu{cpu}/cpufreq/scaling_cur_freq'
            values = []
            for observation in selected:
                frequency = observation['frequency']
                value = frequency.get('values', {}).get(cpu_path, {})
                if not frequency.get('available') or not value.get('available') or value.get('value', 0) <= 0:
                    break
                values.append(value['value'])
            if len(values) != len(selected):
                missing_cpu = cpu
                break
            low, high = min(values), max(values)
            result['cpus'][str(cpu)] = {'minimum_khz': low, 'maximum_khz': high,
                                         'median_khz': int(statistics.median(values))}
        if missing_cpu is not None:
            result['reason'] = f'missing frequency sample for CPU {missing_cpu}'
            results.append(result)
            continue
        for observation in selected:
            freq_values = observation['frequency'].get('values', {})
            sample_freqs = [freq_values[f'/sys/devices/system/cpu/cpu{cpu}/cpufreq/scaling_cur_freq']['value']
                            for cpu in active_cpus]
            per_sample_peaks.append(max(sample_freqs))
            temp = observation.get('temperature', {})
            if temp.get('available'):
                for entry in temp.get('values', {}).values():
                    if entry.get('available') and isinstance(entry.get('value'), (int, float)):
                        if max_temp is None or entry['value'] > max_temp:
                            max_temp = int(entry['value'])
        med_peak = int(statistics.median(per_sample_peaks))
        min_peak = min(per_sample_peaks)
        result['active_peak_median_khz'] = med_peak
        result['active_peak_min_khz'] = min_peak
        result['max_temp_millidegrees_c'] = max_temp
        if max_temp is not None and max_temp >= 95_000:
            result['reason'] = f'temperature exceeded 95 C ceiling ({max_temp / 1000:.1f} C)'
        elif min_peak * 10 < med_peak * 9:
            result['reason'] = f'active-core frequency dipped >10% within epoch ({min_peak} vs median {med_peak} kHz)'
        else:
            result['valid'] = True
        results.append(result)
    medians = [r['active_peak_median_khz'] for r in results if r['active_peak_median_khz'] is not None]
    if len(medians) >= 2:
        ref_khz = int(statistics.median(medians))
        for r in results:
            r['run_reference_khz'] = ref_khz
            r['cross_epoch_checked'] = True
            if r['valid'] and r['active_peak_median_khz'] * 10 < ref_khz * 9:
                r['valid'] = False
                r['reason'] = f'active-core median dropped >10% below warmed reference ({r["active_peak_median_khz"]} vs {ref_khz} kHz)'
    return results


def _observed_cpu(delta, before, after, pg_cpus, core_groups):
    """Summarize matched task runtime, not total system or exact epoch utilization."""
    elapsed = after['timestamp']['monotonic_ns'] - before['timestamp']['monotonic_ns']
    cores = sum(bool(set(group) & pg_cpus) for group in core_groups)
    if elapsed <= 0 or not cores:
        return {'available': False, 'reason': 'invalid elapsed time or physical-core mapping'}
    runtime, matched, missing_tasks = 0, 0, 0
    for process in delta['processes'].values():
        tasks = process.get('tasks')
        if not isinstance(tasks, dict) or tasks.get('available') is False:
            missing_tasks += 1
            continue
        for task in tasks.values():
            counter = task.get('counters', {}).get('runtime_ns', {})
            if task.get('available') and counter.get('available'):
                runtime += counter['value']
                matched += 1
            else:
                missing_tasks += 1
    if not matched:
        return {'available': False, 'reason': 'no matched task runtime counters'}
    return {'available': True, 'qualified': False, 'matched_tasks': matched,
            'missing_tasks_or_processes': missing_tasks, 'runtime_ns': runtime,
            'snapshot_start_interval_ns': elapsed, 'physical_cores': cores,
            'observed_percent_of_core_budget': 100 * runtime / (elapsed * cores),
            'note': 'Selected persistent tasks only; snapshots are not atomic and may include warmup/drain. '
                    'Short-lived tasks and unobserved processes are excluded; SMT can exceed 100%.'}


def _swap_quiet(before, after):
    """Require no host swap I/O and no sampled server process swap."""
    try:
        a, b = before['memory']['vmstat'], after['memory']['vmstat']
        if not a['available'] or not b['available']:
            return False
        if any(int(a['value'][key]) != int(b['value'][key]) for key in ('pswpin', 'pswpout')):
            return False
        if not before['processes'] or before['processes'].keys() != after['processes'].keys():
            return False
        for pid, old in before['processes'].items():
            new = after['processes'][pid]
            if not old['identity']['available'] or not new['identity']['available'] or \
                    old['identity']['value'] != new['identity']['value']:
                return False
            for sample in (old, new):
                status = sample['status']
                if not status['available'] or int(status['value']['VmSwap'].split()[0]) != 0:
                    return False
        return True
    except (KeyError, TypeError, ValueError, AttributeError):
        return False


def _profile_epoch_brackets(snapshots, windows, pg_cpus, core_groups):
    """Expose encompassing snapshot pairs without calling them exact epoch deltas."""
    result = []
    for window in windows:
        start, end = window['start_ns'], window['end_ns']
        before = [i for i, s in enumerate(snapshots) if s['finished_timestamp']['monotonic_ns'] <= start]
        after = [i for i, s in enumerate(snapshots) if s['timestamp']['monotonic_ns'] >= end]
        if not before or not after:
            result.append({'available': False, 'reason': 'no snapshots fully bracket the epoch'})
            continue
        first, last = before[-1], after[0]
        delta = Telemetry.delta(snapshots[first], snapshots[last])
        result.append({'available': True, 'epoch_start_ns': start, 'epoch_end_ns': end,
                       'before_snapshot': first, 'after_snapshot': last,
                       'before_gap_ns': start - snapshots[first]['finished_timestamp']['monotonic_ns'],
                       'after_gap_ns': snapshots[last]['timestamp']['monotonic_ns'] - end,
                       'delta': delta,
                       'cpu_observation': _observed_cpu(delta, snapshots[first], snapshots[last], pg_cpus, core_groups)})
    return result

def _wait_epoch_summary(samples, windows):
    """Count observed backend states only when acquisition fits inside an epoch."""
    epochs = []
    for window in windows:
        counts = {}
        observations = 0
        unavailable = 0
        for sample in samples:
            if not (window['start_ns'] <= sample['started_ns'] <= sample['finished_ns'] <= window['end_ns']):
                continue
            activity = sample['activity']
            if not activity['available']:
                unavailable += 1
                continue
            observations += 1
            for row in activity['value']:
                key = (row.get('backend_type') or 'unknown', row.get('wait_event_type') or 'not waiting',
                       row.get('wait_event') or '')
                counts[key] = counts.get(key, 0) + 1
        epochs.append({'observations': observations, 'unavailable': unavailable,
                       'counts': [{'backend_type': k[0], 'wait_event_type': k[1], 'wait_event': k[2], 'samples': v}
                                  for k, v in sorted(counts.items())]})
    return epochs


def flush_fixture_stats(f, generation):
    """Ask the fixture's database worker to publish stats outside probe runtime."""
    log = f.state / 'postgres.log'
    offset = log.stat().st_size
    f.psql(f"ALTER SYSTEM SET harness.fixture_stats_flush_generation = '{generation}'")
    if f.psql('SELECT pg_reload_conf()') != 't':
        raise RuntimeError('fixture statistics reload failed')
    marker = f'RELMOOR fixture statistics flushed at generation {generation}'
    deadline = time.monotonic() + 10
    while time.monotonic() < deadline:
        with log.open() as source:
            source.seek(offset)
            lines = source.read().splitlines()
            if any(marker in line for line in lines):
                memory_marker = f'RELMOOR memory at generation {generation}:'
                return [line for line in lines if memory_marker in line]
        time.sleep(.05)
    raise RuntimeError('fixture database worker did not acknowledge statistics flush')


def run_mixed_phase(args, case, f, dsn, pids, settings, config, pg_cpus, client_cpus, warm, seconds, epochs, expected):
    """Keep the same PostgreSQL cluster warm; audit signed observations afterward."""
    from bench_tool_audit import audit
    mixed = case / 'mixed'
    mixed.mkdir()
    if args.context_bytes:
        seconds, epochs = 10, 6
    mixed_config = dict(config, scenario='mixed', sessions=args.mixed_sessions, chunks=args.mixed_chunks,
                        probe_window=1 if args.mixed_fast_pings else 8,
                        reliable_ping_requested=os.environ.get('HARNESS_BENCH_RELIABLE_PING') == '1',
                        ping_load='continuous' if args.mixed_fast_pings else 'periodic',
                        reconnect=args.mixed_reconnect,
                        context_prompt_bytes=args.context_bytes, context_profile=args.context_profile,
                        epoch_seconds=seconds, epochs=epochs)
    dump(mixed / 'config.json', mixed_config)
    metadata = mixed / 'tool-metadata.csv'
    command = [str(args.mixed), 'localhost', f.port, str(f.private / 'ca.crt'),
               str(f.private / 'pairing.key'), 'runtime-test', str(args.mixed_sessions), str(warm), str(seconds),
               str(epochs), str(expected), str(args.mixed_chunks), str(f.evidence_key), str(metadata)]
    if args.context_bytes:
        command.extend(['--context-churn', str(args.context_bytes), str(mixed / 'session-metadata.csv')])
    flush_wal = args.context_profile or args.mode == 'profile'
    if flush_wal:
        flush_fixture_stats(f, 1)
    with Telemetry(pids, dsn) as telemetry:
        before = telemetry.snapshot()
        telemetry.sample()
        stop = threading.Event()
        def sampler():
            while not stop.wait(1):
                telemetry.sample()
        thread = threading.Thread(target=sampler, daemon=True)
        snapshots = [before]
        profile_activity = []
        wait_samples = []
        wait_observer = Postgres(dsn) if args.context_profile else None
        def wait_sampler():
            try:
                while not stop.is_set():
                    started = time.monotonic_ns()
                    activity = wait_observer.activity()
                    wait_samples.append({'started_ns': started, 'finished_ns': time.monotonic_ns(),
                                         'activity': activity})
                    if not activity['available']:
                        break
                    stop.wait(max(0, .1 - (time.monotonic_ns() - started) / 1_000_000_000))
            except Exception as exc:
                wait_samples.append({'started_ns': time.monotonic_ns(), 'finished_ns': time.monotonic_ns(),
                                     'activity': {'available': False, 'reason': str(exc)}})
            finally:
                wait_observer.close()
        wait_thread = threading.Thread(target=wait_sampler, daemon=True) if wait_observer else None
        wait_started = False
        need_marker = args.context_profile or args.role_profile
        marker_read, marker_write = os.pipe() if need_marker else (None, None)
        if need_marker:
            command.extend(['--profile-fd', str(marker_write)])
        if args.mixed_fast_pings:
            command.append('--fast-ping')
        if args.mixed_reconnect:
            command.append('--reconnect')
        profile_errors = []
        role_profile = None
        role_started = False
        if args.role_profile:
            from bench_role_perf import RoleCollector
            roles = json.loads((case / 'process-roles.json').read_text())['observed_before_workload']
            postmaster = int(f.cluster.pidfile.read_text().splitlines()[0])
            role_profile = RoleCollector(postmaster, roles, mixed / 'role-profile',
                                         capabilities=args.capabilities, cpus=client_cpus)
        def profile_sampler():
            nonlocal role_started
            try:
                marker = bytearray()
                while len(marker) < 8:
                    chunk = os.read(marker_read, 8 - len(marker))
                    if not chunk:
                        raise RuntimeError('mixed probe closed its epoch marker before readiness')
                    marker.extend(chunk)
                measured = int.from_bytes(marker, sys.byteorder)
                if role_profile is not None:
                    role_profile.start()
                    role_started = True
                if not args.context_profile:
                    return
                for boundary in range(epochs + 1):
                    target = measured + boundary * seconds * 1_000_000_000
                    for offset in (-250_000_000, 1_000_000):
                        delay = max(0, (target + offset - time.monotonic_ns()) / 1_000_000_000)
                        if stop.wait(delay):
                            return
                        snapshots.append(telemetry.snapshot())
                    activity = telemetry.sample_activity()
                    profile_activity.append(activity)
                    observed = activity['activity']
                    if observed['available']:
                        known = set(telemetry.pids)
                        new_pids = {int(row['pid']) for row in observed['value']
                                    if row.get('backend_type') == 'autovacuum worker' and row.get('pid')}
                        telemetry.pids += tuple(sorted(new_pids - known))
            except Exception as exc:
                profile_errors.append(str(exc))
            finally:
                os.close(marker_read)
        profile_thread = threading.Thread(target=profile_sampler, daemon=True) if need_marker else None
        profile_started = False
        previous = os.sched_getaffinity(0)
        try:
            os.sched_setaffinity(0, client_cpus)
            thread.start()
            if wait_thread:
                wait_thread.start()
                wait_started = True
        except BaseException:
            stop.set()
            if thread.ident is not None:
                thread.join()
            if wait_started:
                wait_thread.join()
            elif wait_observer:
                wait_observer.close()
            if marker_read is not None:
                os.close(marker_read)
                os.close(marker_write)
            raise
        finally:
            os.sched_setaffinity(0, previous)
        try:
            with (mixed / 'mixed.csv').open('w') as out, (mixed / 'mixed.stderr').open('w') as err:
                previous = os.sched_getaffinity(0)
                try:
                    os.sched_setaffinity(0, client_cpus)
                    proc = subprocess.Popen(command, stdout=out, stderr=err,
                                            pass_fds=(marker_write,) if marker_write is not None else ())
                    if marker_write is not None:
                        os.close(marker_write)
                        marker_write = None
                    try:
                        if profile_thread:
                            profile_thread.start()
                            profile_started = True
                    except BaseException:
                        process_stop(proc)
                        raise
                finally:
                    os.sched_setaffinity(0, previous)
                try:
                    code = proc.wait(timeout=warm + seconds * epochs + 90)
                except BaseException:
                    process_stop(proc)
                    raise
                if code:
                    raise RuntimeError(f'mixed probe failed ({code}); see {mixed / "mixed.stderr"}')
        finally:
            if marker_write is not None:
                os.close(marker_write)
            stop.set()
            thread.join()
            if profile_started:
                profile_thread.join()
            elif marker_read is not None:
                os.close(marker_read)
            if wait_started:
                wait_thread.join()
            elif wait_observer:
                wait_observer.close()
            if role_profile and role_started:
                role_profile.stop()
        telemetry.sample()
        if flush_wal:
            flush_fixture_stats(f, 2)
        after = telemetry.snapshot()
        if profile_errors:
            raise RuntimeError('profile sampling failed: ' + profile_errors[0])
        thermal = epoch_frequency_checks(mixed / 'mixed.csv', telemetry.samples, epochs,
                                         pg_cpus | client_cpus, pg_cpus=pg_cpus)
        if args.context_profile:
            snapshots.append(after)
            dump(mixed / 'context-profile.json', {
                'snapshots': snapshots,
                'deltas': [telemetry.delta(a, b) for a, b in zip(snapshots, snapshots[1:])],
                'activity_samples': profile_activity,
                'wait_samples': wait_samples,
                'wait_sample_interval_seconds': .1,
                'wait_epoch_summary': _wait_epoch_summary(wait_samples, thermal),
                'epoch_brackets': _profile_epoch_brackets(snapshots, thermal, pg_cpus, args.host['physical_core_groups']),
                'note': 'Dedicated profiling pass; bracketed deltas include time outside epochs. '
                        'Function statistics are flushed only before warmup and after drain, so '
                        'intermediate function deltas do not attribute calls to individual epochs. '
                        'Autovacuum workers are sampled periodically; short-lived workers can be missed.'})
        delta = telemetry.delta(before, after)
        dump(mixed / 'telemetry.json', {'before': before, 'after': after,
                                       'delta': delta, 'samples': telemetry.samples,
                                       'frequency_drops': telemetry.frequency_drops(),
                                       'epoch_frequency_checks': thermal})
        dump(mixed / 'cpu-observation.json',
             _observed_cpu(delta, before, after, pg_cpus, args.host['physical_core_groups']))
    dump(mixed / 'tool-audit.json', audit(dsn, metadata))
    if args.context_bytes:
        from bench_context_audit import audit as audit_context
        dump(mixed / 'context-audit.json', audit_context(dsn, mixed / 'session-metadata.csv'))
    counts = {key: [None] * epochs for key in
              ('stream_bytes', 'tool_bytes', 'preview_bytes', 'preview_events',
               'stream_completions', 'tool_completions', 'pings', 'ping_sent', 'ping_censored')}
    if args.context_bytes:
        counts.update({key: [None] * epochs for key in ('prompt_submissions', 'prompt_bytes_submitted')})
    extra_counts = {key: [None] * epochs for key in
                    ('epoch_seconds', 'epoch_start_ns', 'epoch_end_ns', 'bytes', 'events', 'completions',
                     'preview_interdelta_samples', 'mixed_stream_previews', 'mixed_tool_settlements', 'mixed_pings')}
    counters = counts | extra_counts
    samples = {key: [[] for _ in range(epochs)] for key in
               ('preview_ttft_ns', 'preview_interdelta_ns', 'stream_final_ns', 'tool_final_ns',
                'ping_ns', 'dispatch_ns', 'settlement_ns', 'turn_ns')}
    reconnect = {}
    with (mixed / 'mixed.csv').open(newline='') as source:
        for row in csv.DictReader(source):
            kind = row['kind']
            if kind in counters or kind in samples:
                epoch = int(row['epoch'])
                value = int(row['value'])
                if not 0 <= epoch < epochs or value < 0:
                    raise RuntimeError('invalid mixed workload epoch or value')
                if kind in counters:
                    if counters[kind][epoch] is not None:
                        raise RuntimeError('duplicate mixed workload epoch counter')
                    counters[kind][epoch] = value
                else:
                    samples[kind][epoch].append(value)
            elif kind in ('reconnects', 'reconnect_total_ns', 'reconnect_drain_ns'):
                if kind in reconnect:
                    raise RuntimeError('duplicate reconnect counter')
                reconnect[kind] = int(row['value'])
    if any(any(value is None for value in values) for values in counters.values()):
        raise RuntimeError('mixed workload produced incomplete epoch counters')
    for i in range(epochs):
        if (counts['ping_sent'][i] != counts['pings'][i] + counts['ping_censored'][i] or
                len(samples['ping_ns'][i]) != counts['pings'][i] or
                extra_counts['mixed_pings'][i] > counts['pings'][i]):
            raise RuntimeError('inconsistent mixed Ping accounting')
        if (extra_counts['epoch_seconds'][i] != seconds or
                extra_counts['epoch_end_ns'][i] - extra_counts['epoch_start_ns'][i] != seconds * 1_000_000_000 or
                (i and extra_counts['epoch_start_ns'][i] != extra_counts['epoch_end_ns'][i - 1]) or
                extra_counts['bytes'][i] != counts['stream_bytes'][i] + counts['tool_bytes'][i] or
                extra_counts['completions'][i] != counts['stream_completions'][i] + counts['tool_completions'][i] or
                extra_counts['preview_interdelta_samples'][i] != len(samples['preview_interdelta_ns'][i])):
            raise RuntimeError('inconsistent mixed workload epoch accounting')
    if args.mixed_reconnect and (reconnect.get('reconnects') != 1 or
                                 not 0 < reconnect.get('reconnect_drain_ns', 0) <= reconnect.get('reconnect_total_ns', 0)):
        raise RuntimeError('missing or invalid reconnect observations')
    thermal_flags = [entry['valid'] for entry in thermal]
    metrics = {}
    for kind, values in counts.items():
        metrics[kind + '_per_second'] = {
            'unit': 'bytes/s' if kind.endswith('bytes') or kind == 'prompt_bytes_submitted' else '1/s',
            'direction': 'lower' if kind == 'ping_censored' else 'higher',
            'epochs': [{'value': value / seconds, 'thermal_valid': thermal_flags[i]}
                       for i, value in enumerate(values)]}
    latency, summaries, unavailable = latency_metrics(samples, thermal_flags)
    metrics.update(latency)
    jitter, jitter_summaries, jitter_unavailable = ping_jitter_metrics(samples['ping_ns'], thermal_flags)
    metrics.update(jitter)
    summaries.update(jitter_summaries)
    unavailable.update(jitter_unavailable)
    valid = all(thermal_flags) and _swap_quiet(before, after) and not any(counts['ping_censored'])
    qual = _qualification(args, valid)
    dump(mixed / 'metrics.json', {'schema_version': 1, 'config': mixed_config,
                                  'host': args.host, 'build': args.build_manifest,
                                  'postgres_settings': settings, 'metrics': metrics,
                                  'host_conditions_valid': valid,
                                  'reconnect_observation': reconnect,
                                  'latency_summaries': summaries, 'unavailable': unavailable,
                                  'qualification': qual})


def run_idle_ping_phase(args, case, f, dsn, pids, settings, config, pg_cpus, client_cpus, warm, seconds, epochs):
    """Measure authenticated idle pings on the existing native QUIC client."""
    from bench_lock_cut import PING_PATTERN
    idle = case / 'idle'
    idle.mkdir()
    idle_config = dict(config, scenario='idle_ping', sessions=0, ping_load=True, ping_pattern=PING_PATTERN)
    dump(idle / 'config.json', idle_config)
    command = [str(args.ping), '127.0.0.1', f.port, str(f.private / 'ca.crt'),
               str(f.private / 'pairing.key'), 'runtime-test', str(warm), str(seconds), str(epochs)]
    with Telemetry(pids, dsn) as telemetry:
        before = telemetry.snapshot()
        telemetry.sample()
        stop = threading.Event()
        def sampler():
            while not stop.wait(1):
                telemetry.sample()
        thread = threading.Thread(target=sampler, daemon=True)
        previous = os.sched_getaffinity(0)
        try:
            os.sched_setaffinity(0, client_cpus)
            thread.start()
        finally:
            os.sched_setaffinity(0, previous)
        try:
            with (idle / 'ping.csv').open('w') as out, (idle / 'ping.stderr').open('w') as err:
                previous = os.sched_getaffinity(0)
                try:
                    os.sched_setaffinity(0, client_cpus)
                    proc = subprocess.Popen(command, stdout=out, stderr=err)
                finally:
                    os.sched_setaffinity(0, previous)
                try:
                    code = proc.wait(timeout=warm + seconds * epochs + 30)
                except BaseException:
                    process_stop(proc)
                    raise
                if code:
                    raise RuntimeError(f'idle ping probe failed ({code}); see {idle / "ping.stderr"}')
        finally:
            stop.set()
            thread.join()
        telemetry.sample()
        after = telemetry.snapshot()
        thermal = epoch_frequency_checks(idle / 'ping.csv', telemetry.samples, epochs,
                                         pg_cpus | client_cpus, pg_cpus=pg_cpus)
        delta = telemetry.delta(before, after)
        dump(idle / 'telemetry.json', {'before': before, 'after': after, 'delta': delta,
                                      'samples': telemetry.samples, 'frequency_drops': telemetry.frequency_drops(),
                                      'epoch_frequency_checks': thermal})
        dump(idle / 'cpu-observation.json',
             _observed_cpu(delta, before, after, pg_cpus, args.host['physical_core_groups']))
    kinds = {'latency_ns': 'ping_ns', 'wake_latency_ns': 'ping_wake_ns', 'ping_jitter_ns': 'ping_jitter_ns'}
    groups = {metric: [[] for _ in range(epochs)] for metric in kinds.values()}
    censored = [None] * epochs
    with (idle / 'ping.csv').open(newline='') as source:
        for row in csv.DictReader(source):
            kind = row['kind']
            if kind in kinds:
                epoch = int(row['epoch'])
                if not 0 <= epoch < epochs:
                    raise RuntimeError('idle ping sample has an invalid epoch')
                groups[kinds[kind]][epoch].append(int(row['value']))
            elif kind == 'ping_censored':
                censored[int(row['epoch'])] = int(row['value'])
    if any(value is None for value in censored):
        raise RuntimeError('idle ping probe omitted censor counts')
    if any(not groups['ping_ns'][i] and not groups['ping_wake_ns'][i] and not censored[i] for i in range(epochs)):
        raise RuntimeError('idle ping probe produced an empty epoch')
    metrics, summaries, unavailable = latency_metrics(groups, [entry['valid'] for entry in thermal])
    metrics['ping_censored_per_second'] = {'unit': '1/s', 'direction': 'lower',
        'epochs': [{'value': value / seconds, 'thermal_valid': thermal[i]['valid']}
                   for i, value in enumerate(censored)]}
    valid = all(entry['valid'] for entry in thermal) and _swap_quiet(before, after) and not any(censored)
    qual = _qualification(args, valid)
    dump(idle / 'metrics.json', {'schema_version': 1, 'config': idle_config,
                                 'host': args.host, 'build': args.build_manifest,
                                 'postgres_settings': settings, 'metrics': metrics,
                                 'host_conditions_valid': valid,
                                 'latency_summaries': summaries, 'unavailable': unavailable,
                                 'jitter_note': 'Absolute difference of neighboring successful intra-burst RTTs within each epoch.',
                                 'thermal_note': 'Active-core median frequency stability and 95 C temperature ceiling.',
                                 'qualification': qual})


def run_replay_phase(args, case, f, dsn, pids, settings, config, pg_cpus, client_cpus, expected):
    """Run isolated or same-peer contended replay and audit durable observations."""
    from bench_tool_audit import audit as audit_tools
    from bench_stream_audit import audit as audit_stream
    replay = case / 'replay'
    replay.mkdir()
    target = replay / 'target-metadata.csv'
    writers = replay / 'writer-metadata.csv'
    replay_config = dict(config, scenario='replay', sessions=1 + args.replay_contenders,
                         replay_turns=args.replay_turns, replay_epochs=args.replay_epochs,
                         replay_contenders=args.replay_contenders, chunks=args.mixed_chunks, ack_window=16,
                         warm_replays_per_mode=1)
    for key in ('warm_seconds', 'epoch_seconds', 'epochs', 'ping_load'):
        replay_config.pop(key, None)
    dump(replay / 'config.json', replay_config)
    command = [str(args.replay), 'localhost', f.port, str(f.private / 'ca.crt'),
               str(f.private / 'pairing.key'), 'runtime-test', str(args.replay_turns), '1',
               str(args.replay_epochs), '16', str(f.evidence_key), str(args.mixed_chunks), '--audit', str(target)]
    if args.replay_contenders:
        command.extend(['--contenders', str(args.replay_contenders), str(expected), str(writers)])
    with Telemetry(pids, dsn) as telemetry:
        before = telemetry.snapshot()
        telemetry.sample()
        stop = threading.Event()
        def sampler():
            while not stop.wait(1):
                telemetry.sample()
        thread = threading.Thread(target=sampler, daemon=True)
        previous = os.sched_getaffinity(0)
        try:
            os.sched_setaffinity(0, client_cpus)
            thread.start()
        finally:
            os.sched_setaffinity(0, previous)
        try:
            with (replay / 'replay.csv').open('w') as out, (replay / 'replay.stderr').open('w') as err:
                previous = os.sched_getaffinity(0)
                try:
                    os.sched_setaffinity(0, client_cpus)
                    proc = subprocess.Popen(command, stdout=out, stderr=err)
                finally:
                    os.sched_setaffinity(0, previous)
                try:
                    timeout = args.replay_turns * 60 + 4 * (args.replay_epochs + 1) * 600 + 120
                    code = proc.wait(timeout=timeout)
                except BaseException:
                    process_stop(proc)
                    raise
                if code:
                    raise RuntimeError(f'replay probe failed ({code}); see {replay / "replay.stderr"}')
        finally:
            stop.set()
            thread.join()
        telemetry.sample()
        after = telemetry.snapshot()
        with (replay / 'replay.csv').open(newline='') as source:
            rows = list(csv.DictReader(source))
        if len(rows) != 4 * args.replay_epochs:
            raise RuntimeError('replay probe produced an incomplete sample set')
        with (replay / 'epoch-windows.csv').open('w', newline='') as target_windows:
            out = csv.writer(target_windows)
            out.writerow(('kind', 'epoch', 'value'))
            for i, row in enumerate(rows):
                out.writerow(('epoch_start_ns', i, row['epoch_start_ns']))
                out.writerow(('epoch_end_ns', i, row['epoch_end_ns']))
        thermal = epoch_frequency_checks(replay / 'epoch-windows.csv', telemetry.samples, len(rows),
                                         pg_cpus | client_cpus, pg_cpus=pg_cpus)
        delta = telemetry.delta(before, after)
        dump(replay / 'telemetry.json', {'before': before, 'after': after, 'delta': delta,
                                         'samples': telemetry.samples, 'frequency_drops': telemetry.frequency_drops(),
                                         'epoch_frequency_checks': thermal})
        dump(replay / 'cpu-observation.json',
             _observed_cpu(delta, before, after, pg_cpus, args.host['physical_core_groups']))
    dump(replay / 'target-audit.json', audit_tools(dsn, target))
    if args.replay_contenders:
        dump(replay / 'writer-audit.json', audit_stream(dsn, writers))
    groups = {}
    for row, check in zip(rows, thermal, strict=True):
        row['_thermal_valid'] = check['valid']
        mode = row['mode']
        if mode not in ('per_event', 'window'):
            raise RuntimeError('unknown replay acknowledgment mode')
        name = mode + ('_zero' if int(row['after_sequence']) == 0 else '_midpoint')
        groups.setdefault(name, []).append(row)
    if set(groups) != {'per_event_zero', 'per_event_midpoint', 'window_zero', 'window_midpoint'}:
        raise RuntimeError('replay modes are incomplete')
    metrics = {}
    for name, group in groups.items():
        group.sort(key=lambda row: int(row['epoch']))
        if [int(row['epoch']) for row in group] != list(range(args.replay_epochs)):
            raise RuntimeError('replay epoch indices are incomplete or duplicated')
        for field, unit, direction in (('elapsed_ns', 'ns', 'lower'),
                                       ('events_per_second', '1/s', 'higher'),
                                       ('bytes_per_second', 'bytes/s', 'higher')):
            values = [float(row[field]) for row in group]
            metrics[name + '_' + field] = {'unit': unit, 'direction': direction,
                'epochs': [{'value': value, 'thermal_valid': row['_thermal_valid']}
                           for value, row in zip(values, group, strict=True)]}
    valid = all(entry['valid'] for entry in thermal) and _swap_quiet(before, after)
    qual = _qualification(args, valid)
    dump(replay / 'metrics.json', {'schema_version': 1, 'config': replay_config,
                                   'host': args.host, 'build': args.build_manifest,
                                   'postgres_settings': settings, 'metrics': metrics,
                                   'host_conditions_valid': valid,
                                   'qualification': qual})


def aggregate_interleaved(directory, cases, epochs):
    """Keep epoch samples independent; missing metrics are not imputed."""
    for worker, sync in cases:
        case = directory / f'{worker}-sync-{sync}'
        rows = [json.loads((case / f'epoch-{epoch + 1:02d}' / 'metrics.json').read_text())
                for epoch in range(epochs)]
        common = set.intersection(*(set(row['metrics']) for row in rows))
        union = set.union(*(set(row['metrics']) for row in rows))
        metrics = {}
        for name in sorted(common):
            parts = [row['metrics'][name] for row in rows]
            if any((part['unit'], part['direction']) != (parts[0]['unit'], parts[0]['direction']) or
                   len(part['epochs']) != 1 for part in parts):
                raise ValueError(f'inconsistent interleaved metric: {name}')
            metrics[name] = {'unit': parts[0]['unit'], 'direction': parts[0]['direction'],
                             'epochs': [part['epochs'][0] for part in parts]}
        first = rows[0]
        config = dict(first['config'])
        config.pop('interleaved_round')
        config['epochs'] = epochs
        dump(case / 'metrics.json', {'schema_version': 1, 'config': config,
                                    'postgres_settings': first['postgres_settings'], 'host': first['host'],
                                    'build': first['build'], 'metrics': metrics,
                                    'unavailable_metrics': sorted(union - common),
                                    'host_conditions_valid': all(row['host_conditions_valid'] for row in rows),
                                    'qualification': 'invalid: unqualified interleaved streaming diagnostic; full battery absent'})


def run_interleaved(args, directory, workers, syncs, pg_cpus, client_cpus):
    """Alternate independent streaming epochs while retaining every fixture."""
    from bench_stream_audit import audit

    frames, size, warm, seconds, epochs = 32, 256, 10, 20, 5
    cases = [(worker, sync) for sync in syncs for worker in workers]
    old_env = os.environ.copy()
    fixtures = {}
    try:
        os.environ.pop('LD_PRELOAD', None)
        os.environ['PATH'] = str(PG) + os.pathsep + old_env.get('PATH', '')
        with ExitStack() as stack:
            for worker, sync in cases:
                os.environ['RELMOOR_SPLIT_WORKERS'] = '1' if worker == 'split' else '0'
                cls = cluster_factory(args.provider, pg_cpus, client_cpus, frames, size,
                                      args.provider_delay_us, sync, args.dynamic_shm, history=args.history_data)
                f = stack.enter_context(fixture(args.build, cluster_type=cls, evidence=True))
                require(f.psql('SHOW synchronous_commit') == sync, 'requested synchronous_commit not applied')
                settings = json.loads(f.psql("SELECT json_object_agg(name, setting) FROM pg_settings WHERE name IN "
                                             "('synchronous_commit','fsync','full_page_writes','wal_level','shared_buffers',"
                                             "'effective_cache_size','maintenance_work_mem','work_mem','min_wal_size',"
                                             "'max_wal_size','wal_buffers','checkpoint_timeout','track_io_timing',"
                                             "'track_wal_io_timing','shared_memory_type','max_connections','io_method',"
                                             "'dynamic_shared_memory_type','track_functions')"))
                roles = f.process_roles(worker == 'split')
                pids = sorted(r['pid'] for r in roles)
                dsn = f"host={f.state / 's'} port=5432 user=core3_admin dbname=postgres"
                fixtures[(worker, sync)] = (f, settings, roles, pids, dsn)

            schedule = []
            for epoch in range(epochs):
                order = cases[epoch % len(cases):] + cases[:epoch % len(cases)]
                for worker, sync in order:
                    f, settings, roles, pids, dsn = fixtures[(worker, sync)]
                    case = directory / f'{worker}-sync-{sync}' / f'epoch-{epoch + 1:02d}'
                    case.mkdir(parents=True)
                    schedule.append({'epoch': epoch + 1, 'workers': worker, 'synchronous_commit': sync,
                                     'path': str(case.relative_to(directory))})
                    config = {'scenario': 'streaming', 'workers': worker, 'synchronous_commit': sync,
                              'wire': 'harness', 'ledger_synchronous_commit': 'on',
                              'sessions': args.sessions, 'provider_frames': frames, 'provider_frame_bytes': size,
                              'provider_delay_us': args.provider_delay_us, 'ping_load': args.ping_load,
                              'warm_seconds': warm, 'epoch_seconds': seconds, 'epochs': 1,
                              'history': args.history_metadata,
                              'interleaved_round': epoch + 1, 'pg_cpus': sorted(pg_cpus),
                              'client_cpus': sorted(client_cpus)}
                    dump(case / 'config.json', config)
                    dump(case / 'process-roles.json', {'observed_before_workload': roles,
                                                       'note': 'Later-starting workers are not discovered.'})
                    command = [str(args.stream), '127.0.0.1', f.port, str(f.private / 'ca.crt'),
                               str(f.private / 'pairing.key'), 'runtime-test', str(args.sessions), str(warm),
                               str(seconds), '1', str(frames * size), str(case / 'stream-metadata.csv')]
                    if args.ping_load:
                        command.append('--ping')
                    print(f'Interleaved epoch {epoch + 1}: {worker}, synchronous_commit={sync}', flush=True)
                    with Telemetry(pids, dsn) as telemetry:
                        before = telemetry.snapshot()
                        telemetry.sample()
                        stop = threading.Event()
                        def sampler():
                            while not stop.wait(1):
                                telemetry.sample()
                        thread = threading.Thread(target=sampler, daemon=True)
                        previous = os.sched_getaffinity(0)
                        try:
                            os.sched_setaffinity(0, client_cpus)
                            thread.start()
                            with (case / 'stream.csv').open('w') as out, (case / 'stream.stderr').open('w') as err:
                                proc = subprocess.Popen(command, stdout=out, stderr=err)
                            try:
                                code = proc.wait(timeout=warm + seconds + 90)
                            except BaseException:
                                process_stop(proc)
                                raise
                            if code:
                                raise RuntimeError(f'stream probe failed ({code}); see {case / "stream.stderr"}')
                        finally:
                            os.sched_setaffinity(0, previous)
                            stop.set()
                            if thread.ident is not None:
                                thread.join()
                        telemetry.sample()
                        after = telemetry.snapshot()
                        thermal = epoch_frequency_checks(case / 'stream.csv', telemetry.samples, 1,
                                                         pg_cpus | client_cpus, pg_cpus=pg_cpus)
                        delta = telemetry.delta(before, after)
                        dump(case / 'telemetry.json', {'before': before, 'after': after, 'delta': delta,
                                                       'samples': telemetry.samples,
                                                       'frequency_drops': telemetry.frequency_drops(),
                                                       'epoch_frequency_checks': thermal})
                        dump(case / 'cpu-observation.json',
                             _observed_cpu(delta, before, after, pg_cpus, args.host['physical_core_groups']))
                    valid = thermal[0]['valid'] and _swap_quiet(before, after)
                    dump(case / 'stream-audit.json', audit(dsn, case / 'stream-metadata.csv'))
                    metrics, summaries, unavailable = parse_csv(case / 'stream.csv', seconds, 1,
                                                                 [thermal[0]['valid']], args.ping_load)
                    dump(case / 'metrics.json', {'schema_version': 1, 'config': config,
                                                'postgres_settings': settings, 'host': args.host,
                                                'build': args.build_manifest, 'metrics': metrics,
                                                'host_conditions_valid': valid, 'latency_summaries': summaries,
                                                'unavailable': unavailable,
                                                'thermal_note': 'Per-epoch frequency heuristic, not a thermal throttle counter.',
                                                'qualification': 'invalid: unqualified interleaved streaming diagnostic; full battery absent'})
            dump(directory / 'interleaved-schedule.json', schedule)
            aggregate_interleaved(directory, cases, epochs)
    finally:
        os.environ.clear()
        os.environ.update(old_env)


def run_case(args, directory, worker, sync, pg_cpus, client_cpus):
    frames, size, delay = 32, 256, args.provider_delay_us
    warm, seconds, epochs = 10, 20, 5
    suffix = f'-s{args.sessions}-delay{delay}' if args.diagnostic_sweep else ''
    case = directory / f'{worker}-sync-{sync}{suffix}'
    case.mkdir()
    config = {'scenario': 'streaming', 'workers': worker, 'synchronous_commit': sync,
              'wire': 'harness', 'ledger_synchronous_commit': 'on',
              'sessions': args.sessions, 'provider_frames': frames, 'provider_frame_bytes': size,
              'provider_delay_us': delay, 'ping_load': args.ping_load, 'warm_seconds': warm,
              'epoch_seconds': seconds, 'epochs': epochs, 'history': args.history_metadata,
              'pg_cpus': sorted(pg_cpus), 'client_cpus': sorted(client_cpus)}
    dump(case / 'config.json', config)
    old_env = os.environ.copy()
    # Timing runs must not inherit profiling interposers from the caller.
    os.environ.pop('LD_PRELOAD', None)
    os.environ['RELMOOR_SPLIT_WORKERS'] = '1' if worker == 'split' else '0'
    os.environ['PATH'] = str(PG) + os.pathsep + old_env.get('PATH', '')
    try:
        cls = cluster_factory(args.provider, pg_cpus, client_cpus, frames, size, delay,
                              sync, args.dynamic_shm, args.context_profile, args.mixed_chunks, args.history_data)
        with fixture(args.build, cluster_type=cls, evidence=True) as f:
            f.worker()
            require(f.psql('SHOW synchronous_commit') == sync, 'requested synchronous_commit not applied')
            settings = json.loads(f.psql("SELECT json_object_agg(name, setting) FROM pg_settings WHERE name IN "
                                         "('synchronous_commit','fsync','full_page_writes','wal_level','shared_buffers',"
                                         "'effective_cache_size','maintenance_work_mem','work_mem','min_wal_size',"
                                         "'max_wal_size','wal_buffers','checkpoint_timeout','track_io_timing',"
                                         "'track_wal_io_timing','shared_memory_type','max_connections','io_method',"
                                         "'dynamic_shared_memory_type','track_functions')"))
            dump(case / 'postgres-settings.json', settings)
            roles = f.process_roles(worker == 'split')
            pids = sorted(r['pid'] for r in roles)
            dump(case / 'process-roles.json', {'observed_before_workload': roles,
                                               'note': 'Later-starting workers are not discovered.'})
            dsn = f"host={f.state / 's'} port=5432 user=core3_admin dbname=postgres"
            if args.idle_pings:
                print(f'Running idle pings: {worker}, synchronous_commit={sync}', flush=True)
                run_idle_ping_phase(args, case, f, dsn, pids, settings, config, pg_cpus, client_cpus,
                                    warm, seconds, epochs)
            if args.lock_pings:
                from bench_lock_cut import run as run_lock_cut
                print(f'Running held-lock ping diagnostic: {worker}, synchronous_commit={sync}', flush=True)
                previous = os.sched_getaffinity(0)
                try:
                    os.sched_setaffinity(0, client_cpus)
                    run_lock_cut(f, args.lock_ping, case / 'lock-ping', worker == 'split')
                finally:
                    os.sched_setaffinity(0, previous)
            memory_before = flush_fixture_stats(f, 10)
            with Telemetry(pids, dsn) as telemetry:
                before = telemetry.snapshot()
                telemetry.sample()
                stop = threading.Event()
                def sampler():
                    while not stop.wait(1):
                        telemetry.sample()
                thread = threading.Thread(target=sampler, daemon=True)
                previous = os.sched_getaffinity(0)
                try:
                    os.sched_setaffinity(0, client_cpus)
                    thread.start()
                finally:
                    os.sched_setaffinity(0, previous)
                try:
                    command = [str(args.stream), '127.0.0.1', f.port, str(f.private / 'ca.crt'),
                               str(f.private / 'pairing.key'), 'runtime-test', str(args.sessions), str(warm), str(seconds),
                               str(epochs), str(frames * size), str(case / 'stream-metadata.csv')]
                    if args.ping_load:
                        command.append('--ping')
                    with (case / 'stream.csv').open('w') as out, (case / 'stream.stderr').open('w') as err:
                        # Affinity is inherited at exec; no Python or psql subprocess is created during the probe.
                        old = os.sched_getaffinity(0)
                        try:
                            os.sched_setaffinity(0, client_cpus)
                            proc = subprocess.Popen(command, stdout=out, stderr=err)
                        finally:
                            os.sched_setaffinity(0, old)
                        try:
                            code = proc.wait(timeout=warm + seconds * epochs + 90)
                        except BaseException:
                            process_stop(proc)
                            raise
                        if code:
                            states = f.psql("""SELECT coalesce(json_agg(row_to_json(s)), '[]'::json)
                                FROM (SELECT DISTINCT ON (session) session, id, state, epoch
                                      FROM harness.app_execution ORDER BY session, id DESC) s""")
                            dump(case / 'stream-failure.json', json.loads(states))
                            raise RuntimeError(f'stream probe failed ({code}); see {case / "stream.stderr"}')
                finally:
                    stop.set()
                    thread.join()
                memory_after = flush_fixture_stats(f, 11)
                telemetry.sample()
                after = telemetry.snapshot()
                drops = telemetry.frequency_drops()
                thermal = epoch_frequency_checks(case / 'stream.csv', telemetry.samples, epochs,
                                                 pg_cpus | client_cpus, pg_cpus=pg_cpus)
                delta = telemetry.delta(before, after)
                dump(case / 'telemetry.json', {'before': before, 'after': after,
                                               'delta': delta,
                                               'worker_memory': {'before': memory_before, 'after': memory_after},
                                               'samples': telemetry.samples, 'frequency_drops': drops,
                                               'epoch_frequency_checks': thermal})
                dump(case / 'cpu-observation.json',
                     _observed_cpu(delta, before, after, pg_cpus, args.host['physical_core_groups']))
            from bench_stream_audit import audit
            dump(case / 'stream-audit.json', audit(dsn, case / 'stream-metadata.csv'))
            valid = all(epoch['valid'] for epoch in thermal) and _swap_quiet(before, after)
            metrics, summaries, unavailable = parse_csv(case / 'stream.csv', seconds, epochs,
                                                         [entry['valid'] for entry in thermal], args.ping_load)
            if args.ping_load and any(epoch['value'] for epoch in metrics['ping_censored_per_second']['epochs']):
                valid = False
            qual = _qualification(args, valid)
            dump(case / 'metrics.json', {'schema_version': 1, 'config': config, 'postgres_settings': settings,
                                         'host': args.host, 'build': args.build_manifest,
                                         'metrics': metrics, 'host_conditions_valid': valid,
                                         'latency_summaries': summaries, 'unavailable': unavailable,
                                         'thermal_note': 'Active-core median frequency stability (PG CPUs) and 95 C temperature ceiling.',
                                         'qualification': qual})
            dump(case / 'limitations.json', {
                'perf': 'Per-role system perf captured during warmed mixed workload only.' if args.role_profile
                        else 'Discovery self-check only; no workload perf capture.',
                'telemetry': 'Snapshots bracket warmup, measurement and drain; PostgreSQL statistics can lag.',
                'thermal': 'Stream and mixed epochs bracketed by frequency samples on PG CPUs.',
                'swap': 'Host swap-in/out counters must not change and sampled server processes must have zero VmSwap at both boundaries.',
                'scope': 'Full single-arm battery (paired comparison requires --compare).' if args.mode == 'full'
                         else ('Profiling pass; not a timing run.' if args.mode == 'profile'
                               else 'Streaming, mixed and optional replay diagnostics only; full battery absent.'),
                'timing': 'Preview observations are lossy. Durable final delivery is measured separately.',
                'durability': 'Split-worker PostgreSQL commits can be asynchronous; durable replies wait for primary WAL flush.'})
            print(f'Running mixed workload: {worker}, synchronous_commit={sync}', flush=True)
            run_mixed_phase(args, case, f, dsn, pids, settings, config, pg_cpus, client_cpus,
                            warm, seconds, epochs, frames * size)
            if args.replay_turns:
                print(f'Running replay: {worker}, synchronous_commit={sync}', flush=True)
                run_replay_phase(args, case, f, dsn, pids, settings, config, pg_cpus, client_cpus, frames * size)
    finally:
        os.environ.clear()
        os.environ.update(old_env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--discover', action='store_true', help='print capability JSON (summary on stderr)')
    group.add_argument('--compare', nargs=2, metavar=('BEFORE', 'AFTER'), type=Path)
    group.add_argument('--report', type=Path, metavar='RUN_DIRECTORY',
                       help='render an unqualified diagnostic Markdown report')
    group.add_argument('--sweep', nargs='+', type=Path, metavar='CASE',
                       help='summarize saved diagnostic cases without inferring a saturation knee')
    group.add_argument('--tool-baseline', action='store_true',
                       help='one warm signed tool session at 16 and 128 KiB, with separate profiling passes')
    parser.add_argument('--sweep-stream-only', action='store_true',
                        help='exclude nested mixed phases when summarizing a streaming sweep')
    parser.add_argument('--workers', choices=('single', 'split', 'both'), default='split',
                        help='worker layout (default: split)')
    parser.add_argument('--sync', choices=('on', 'off', 'both'), default='on')
    parser.add_argument('--pg-cores', help='allowed CPU list, e.g. 0-3,8')
    parser.add_argument('--client-cores', help='disjoint allowed CPU list')
    parser.add_argument('--mode', choices=('quick', 'full', 'profile'), default='quick')
    parser.add_argument('--interleaved', action='store_true',
                        help='run an unqualified interleaved streaming diagnostic with warm retained clusters')
    parser.add_argument('--diagnostic-sweep', action='store_true',
                        help='run a non-interleaved quick sweep of concurrency and provider cadence')
    parser.add_argument('--sweep-sessions', type=int, nargs='+', choices=(1, 4, 8, 12),
                        help='sweep concurrency points (default: 1 4 8 12)')
    parser.add_argument('--sweep-delays-us', type=int, nargs='+',
                        help='sweep provider delays (default: 0 1000)')
    parser.add_argument('--sessions', type=int, choices=(1, 4, 8, 12), default=4,
                        help='streaming sessions in the quick diagnostic')
    parser.add_argument('--mixed-sessions', type=int, choices=(2, 4, 8, 12), default=12,
                        help='mixed workload sessions in the quick diagnostic')
    parser.add_argument('--mixed-chunks', type=int, choices=range(1, 9), default=2,
                        help='16 KiB chunks per signed mixed tool turn (default 2, maximum 8)')
    parser.add_argument('--history-mib', type=int, default=0, metavar='MIB',
                        help='clone a reusable SQL-loaded synthetic history with this many MiB of durable display text')
    parser.add_argument('--provider-delay-us', type=int, default=1000,
                        help='delay between synthetic provider frames; zero is burst mode')
    parser.add_argument('--ping-load', action='store_true',
                        help='measure continuous same-peer pings during streaming')
    parser.add_argument('--idle-pings', action='store_true',
                        help='add a warm idle ping phase before the streaming workload')
    parser.add_argument('--lock-pings', action='store_true',
                        help='add one held-row-lock ping diagnostic per configuration')
    parser.add_argument('--mixed-fast-pings', action='store_true',
                        help='send continuous same-peer pings during mixed signed-tool churn')
    parser.add_argument('--mixed-reconnect', action='store_true',
                        help='replace the mixed connection once after globally draining all turns')
    parser.add_argument('--context-bytes', type=int, default=0,
                        help='use six 10-second context churn epochs with this prompt size (64–32000)')
    parser.add_argument('--context-profile', action='store_true',
                        help='collect intrusive PG snapshots around context epoch boundaries')
    parser.add_argument('--role-profile', action='store_true',
                        help='record per-role system perf or /proc fallback during the context profiling pass')
    parser.add_argument('--replay-turns', type=int, default=0,
                        help='add signed-history replay with this many turns (zero disables)')
    parser.add_argument('--replay-epochs', type=int, default=5,
                        help='measured samples for each replay mode')
    parser.add_argument('--replay-contenders', type=int, choices=(0, 1, 2, 3, 4), default=0,
                        help='same-peer streaming writers during replay')
    parser.add_argument('--build', type=Path, default=Path(os.environ.get('RELMOOR_BUILD_DIR', ROOT / '.local/application/bench-build')))
    parser.add_argument('--stream', type=Path, default=os.environ.get('RELMOOR_BENCH_STREAM'))
    parser.add_argument('--provider', type=Path, default=os.environ.get('RELMOOR_BENCH_PROVIDER'))
    parser.add_argument('--mixed', type=Path, default=os.environ.get('RELMOOR_BENCH_MIXED'))
    parser.add_argument('--ping', type=Path, default=os.environ.get('RELMOOR_BENCH_PING'))
    parser.add_argument('--lock-ping', type=Path, default=os.environ.get('RELMOOR_BENCH_LOCK_PING'))
    parser.add_argument('--replay', type=Path, default=os.environ.get('RELMOOR_BENCH_REPLAY'))
    parser.add_argument('--output-dir', type=Path, default=ROOT / '.local/application/bench-runs')
    parser.add_argument('--tool-profile-build', type=Path, metavar='DIR',
                        help='separate fixture built with RELMOOR_BENCH_STAGE_PROFILE=ON')
    parser.add_argument('--tool-epoch-seconds', type=int, default=20, metavar='SECONDS',
                        help='seconds per timing epoch in the tool baseline (default 20)')
    args = parser.parse_args()
    if args.tool_baseline:
        if args.mode != 'quick' or not args.tool_profile_build:
            parser.error('tool-baseline requires --tool-profile-build and does not use full/profile mode')
        if not 1 <= args.tool_epoch_seconds <= 60:
            parser.error('tool-epoch-seconds must be between 1 and 60')
        if (args.interleaved or args.diagnostic_sweep or args.history_mib or args.ping_load or
                args.idle_pings or args.lock_pings or args.mixed_fast_pings or args.mixed_reconnect or
                args.context_bytes or args.context_profile or args.role_profile or args.replay_turns):
            parser.error('tool-baseline is a separate workload; omit streaming, mixed, replay and seeding options')
    elif args.tool_profile_build:
        parser.error('tool-profile-build requires --tool-baseline')
    if not 0 <= args.history_mib <= 4096:
        parser.error('history-mib must be between 0 and 4096')
    if args.role_profile and not args.context_profile:
        parser.error('role-profile requires context-profile')
    if args.interleaved:
        if args.workers != 'both' and args.sync != 'both':
            parser.error('interleaved requires --workers both or --sync both')
        if (args.diagnostic_sweep or args.idle_pings or args.lock_pings or args.mixed_fast_pings or
                args.mixed_reconnect or args.context_bytes or args.context_profile or args.replay_turns):
            parser.error('interleaved supports streaming and optional ping-load only')
    if args.mixed_chunks != 2 and args.interleaved:
        parser.error('mixed-chunks other than 2 cannot be combined with interleaved streaming')
    if args.sweep_stream_only and not args.sweep:
        parser.error('sweep-stream-only requires sweep')
    if (args.sweep_sessions is not None or args.sweep_delays_us is not None) and not args.diagnostic_sweep:
        parser.error('sweep-sessions and sweep-delays-us require diagnostic-sweep')
    if args.diagnostic_sweep:
        args.sweep_sessions = args.sweep_sessions if args.sweep_sessions is not None else [1, 4, 8, 12]
        args.sweep_delays_us = args.sweep_delays_us if args.sweep_delays_us is not None else [0, 1000]
        if len(set(args.sweep_sessions)) != len(args.sweep_sessions) or \
                len(set(args.sweep_delays_us)) != len(args.sweep_delays_us):
            parser.error('diagnostic sweep points must be unique')
        if any(delay < 0 or delay > 1000000 for delay in args.sweep_delays_us):
            parser.error('sweep delays must be between 0 and 1000000')
    if args.provider_delay_us < 0 or args.provider_delay_us > 1000000:
        parser.error('provider-delay-us must be between 0 and 1000000')
    if args.context_bytes and not 64 <= args.context_bytes <= 32000:
        parser.error('context-bytes must be zero or between 64 and 32000')
    if args.context_profile and not args.context_bytes:
        parser.error('context-profile requires context-bytes')
    if args.replay_turns and not 2 <= args.replay_turns <= 100000:
        parser.error('replay-turns must be zero or between 2 and 100000')
    if not 1 <= args.replay_epochs <= 1000:
        parser.error('replay-epochs must be between 1 and 1000')
    if args.replay_contenders and not args.replay_turns:
        parser.error('replay-contenders requires replay-turns')
    if args.report:
        from bench_report import render
        print(render(args.report), end='')
        return
    if args.sweep:
        from bench_sweep import aggregate
        try:
            print(json.dumps(aggregate(args.sweep, include_mixed=not args.sweep_stream_only), indent=2, allow_nan=False))
        except ValueError as exc:
            parser.error(str(exc))
        return
    if args.compare:
        before, after = (json.loads((path / 'metrics.json' if path.is_dir() else path).read_text())
                         for path in args.compare)
        if not before.get('host') or before['host'] != after.get('host'):
            parser.error('host identity or CPU topology differs or is missing')
        if not all(before['host'].get(key) for key in ('hostname', 'kernel_release', 'architecture', 'cpu_model')):
            parser.error('host identity is incomplete')
        before_build, after_build = before.get('build', {}), after.get('build', {})
        scenario = before.get('config', {}).get('scenario')
        generator = {'mixed': 'mixed', 'streaming': 'stream', 'idle_ping': 'ping', 'replay': 'replay'}.get(scenario)
        if not generator:
            parser.error('unknown benchmark scenario')
        for name in ('postgres', 'provider', generator):
            a = before_build.get('binaries', {}).get(name)
            b = after_build.get('binaries', {}).get(name)
            if not a or a != b:
                parser.error(f'{name} binary differs or is missing; refusing incomparable workloads')
        before_config = dict(before.get('config', {}))
        after_config = dict(after.get('config', {}))
        for axis in ('workers', 'synchronous_commit'):
            before_config.pop(axis, None)
            after_config.pop(axis, None)
        if before_config != after_config:
            parser.error('benchmark configurations differ beyond worker/durability axes')
        before_settings = dict(before.get('postgres_settings', {}))
        after_settings = dict(after.get('postgres_settings', {}))
        before_settings.pop('synchronous_commit', None)
        after_settings.pop('synchronous_commit', None)
        if before_settings != after_settings:
            parser.error('PostgreSQL settings differ beyond synchronous_commit')
        print(json.dumps(bench_stats.compare(before, after), indent=2, allow_nan=False))
        return
    caps = bench_discovery.discover()
    if args.discover:
        print(json.dumps(caps, indent=2, sort_keys=True))
        print(f"Allowed CPUs: {caps['affinity']['allowed_cpus']}; perf tier {caps['perf']['tier']}: {caps['perf']['reason'] or 'hardware probe available'}", file=sys.stderr)
        return
    if args.mode == 'full':
        args.idle_pings = True
        args.lock_pings = True
        args.ping_load = True
        args.sessions = 12
        args.provider_delay_us = 0
        args.mixed_sessions = 12
        args.mixed_chunks = 8
        args.mixed_fast_pings = True
        if not args.replay_turns:
            args.replay_turns = 200
            args.replay_contenders = 2
            args.replay_epochs = 5
    elif args.mode == 'profile':
        args.context_bytes = args.context_bytes or 8192
        args.role_profile = True
        args.mixed_sessions = 12
        args.mixed_chunks = 8
    global Cluster, PG, fixture, require
    from runtime_v2 import Cluster, PG, fixture, require
    args.stream = Path(args.stream) if args.stream else args.build / 'bench-stream'
    args.provider = Path(args.provider) if args.provider else args.build / 'fixture-provider'
    args.mixed = Path(args.mixed) if args.mixed else args.build / 'bench-mixed'
    args.replay = (Path(args.replay) if args.replay else args.build / 'bench-replay') if args.replay_turns else None
    args.ping = (Path(args.ping) if args.ping else args.build / 'bench-ping') if args.idle_pings else None
    args.lock_ping = (Path(args.lock_ping) if args.lock_ping else args.build / 'bench-lock-ping') if args.lock_pings else None
    args.dynamic_shm = caps['shared_memory']['dynamic_shared_memory_type']
    fixture_count = (2 if args.workers == 'both' else 1) * (2 if args.sync == 'both' else 1)
    required_gib = 4 * fixture_count + 4 if args.interleaved else 8
    if caps['memory'].get('MemAvailable_bytes', 0) < required_gib * 1024**3:
        parser.error(f'at least {required_gib} GiB available memory is required for the selected fixtures')
    allowed = caps['affinity']['allowed_cpus']
    try:
        pg = core_set(args.pg_cores, allowed) if args.pg_cores else set(caps['affinity']['default_pg_cpus'])
        client = core_set(args.client_cores, allowed) if args.client_cores else set(caps['affinity']['default_client_cpus'])
        if not pg or not client or pg & client:
            raise ValueError('PostgreSQL and client CPU sets must be nonempty and disjoint')
        for group in caps['affinity']['physical_core_groups']:
            if set(group) & pg and set(group) & client:
                raise ValueError('PostgreSQL and client CPU sets share a physical core')
    except ValueError as exc:
        parser.error(str(exc))
    # Turn termination into stack unwinding so the fixture's owned cluster and
    # provider are stopped rather than leaving processes behind.
    def terminate(_signum, _frame):
        raise SystemExit('benchmark terminated')
    signal.signal(signal.SIGTERM, terminate)
    if args.tool_baseline:
        from bench_tool_baseline import run
        run(args, caps, pg, client, cluster_factory)
        return
    for executable in (args.stream, args.provider, args.mixed, *([args.replay] if args.replay else []),
                       *([args.ping] if args.ping else []), *([args.lock_ping] if args.lock_ping else [])):
        if not executable.is_file() or not os.access(executable, os.X_OK):
            parser.error(f'missing executable {executable}; build the opt-in native probes first')
    args.build = args.build.resolve(strict=True)
    args.stream = args.stream.resolve(strict=True)
    args.provider = args.provider.resolve(strict=True)
    args.mixed = args.mixed.resolve(strict=True)
    if args.replay:
        args.replay = args.replay.resolve(strict=True)
    if args.ping:
        args.ping = args.ping.resolve(strict=True)
    if args.lock_ping:
        args.lock_ping = args.lock_ping.resolve(strict=True)
    args.history_data = args.history_metadata = None
    if args.history_mib:
        from bench_history import prepare
        args.history_data, args.history_metadata = prepare(args.build, args.history_mib)
    args.capabilities = caps
    args.host = dict(caps['host'], memory_total=caps['memory'].get('MemTotal_bytes'),
                     physical_core_groups=caps['affinity']['physical_core_groups'])
    commit_file = args.build / 'source-commit.txt'
    args.build_manifest = {
        'source_commit': commit_file.read_text().strip() if commit_file.is_file() else None,
        'source_tree_clean': 'unknown',
        'binaries': {'harness': binary_sha256(args.build / 'harness.so'),
                     'postgres': binary_sha256(PG / 'postgres'),
                     'stream': binary_sha256(args.stream), 'mixed': binary_sha256(args.mixed),
                     'provider': binary_sha256(args.provider)}}
    if args.replay:
        args.build_manifest['binaries']['replay'] = binary_sha256(args.replay)
    if args.ping:
        args.build_manifest['binaries']['ping'] = binary_sha256(args.ping)
    if args.lock_ping:
        args.build_manifest['binaries']['lock_ping'] = binary_sha256(args.lock_ping)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix='stream-', dir=args.output_dir)).resolve()
    dump(directory / 'capabilities.json', caps)
    dump(directory / 'build.json', args.build_manifest)
    print(f"Capabilities: perf tier {caps['perf']['tier']}, "
          f"PG CPUs {sorted(pg)}, client CPUs {sorted(client)}, "
          f"/dev/shm available {caps['shared_memory']['available_bytes']} bytes", flush=True)
    print(f'Run directory: {directory}', flush=True)
    workers = ('single', 'split') if args.workers == 'both' else (args.workers,)
    syncs = ('on', 'off') if args.sync == 'both' else (args.sync,)
    if args.interleaved:
        run_interleaved(args, directory, workers, syncs, pg, client)
        print('Completed unqualified interleaved streaming diagnostic only; full battery absent.')
        return
    points = ((sessions, delay) for delay in args.sweep_delays_us for sessions in args.sweep_sessions) \
        if args.diagnostic_sweep else [(args.sessions, args.provider_delay_us)]
    for sessions, delay in points:
        args.sessions, args.provider_delay_us = sessions, delay
        for worker in workers:
            for sync in syncs:
                print(f'Running streaming: {worker}, synchronous_commit={sync}, sessions={sessions}, delay_us={delay}', flush=True)
                run_case(args, directory, worker, sync, pg, client)
    from bench_report import render
    report_text = render(directory)
    (directory / 'report.md').write_text(report_text)
    print(f'Completed {args.mode} run; report written to {directory / "report.md"}', flush=True)


if __name__ == '__main__':
    main()
