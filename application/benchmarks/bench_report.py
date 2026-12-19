#!/usr/bin/env python3
"""Render diagnostic benchmark artifacts without inferring missing profiles."""
import json
from pathlib import Path

from bench_stats import describe, percentile


def _cell(value):
    return str(value).replace('|', '\\|').replace('\n', ' ')


def render(directory):
    directory = Path(directory)
    paths = (sorted(directory.glob('*/metrics.json')) + sorted(directory.glob('*/idle/metrics.json')) +
             sorted(directory.glob('*/mixed/metrics.json')) + sorted(directory.glob('*/replay/metrics.json')))
    if not paths:
        raise ValueError('no diagnostic metrics found in run directory')
    lines = ['# Benchmark diagnostic report', '',
             'Epochs are independent samples; the frequency heuristic is not a thermal throttle counter. '
             'Earlier diagnostic artifacts may have conservatively marked every epoch false; inspect their telemetry. '
             'These runs do not establish full benchmark qualification.', '',
             '| Case | Metric | Unit | n | Mean | Stddev | CV % | Min | p50 | p90 | p95 | p99 | p99.9 | Max | 95% bootstrap CI | Frequency-heuristic pass |',
             '|:---|:---|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|:---|']
    qualifications = []
    for path in paths:
        data = json.loads(path.read_text())
        case = str(path.parent.relative_to(directory))
        qualifications.append((case, data.get('qualification', 'missing qualification')))
        for name, metric in sorted(data.get('metrics', {}).items()):
            epochs = metric.get('epochs', [])
            if not epochs:
                continue
            summary = describe([e['value'] for e in epochs])
            valid = sum(e.get('thermal_valid') is True for e in epochs)
            sd = 'unavailable' if summary['stddev'] is None else f"{summary['stddev']:.6g}"
            cv = 'unavailable' if summary['cv_percent'] is None else f"{summary['cv_percent']:.3g}"
            lo, hi = summary['mean_ci95']
            ci = 'unavailable' if summary['n'] < 2 else f'[{lo:.6g}, {hi:.6g}]'
            ranks = ' | '.join(f"{summary[key]:.6g}" for key in ('min', 'p50', 'p90', 'p95', 'p99', 'p99_9', 'max'))
            lines.append(f"| {_cell(case)} | {_cell(name)} | {_cell(metric.get('unit', 'unknown'))} | "
                         f"{summary['n']} | {summary['mean']:.6g} | {sd} | {cv} | {ranks} | {ci} | {valid}/{len(epochs)} |")
    lines.extend(['', '## Qualification', ''])
    lines.extend(f'- **{_cell(case)}:** {_cell(reason)}' for case, reason in qualifications)
    locks = sorted(directory.glob('*/lock-ping/result.json'))
    if locks:
        lines.extend(['', '## Held-row-lock diagnostic', '',
                      '| Case | Cohort | Pongs | Censored | p50 ns | p95 ns | p99 ns | p99.9 ns | Max RTT ns | Max jitter ns | Censor lower bound ns |',
                      '|:---|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|'])
        for path in locks:
            data = json.loads(path.read_text())
            samples = data['samples']
            burst = bool(data.get('ping_pattern'))
            cohorts = (('burst', False), ('wake', True)) if burst else (('legacy', None),)
            jitter = [abs(b['value_ns'] - a['value_ns']) for a, b in zip(samples, samples[1:])
                      if a['status'] == b['status'] == 'pong' and
                      (not burst or (not a['wake'] and not b['wake']))]
            for name, wake in cohorts:
                selected = [s for s in samples if not burst or s['wake'] == wake]
                ordered = sorted(s['value_ns'] for s in selected if s['status'] == 'pong')
                censored = [s['value_ns'] for s in selected if s['status'] == 'censored']
                ranks = [f'{percentile(ordered, rank):.0f}' if ordered else 'unavailable'
                         for rank in (.5, .95, .99, .999)]
                max_jitter = max(jitter) if jitter and name != 'wake' else 'unavailable'
                lines.append(f"| {_cell(path.parent.relative_to(directory))} | {name} | {len(ordered)} | {len(censored)} | "
                             f"{' | '.join(ranks)} | {ordered[-1] if ordered else 'unavailable'} | "
                             f"{max_jitter} | {max(censored) if censored else 'none'} |")
        lines.extend(['', 'Censored values are lower bounds and are excluded from completed-RTT summaries. '
                      'Burst jitter uses neighboring non-wake Pongs only. Each row is diagnostic.'])
    role_profiles = sorted(directory.glob('**/role-profile/result.json'))
    if role_profiles:
        lines.extend(['', '## System `perf` CPU Profiling & Subsystem Breakdown', ''])
        for rp_path in role_profiles:
            rel = rp_path.parent.parent.relative_to(directory)
            rp = json.loads(rp_path.read_text())
            lines.append(f'### `{_cell(rel)}`')
            lines.append('')
            any_perf = False
            for inst in rp.get('instances', []):
                summary = inst.get('summary')
                if not inst.get('available') or not summary or not summary.get('available'):
                    continue
                any_perf = True
                role = inst.get('role', 'unknown')
                pid = inst.get('pid', '?')
                event = inst.get('event', 'unknown')
                callgraph = inst.get('callgraph')
                cg_note = f', callgraph `{_cell(callgraph)}`' if callgraph else ''
                total = summary['total_samples']
                without = inst.get('folded', {}).get('samples_without_stacks', 0)
                dropped = f', {without} without stacks' if without else ''
                lines.append(f"**Role:** `{_cell(role)}` (PID {pid}, event `{_cell(event)}`{cg_note}, {total} stack samples{dropped})")
                lines.append('')
                inclusive = {s['name']: s for s in summary.get('inclusive_subsystems', [])}
                if inclusive:
                    lines.append('| Subsystem | Self Samples | Self % | Inclusive % |')
                    lines.append('|:---|---:|---:|---:|')
                    for sub in summary.get('subsystems', []):
                        inc = inclusive.get(sub['name'], {}).get('percent', 0.0)
                        lines.append(f"| {_cell(sub['name'])} | {sub['samples']} | {sub['percent']:.2f}% | {inc:.2f}% |")
                else:
                    lines.append('| Subsystem | Self Samples | Self % |')
                    lines.append('|:---|---:|---:|')
                    for sub in summary.get('subsystems', []):
                        lines.append(f"| {_cell(sub['name'])} | {sub['samples']} | {sub['percent']:.2f}% |")
                lines.append('')
                lines.append('| Top Leaf Symbol (self) | Samples | Self % |')
                lines.append('|:---|---:|---:|')
                for sym in summary.get('top_symbols', [])[:10]:
                    lines.append(f"| `{_cell(sym['symbol'])}` | {sym['samples']} | {sym['percent']:.2f}% |")
                lines.append('')
            if not any_perf:
                reasons = sorted({inst.get('reason', 'unavailable') for inst in rp.get('instances', []) if inst.get('reason')})
                lines.append(f"No `perf` samples captured: {_cell('; '.join(reasons) or 'unavailable')}.")
                lines.append('')
    else:
        lines.extend(['', '## Profiling coverage', '',
                      'No per-role `perf` captures were present in this run directory. '
                      'Run with `--mode profile` to collect system `perf` subsystem rankings and PG internal deltas.', ''])

    telemetries = sorted(directory.glob('*/telemetry.json')) + sorted(directory.glob('*/mixed/telemetry.json'))
    wal_rows = []
    for t_path in telemetries:
        tdata = json.loads(t_path.read_text())
        pg_val = tdata.get('delta', {}).get('postgres', {}).get('value', {})
        wal = pg_val.get('wal', {})
        if wal.get('available') and wal.get('counters'):
            counters = wal['counters']
            # In PostgreSQL 19, WAL write/fsync counts and times live in pg_stat_io (object='wal').
            wal_fsyncs = wal_fsync_ms = 0
            io_val = pg_val.get('io', {})
            if io_val.get('available'):
                for row in io_val.get('rows', []):
                    if row.get('key', {}).get('object') == 'wal':
                        c = row.get('counters', {})
                        if c.get('fsyncs', {}).get('available'):
                            wal_fsyncs += int(c['fsyncs']['value'])
                        if c.get('fsync_time', {}).get('available'):
                            wal_fsync_ms += float(c['fsync_time']['value'])
            wal_rows.append((str(t_path.parent.relative_to(directory)), counters, wal_fsyncs, wal_fsync_ms))
    if wal_rows:
        lines.extend(['## PostgreSQL WAL Deltas', '',
                      '| Case | WAL records | WAL bytes | FPIs | WAL buffers full | PG19 WAL fsyncs | PG19 WAL fsync ms |',
                      '|:---|---:|---:|---:|---:|---:|---:|'])
        for case_name, counters, fsyncs, fsync_ms in wal_rows:
            def _val(k):
                v = counters.get(k, {})
                return v.get('value', 'n/a') if v.get('available') else 'n/a'
            lines.append(f"| {_cell(case_name)} | {_val('wal_records')} | {_val('wal_bytes')} | "
                         f"{_val('wal_fpi')} | {_val('wal_buffers_full')} | {fsyncs} | {fsync_ms:.2f} |")
        lines.append('')
    return '\n'.join(lines)
