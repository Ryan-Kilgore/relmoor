#!/usr/bin/env python3
"""Aggregate saved quick diagnostic case directories into JSON, not qualification.

Pass case directories containing metrics.json; a streaming case's mixed/metrics.json
is included when present. Individual mixed directories can also be supplied.
"""
import argparse
import json
import math
from pathlib import Path

from bench_stats import describe


REQUIRED_CONFIG = ('scenario', 'workers', 'synchronous_commit', 'sessions',
                   'provider_delay_us', 'provider_frames', 'provider_frame_bytes',
                   'warm_seconds', 'epoch_seconds', 'epochs', 'pg_cpus', 'client_cpus')
VARIABLES = {'sessions', 'provider_delay_us', 'workers', 'synchronous_commit'}
EXPECTED = {
    'streaming': ('bytes_per_second', 'completions_per_second', 'events_per_second',
                  'ttft_ns_p95', 'interdelta_ns_p95'),
    'mixed': ('stream_bytes_per_second', 'tool_bytes_per_second',
              'stream_completions_per_second', 'tool_completions_per_second',
              'ttft_ns_p95', 'interdelta_ns_p95', 'dispatch_ns_p95',
              'settlement_ns_p95', 'turn_ns_p95', 'ping_ns_p95'),
}
STREAM_V2 = ('durable_bytes_per_second', 'preview_bytes_per_second', 'preview_events_per_second',
             'completions_per_second', 'events_per_second', 'durable_final_ns_p95', 'preview_ttft_ns_p95',
             'preview_gap_ns_p95', 'preview_jitter_ns_p95')
MIXED_V2 = ('stream_bytes_per_second', 'tool_bytes_per_second', 'preview_bytes_per_second',
            'preview_events_per_second', 'stream_completions_per_second', 'tool_completions_per_second',
            'preview_ttft_ns_p95', 'preview_interdelta_ns_p95', 'stream_final_ns_p95', 'tool_final_ns_p95',
            'dispatch_ns_p95', 'settlement_ns_p95', 'turn_ns_p95', 'ping_ns_p95')


def number(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value)


def load(path):
    try:
        data = json.loads(path.read_text(), parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))
        if not isinstance(data, dict) or data.get('schema_version') != 1:
            raise ValueError('unsupported metrics schema')
        config = data['config']
        if not isinstance(config, dict) or any(k not in config or config[k] is None for k in REQUIRED_CONFIG):
            raise ValueError('missing required configuration metadata')
        if config['scenario'] not in EXPECTED or config['workers'] not in ('single', 'split') or config['synchronous_commit'] not in ('on', 'off'):
            raise ValueError('unsupported scenario or worker/sync configuration')
        for key in ('sessions', 'provider_frames', 'provider_frame_bytes', 'epochs'):
            if type(config[key]) is not int or config[key] <= 0:
                raise ValueError(f'invalid {key}')
        if type(config['provider_delay_us']) is not int or config['provider_delay_us'] < 0:
            raise ValueError('invalid provider_delay_us')
        for key in ('warm_seconds', 'epoch_seconds'):
            if not number(config[key]) or config[key] <= 0:
                raise ValueError(f'invalid {key}')
        for key in ('pg_cpus', 'client_cpus'):
            if not isinstance(config[key], list) or not config[key] or any(type(x) is not int or x < 0 for x in config[key]):
                raise ValueError(f'invalid {key}')
        for key in ('host', 'build', 'postgres_settings', 'metrics'):
            if not isinstance(data[key], dict) or not data[key]:
                raise ValueError(f'missing {key} metadata')
        if not isinstance(data.get('qualification'), str) or not data['qualification'].strip():
            raise ValueError('missing qualification metadata')
        if not isinstance(data.get('unavailable'), dict):
            raise ValueError('missing unavailable metadata')
        return data
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise ValueError(f'{path}: {exc}') from exc


def summarize(path, data):
    metrics = data['metrics']
    results = {}
    missing = {}
    expected_epochs = data['config']['epochs']
    config = data['config']
    scenario = config['scenario']
    expected = {'streaming': STREAM_V2, 'mixed': MIXED_V2}[scenario] \
        if config.get('wire') == 'harness' else EXPECTED[scenario]
    for name in sorted(set(metrics) | set(expected)):
        if name not in metrics:
            missing[name] = data['unavailable'].get(name, 'metric absent')
            continue
        metric = metrics[name]
        if not isinstance(metric, dict) or not isinstance(metric.get('unit'), str) or not metric['unit'] or metric.get('direction') not in ('higher', 'lower') or not isinstance(metric.get('epochs'), list):
            raise ValueError(f'{path}: invalid metric {name}')
        epochs = metric['epochs']
        if len(epochs) > expected_epochs:
            raise ValueError(f'{path}: too many epochs for {name}')
        for epoch in epochs:
            if not isinstance(epoch, dict) or not number(epoch.get('value')) or epoch.get('thermal_valid') not in (True, False, None) or (epoch.get('thermal_valid') is not None and type(epoch['thermal_valid']) is not bool):
                raise ValueError(f'{path}: invalid epoch for {name}')
        values = [epoch['value'] for epoch in epochs]
        results[name] = {'unit': metric['unit'], 'direction': metric['direction'],
                         'n': len(values), 'expected_n': expected_epochs,
                         'missing_n': expected_epochs - len(values),
                         'frequency_heuristic_pass_n': sum(e.get('thermal_valid') is True for e in epochs),
                         'frequency_heuristic_unknown_n': sum(e.get('thermal_valid') is None for e in epochs),
                         'summary': describe(values) if values else None}
    return results, missing


def aggregate(directories, include_mixed=True):
    paths = []
    for directory in directories:
        directory = Path(directory)
        if not directory.is_dir() or not (directory / 'metrics.json').is_file():
            raise ValueError(f'{directory}: expected a case directory containing metrics.json')
        paths.append(directory / 'metrics.json')
        if include_mixed and (directory / 'mixed' / 'metrics.json').is_file():
            paths.append(directory / 'mixed' / 'metrics.json')
    seen_paths, seen_points, compatibility = set(), set(), {}
    observations = []
    for path in paths:
        resolved = path.resolve()
        if resolved in seen_paths:
            raise ValueError(f'{path}: duplicate case')
        seen_paths.add(resolved)
        data = load(path)
        config = data['config']
        group = (config['scenario'], config['workers'], config['synchronous_commit'])
        point = group + (config['sessions'], config['provider_delay_us'])
        if point in seen_points:
            raise ValueError(f'{path}: duplicate scenario/worker/sync/session/cadence point')
        seen_points.add(point)
        # Exact match avoids silently combining distinct payloads, epochs, hosts,
        # builds, CPU placement, or PG settings into a purported sweep.
        signature = {'config': {k: v for k, v in config.items() if k not in VARIABLES},
                     'host': data['host'], 'build': data['build'],
                     'postgres_settings': data['postgres_settings']}
        if group in compatibility and compatibility[group] != signature:
            raise ValueError(f'{path}: incompatible metadata within {group}')
        compatibility[group] = signature
        metrics, missing = summarize(path, data)
        observations.append({'case': str(path.parent), 'scenario': group[0], 'workers': group[1],
                             'synchronous_commit': group[2], 'offered_sessions': config['sessions'],
                             'provider_delay_us': config['provider_delay_us'],
                             'qualification': data['qualification'],
                             'host_conditions_valid': data.get('host_conditions_valid'),
                             'metrics': metrics, 'missing_metrics': missing,
                             'unavailable': data['unavailable']})
    observations.sort(key=lambda x: (x['scenario'], x['workers'], x['synchronous_commit'],
                                     x['offered_sessions'], x['provider_delay_us']))
    return {'schema_version': 1, 'diagnostic_only': True, 'qualified': False,
            'interpretation': 'Independent epoch summaries, not a qualified benchmark. No saturation knee or causal attribution is inferred; throughput alone does not establish either. Frequency checks are heuristic, not thermal throttle counters.',
            'observations': observations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', nargs='+', help='saved case directories containing metrics.json')
    parser.add_argument('--stream-only', action='store_true', help='exclude mixed phases within streaming cases')
    args = parser.parse_args()
    try:
        print(json.dumps(aggregate(args.cases, include_mixed=not args.stream_only), indent=2, allow_nan=False))
    except (ValueError, TypeError) as exc:
        parser.exit(2, f'{parser.prog}: {exc}\n')


if __name__ == '__main__':
    main()
