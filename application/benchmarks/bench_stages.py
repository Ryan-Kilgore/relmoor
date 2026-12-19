#!/usr/bin/env python3
"""Summarize archived stream-delta and ACK phase TSV captures.

Marker IDs and ACK keys are local to each capture. Timings measure the
instrumented fixture that produced the file.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path


STREAM = ('lane', 'frame', 'batch_frames', 'aggregation_ns', 'transaction_ns',
          'replay_ns', 'transport_ns', 'delivery_ns', 'commit_turn', 'enqueue_turn')
ACK_PHASES = ('setup', 'input', 'spi', 'reply_teardown', 'commit')
ACK = ('pid', 'result', 'valid', 'stage', 'start_ns', 'end_ns',
       *(f'{phase}_wall_ns' for phase in ('total', *ACK_PHASES)),
       *(f'{phase}_cpu_ns' for phase in ('total', *ACK_PHASES)), 'session', 'sequence')


def percentile(values, rank):
    ordered = sorted(values)
    return ordered[(len(ordered) * rank + 99) // 100 - 1]


def stats(values):
    if not values:
        return {'samples': 0}
    return {'samples': len(values), 'sum_ns': sum(values),
            **{f'p{p}_ns': percentile(values, p) for p in (50, 95, 99, 100)}}


def rows(path, header):
    with path.open(newline='') as source:
        reader = csv.DictReader(source, delimiter='\t')
        if reader.fieldnames != list(header):
            raise ValueError(f'{path}: unexpected header: {reader.fieldnames!r}')
        for line, row in enumerate(reader, 2):
            if None in row or any(value is None for value in row.values()):
                raise ValueError(f'{path}:{line}: malformed row')
            yield line, row


def numbers(path, line, row, fields):
    try:
        result = {field: int(row[field]) for field in fields}
    except ValueError as error:
        raise ValueError(f'{path}:{line}: invalid integer') from error
    if any(value < 0 for value in result.values()):
        raise ValueError(f'{path}:{line}: negative value')
    return result


def stream(path, mode):
    phases = ('aggregation', 'transaction', 'replay', 'transport')
    fields = [f'{phase}_ns' for phase in (*phases, 'delivery')]
    samples, keys = [], set()
    for line, row in rows(path, STREAM):
        value = numbers(path, line, row, STREAM)
        key = (value['lane'], value['frame'])
        if key in keys or value['lane'] >= 4 or value['frame'] >= 160:
            raise ValueError(f'{path}:{line}: duplicate or out-of-range fixture marker {key}')
        keys.add(key)
        if not value['batch_frames'] or not value['commit_turn'] or not value['enqueue_turn']:
            raise ValueError(f'{path}:{line}: missing batch or turn')
        if mode == 'single' and value['commit_turn'] > value['enqueue_turn']:
            raise ValueError(f'{path}:{line}: invalid single-worker turn order')
        if sum(value[f'{phase}_ns'] for phase in phases) != value['delivery_ns']:
            raise ValueError(f'{path}:{line}: stage durations do not span delivery')
        samples.append(value)
    return {'schema': 'networking_delta_profile', 'mode': mode,
            'coverage': {'matched_rows': len(samples), 'distinct_fixture_markers': len(keys),
                         'expected_rows': None,
                         'note': 'Only delivered, matched fixture markers appear in this TSV; it cannot reveal omitted requests. Expected count must come from the workload.'},
            'durations': {field: stats([v[field] for v in samples]) for field in fields},
            'boundaries': {'start': 'provider parsed-delta callback',
                           'transaction': 'whole delta persistence call, including commit; not SPI alone',
                           'replay_end': 'controller send accepted' if mode == 'single' else 'replay IPC consumed, before actual controller send',
                           'end': 'bridge delivery',
                           'clock': 'CLOCK_MONOTONIC; durations computed by capture'},
            'gaps': ['provider socket receive and parsing precede the first timestamp',
                     'IPC is not independently timed', 'SQL/SPI and commit are not separated',
                     'QUIC socket transmission is not independently timed',
                     'split replay-to-bridge includes controller enqueue as well as transport' if mode == 'split' else 'accepted send is not proof of socket transmission',
                     'fixture marker lane/frame is capture-local, not a general request ID']}


def ack(path):
    numeric = tuple(field for field in ACK if field != 'session')
    valid, rejected, keys = [], Counter(), Counter()
    for line, row in rows(path, ACK):
        value = numbers(path, line, row, numeric)
        if value['valid'] not in (0, 1):
            raise ValueError(f'{path}:{line}: invalid validity flag')
        if not value['valid']:
            rejected[f"result={value['result']},stage={value['stage']}"] += 1
            continue
        if value['result'] or value['stage'] != 6 or value['end_ns'] < value['start_ns']:
            raise ValueError(f'{path}:{line}: inconsistent valid sample')
        if row['session'] == '-' or not value['sequence']:
            rejected['missing correlation key'] += 1
            continue
        for clock in ('wall', 'cpu'):
            total = value[f'total_{clock}_ns']
            if sum(value[f'{phase}_{clock}_ns'] for phase in ACK_PHASES) != total:
                raise ValueError(f'{path}:{line}: invalid {clock} phase accounting')
        if value['end_ns'] - value['start_ns'] != value['total_wall_ns']:
            raise ValueError(f'{path}:{line}: invalid wall bounds')
        keys[(value['pid'], row['session'], value['sequence'])] += 1
        valid.append(value)
    fields = [f'{phase}_{clock}_ns' for clock in ('wall', 'cpu')
              for phase in ('total', *ACK_PHASES)]
    return {'schema': 'ack_phase_profile',
            'coverage': {'rows': len(valid) + sum(rejected.values()), 'valid_correlated_rows': len(valid),
                         'rejected': dict(rejected), 'distinct_keys': len(keys),
                         'keys_with_multiple_rows': sum(count > 1 for count in keys.values()),
                         'note': 'Key is PID, session and sequence within this capture; repeated keys may be retries and are retained.'},
            'durations': {field: stats([v[field] for v in valid]) for field in fields},
            'boundaries': {'start': 'ACK worker interposition entry', 'end': 'ACK worker interposition return',
                           'spi': 'typed SPI call including planning and execution',
                           'commit': 'fixture commit hooks', 'clock': 'CLOCK_MONOTONIC and CLOCK_THREAD_CPUTIME_ID'},
            'gaps': ['ACK samples are not provider inference samples', 'provider receive/parse, IPC and QUIC send are outside this span',
                     'setup and reply_teardown each combine disjoint intervals',
                     'capture does not provide an end-to-end request boundary']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=('stream', 'ack'))
    parser.add_argument('capture', type=Path)
    parser.add_argument('--mode', choices=('single', 'split'), help='required for stream captures')
    args = parser.parse_args()
    if (args.kind == 'stream') != (args.mode is not None):
        parser.error('--mode is required only for stream captures')
    try:
        result = stream(args.capture, args.mode) if args.kind == 'stream' else ack(args.capture)
    except (OSError, ValueError) as error:
        parser.exit(2, f'{parser.prog}: {error}\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
