#!/usr/bin/env python3
"""Capture opt-in system-perf samples from an existing workload PID.

This is a profiling pass only. It does not launch or time a workload. Run it
alongside an already-warmed benchmark PID; never use it in timing passes. The
output directory receives capability JSON, perf.data, a symbol report and
folded user-space stacks when perf access succeeds. Unavailable perf or attach
errors are recorded rather than replaced by invented measurements.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile
import time

import bench_discovery


def fold(perf, data, output):
    command = [perf, 'script', '-i', str(data)]
    stacks = Counter()
    frames = []
    samples = 0
    samples_without_stacks = 0
    in_sample = False
    errors = tempfile.TemporaryFile(mode='w+t')
    process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=errors, text=True)
    def flush():
        nonlocal samples, samples_without_stacks, in_sample
        if frames:
            stacks[';'.join(reversed(frames))] += 1
            samples += 1
            frames.clear()
        elif in_sample:
            samples_without_stacks += 1
        in_sample = False
    for line in process.stdout:
        if not line.strip():
            flush()
        elif line[0].isspace():
            # perf script frame syntax: address symbol+offset (DSO).
            match = re.match(r'^\s*[0-9a-fA-F]+\s+(.+?)\s+\(([^()]*)\)\s*$', line)
            if match:
                symbol = re.sub(r'\+0x[0-9a-fA-F]+$', '', match.group(1))
                frames.append((match.group(2) + '!' + symbol).replace(';', ':'))
        else:
            flush()
            in_sample = True
    flush()
    code = process.wait()
    process.stdout.close()
    errors.seek(0)
    error = errors.read()
    errors.close()
    if code:
        return {'available': False, 'reason': error.strip() or f'perf script exited {code}'}
    if not samples:
        return {'available': False, 'reason': 'perf script produced no parseable call stacks',
                'samples_without_stacks': samples_without_stacks}
    with output.open('w') as f:
        for stack, count in sorted(stacks.items()):
            f.write(f'{stack} {count}\n')
    return {'available': True, 'samples_with_stacks': samples,
            'samples_without_stacks': samples_without_stacks, 'distinct_stacks': len(stacks)}


def classify_dso(dso, symbol=''):
    name = Path(dso).name.lower() if dso else ''
    if 'harness.so' in name:
        return 'harness.so'
    if name == 'postgres' or 'postgres' in name or 'plpgsql' in name:
        return 'postgres'
    if 'ngtcp2' in name:
        return 'libngtcp2'
    if 'curl' in name:
        return 'libcurl'
    if 'crypto' in name or 'ssl' in name:
        return 'libcrypto/ssl'
    if 'protobuf' in name:
        return 'libprotobuf'
    if 'libc' in name or 'libstdc++' in name or 'libm.' in name or 'libgcc' in name:
        return 'libc/libstdc++'
    if 'vmlinux' in name or name.startswith('[kernel'):
        return 'kernel'
    return name or 'other'


def summarize_folded(folded_path, top_n=15):
    """Aggregate self (leaf) and inclusive subsystem counts and top leaf symbols from folded stacks."""
    path = Path(folded_path)
    if not path.is_file():
        return {'available': False, 'reason': 'folded stacks file missing'}
    subsystems = Counter()
    inclusive_subsystems = Counter()
    leaves = Counter()
    total = 0
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        stack, _, raw_count = line.rpartition(' ')
        if not stack or not raw_count.isdigit():
            continue
        count = int(raw_count)
        frames = stack.split(';')
        leaf = frames[-1]
        dso, _, symbol = leaf.partition('!')
        subsystems[classify_dso(dso, symbol)] += count
        seen_subsystems = set()
        for frame in frames:
            fdso, _, fsym = frame.partition('!')
            seen_subsystems.add(classify_dso(fdso, fsym))
        for sub in seen_subsystems:
            inclusive_subsystems[sub] += count
        leaves[leaf] += count
        total += count
    if not total:
        return {'available': False, 'reason': 'no samples in folded stacks'}
    return {
        'available': True,
        'total_samples': total,
        'subsystems': [
            {'name': name, 'samples': count, 'percent': round(100.0 * count / total, 2)}
            for name, count in subsystems.most_common()
        ],
        'inclusive_subsystems': [
            {'name': name, 'samples': count, 'percent': round(100.0 * count / total, 2)}
            for name, count in inclusive_subsystems.most_common()
        ],
        'top_symbols': [
            {'symbol': sym, 'samples': count, 'percent': round(100.0 * count / total, 2)}
            for sym, count in leaves.most_common(top_n)
        ],
    }


def capture(pid, duration, directory, callgraph=None):
    directory.mkdir(parents=True, exist_ok=False)
    caps = bench_discovery.discover()
    (directory / 'capabilities.json').write_text(json.dumps(caps, indent=2, sort_keys=True) + '\n')
    callgraph = callgraph or caps['perf']['callgraph']
    result = {'pid': pid, 'duration_requested_s': duration, 'tier': caps['perf']['tier'],
              'callgraph': callgraph, 'available': False}
    perf = caps['perf']['path']
    if caps['perf']['tier'] == 3 or not perf:
        result['reason'] = caps['perf']['reason']
    else:
        data = directory / 'perf.data'
        event, command = bench_discovery.perf_record_command(caps['perf'], pid, data, callgraph=callgraph)
        result['command'] = command
        started = time.monotonic_ns()
        with (directory / 'perf-record.log').open('w') as log:
            process = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=log)
            try:
                process.wait(timeout=duration)
            except subprocess.TimeoutExpired:
                process.send_signal(signal.SIGINT)
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
        result['elapsed_ns'] = time.monotonic_ns() - started
        log_text = (directory / 'perf-record.log').read_text(errors='replace').strip()
        # perf exits 130 after SIGINT on some versions, 0 on others.
        if process.returncode not in (0, 130, -signal.SIGINT) or not data.exists() or not data.stat().st_size:
            result['reason'] = log_text or f'perf record exited {process.returncode}'
        else:
            report = subprocess.run([perf, 'report', '--stdio', '--no-children', '--sort', 'comm,dso,symbol',
                                     '-i', str(data)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            (directory / 'symbols.txt').write_text(report.stdout)
            if report.returncode:
                result['reason'] = report.stderr.strip() or f'perf report exited {report.returncode}'
            else:
                result['available'] = True
                result['event'] = event
                result['folded'] = fold(perf, data, directory / 'stacks.folded')
                if result['folded']['available']:
                    result['summary'] = summarize_folded(directory / 'stacks.folded')
                else:
                    result['reason'] = result['folded']['reason']
    (directory / 'result.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pid', type=int, required=True)
    parser.add_argument('--duration', type=float, required=True)
    parser.add_argument('--output-dir', type=Path, required=True)
    parser.add_argument('--callgraph', choices=('fp', 'dwarf,8192'), help='override discovered callgraph mode')
    args = parser.parse_args()
    if args.pid <= 0 or not 0 < args.duration < float('inf'):
        parser.error('PID and duration must be positive and finite')
    result = capture(args.pid, args.duration, args.output_dir, args.callgraph)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
