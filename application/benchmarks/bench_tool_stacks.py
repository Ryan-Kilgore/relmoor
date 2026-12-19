"""Join monotonic perf samples to audited SDK/provider edges and bound them by transaction stacks."""
from bisect import bisect_right
from collections import Counter, defaultdict
import csv
from html import escape
import json
from pathlib import Path
import re
import subprocess
import zlib

ROOTS = {
    'Admission': {'harness_session_command', 'command_tx'},
    'Inference and offer': {'harness_commit_final', 'final_tx'},
    'Settlement': {'harness_tool_ingest', 'execute_ingest'},
    'Terminal inference': {'harness_commit_final', 'final_tx'},
}


def windows(directory):
    with (directory / 'http.csv').open() as stream:
        requests = [(int(r['request_read_ns']), int(r['terminal_send_start_ns'])) for r in csv.DictReader(stream)]
    arrivals = [t[0] for t in requests]
    result = []
    with (directory / 'turns.csv').open() as stream:
        for row in csv.DictReader(stream):
            start, admitted, dispatched, submitted, end = (int(row[k]) for k in
                ('start_ns', 'admitted_ns', 'dispatch_ns', 'submitted_ns', 'finished_ns'))
            calls = requests[bisect_right(arrivals, start):bisect_right(arrivals, end)]
            if len(calls) != 2:
                raise ValueError('expected two provider requests per signed turn')
            result.extend([(start, admitted, 'Admission'), (calls[0][1], dispatched, 'Inference and offer'),
                           (submitted, calls[1][0], 'Settlement'), (calls[1][1], end, 'Terminal inference')])
    return sorted(result)


def samples(stream):
    current = None
    frames = []
    header = re.compile(r'^\s*(\d+)\.(\d{9}):\s+(\d+)\s+(\S+):\s*$')
    frame = re.compile(r'^\s+[0-9a-f]+\s+(.+)\s+\((.+)\)$')
    for line in stream:
        if match := header.match(line):
            if current is not None:
                yield current, period, event, frames
            current = int(match[1]) * 1_000_000_000 + int(match[2])
            period, event = int(match[3]), match[4]
            frames = []
        elif match := frame.match(line):
            frames.append((match[1].strip(), Path(match[2]).name))
    if current is not None:
        yield current, period, event, frames


def flamegraphs(directory, stacks):
    # Each panel normalizes widths to the number of classified samples in that phase.
    graphs = {}
    for phase, folded in stacks.items():
        counts = Counter()
        children = defaultdict(set)
        for stack, count in folded.items():
            for index in range(len(stack)):
                parent = stack[:index]
                child = stack[:index + 1]
                children[parent].add(child)
                counts[child] += count
        graphs[phase] = counts, children
    depth = max(len(stack) for counted in stacks.values() for stack in counted)
    width, cell, row_height = 1800, 450, 18
    height = 64 + depth * row_height
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}">',
           '<style>text{font-family:system-ui,sans-serif;font-size:11px}.heading{font-size:15px;font-weight:bold}</style>',
           f'<rect width="{width}" height="{height}" fill="white"/>']
    for column, (phase, folded) in enumerate(stacks.items()):
        counts, children = graphs[phase]
        total = sum(folded.values())
        left = column * cell + 4
        svg.append(f'<text class="heading" x="{left}" y="21">{escape(phase)}</text>')
        svg.append(f'<text x="{left}" y="40">{total:,} on-CPU samples</text>')

        def draw(parent, start):
            for node in sorted(children[parent]):
                span = counts[node] * (cell - 8) / total
                y = height - len(node) * row_height
                label = node[-1]
                hue = 12 + (zlib.crc32(label.encode()) % 42)
                svg.append(f'<g><title>{escape(label)} — {counts[node]} samples ({100 * counts[node] / total:.2f}%)</title>'
                           f'<rect x="{start:.2f}" y="{y}" width="{span:.3f}" height="{row_height-1}" '
                           f'fill="hsl({hue} 80% 72%)"/></g>')
                if span > 45:
                    # Clip exact glyph widths rather than letting text spill into adjacent stacks.
                    svg.append(f'<svg x="{start:.2f}" y="{y}" width="{span:.2f}" height="{row_height}">'
                               f'<text x="2" y="13">{escape(label)}</text></svg>')
                if span >= .5:
                    draw(node, start)
                start += span
        draw((), left)
    (directory / 'write-stacks.svg').write_text('\n'.join([*svg, '</svg>']))


def summarize(perf, directory, times):
    intervals = windows(directory)
    starts = [r[0] for r in intervals]
    stacks = {phase: Counter() for phase in ROOTS}
    window_counts = Counter()
    total = 0
    periods = Counter()
    events = set()
    cmd = [perf, 'script', '--ns', '--time', times, '-F', 'time,event,period,ip,sym,dso', '-i', directory/'perf.data']
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True) as proc:
        for at, period, event, frames in samples(proc.stdout):
            total += 1
            events.add(event)
            periods['whole worker'] += period
            for index, (name, dso) in enumerate(frames):
                if name == 'ExecConstraints' and dso == 'postgres':
                    periods['ExecConstraints inclusive'] += period
                    descendants = {symbol for symbol, binary in frames[:index] if binary == 'postgres'}
                    if 'stringToNode' in descendants:
                        periods['stringToNode within ExecConstraints'] += period
                    if 'ExecPrepareExpr' in descendants:
                        periods['ExecPrepareExpr within ExecConstraints'] += period
                    break
            i = bisect_right(starts, at) - 1
            if i < 0 or at >= intervals[i][1]:
                continue
            phase = intervals[i][2]
            window_counts[phase] += 1
            # Truncated or unrelated stacks cannot be assigned to a database write.
            roots = [j for j, (name, dso) in enumerate(frames)
                     if dso == 'harness.so' and name.split('.', 1)[0] in ROOTS[phase]]
            if roots:
                stack = tuple(name for name, _ in reversed(frames[:max(roots) + 1]))
                stacks[phase][stack] += 1
        if proc.wait() != 0:
            raise RuntimeError('perf script could not unwind the captured worker')
    if len(events) != 1 or not periods['whole worker']:
        raise ValueError(f'expected one sampled foreground event, found {events}')
    with (directory/'measured.csv').open() as stream:
        completions = sum(int(row['value']) for row in csv.DictReader(stream) if row['kind'] == 'completions')
    event = events.pop()
    clock = event.partition(':')[0] in ('cpu-clock', 'task-clock')
    with (directory/'check-budget.tsv').open('w') as stream:
        writer = csv.writer(stream, delimiter='\t', lineterminator='\n')
        writer.writerow(['scope', 'event', 'measured_completions', 'event_period_sum',
                         'worker_percent', 'sampled_cpu_ms_per_turn'])
        for label in ('whole worker', 'ExecConstraints inclusive', 'stringToNode within ExecConstraints',
                      'ExecPrepareExpr within ExecConstraints'):
            count = periods[label]
            writer.writerow([label, event, completions, count, round(100 * count / periods['whole worker'], 3),
                             round(count / completions / 1e6, 4) if clock else ''])
    coverage = {'recorded': total, 'client_provider_windows': dict(window_counts),
                'matched_write_stacks': {phase: sum(counted.values()) for phase, counted in stacks.items()}}
    (directory/'stack-coverage.json').write_text(json.dumps(coverage, indent=2))
    if not all(stacks.values()):
        raise ValueError(f'No matching transaction stacks for a write phase: {coverage}')
    with (directory/'write-symbols.tsv').open('w') as stream:
        table = csv.writer(stream, delimiter='\t', lineterminator='\n')
        table.writerow(['phase', 'function', 'self_samples', 'inclusive_samples', 'self_pct', 'inclusive_pct'])
        for phase, traces in stacks.items():
            self_counts, inclusive = Counter(), Counter()
            n = sum(traces.values())
            with (directory/(phase.lower().replace(' ', '-')+'.folded')).open('w') as folded:
                for stack, count in traces.items():
                    self_counts[stack[-1]] += count
                    inclusive.update({name: count for name in set(stack)})
                    folded.write(';'.join(name.replace(';', ':') for name in stack)+f' {count}\n')
            for name, count in inclusive.most_common():
                if count * 100 >= .5 * n:
                    table.writerow([phase, name, self_counts[name], count, round(100*self_counts[name]/n, 2), round(100*count/n, 2)])
    flamegraphs(directory, stacks)
