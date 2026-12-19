"""Print the dominant statements, functions, WAL counters and sampled foreground symbols."""
import argparse
import csv
import json
from pathlib import Path
import re
import sys


def load(directory, file):
    return json.loads((directory / file).read_text())


def command_text(sql):
    return ' '.join(sql.split())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sql', type=Path)
    parser.add_argument('native', type=Path)
    args = parser.parse_args()
    turns = load(args.sql, 'audit.json')['verified_operations']
    native_turns = load(args.native, 'audit.json')['verified_operations']
    writer = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
    writer.writerow(['SQL audited turns', turns])
    writer.writerow(['calls/turn', 'plans/turn', 'plan ms/turn', 'inclusive exec ms/turn', 'top level', 'statement'])
    for row in sorted(load(args.sql, 'sql.json'), key=lambda s: -(s['total_plan_time'] + s['total_exec_time']))[:20]:
        writer.writerow([*[round(row[k] / turns, 4) for k in ('calls', 'plans', 'total_plan_time', 'total_exec_time')],
                         row['toplevel'], command_text(row['query'])])
    writer.writerow(['plans/turn', 'plan ms/turn', 'custom calls/turn', 'generic calls/turn', 'statement'])
    planned = (row for row in load(args.sql, 'sql.json') if row['plans'] > 0)
    for row in sorted(planned, key=lambda s: -s['total_plan_time']):
        writer.writerow([*[round(row[k]/turns, 4) for k in
                         ('plans', 'total_plan_time', 'custom_plan_calls', 'generic_plan_calls')], command_text(row['query'])])
    writer.writerow(['calls/turn', 'self ms/turn', 'inclusive ms/turn', 'function'])
    for row in sorted(load(args.sql, 'functions.json'), key=lambda s: -s['self_time'])[:15]:
        writer.writerow([*[round(row[k] / turns, 4) for k in ('calls', 'self_time', 'total_time')], row['func']])
    writer.writerow(['fsyncs/turn', 'sync ms/turn', 'write ms/turn', 'backend type', 'context'])
    for row in load(args.sql, 'wal.json'):
        if row['fsyncs'] or row['writes']:
            writer.writerow([*[round((row[k] or 0) / turns, 4) for k in ('fsyncs', 'fsync_time', 'write_time')],
                             row['backend_type'], row['context']])
    writer.writerow(['native audited turns', native_turns])
    writer.writerow(['foreground self %', 'dso', 'symbol'])
    rows = 0
    for line in (args.native / 'self.txt').read_text().splitlines():
        match = re.match(r'\s*([0-9.]+)%\s+\S+\s+(\S+)\s+\[.\]\s+(.+)', line)
        if match:
            writer.writerow([match[1], match[2], match[3].rstrip()])
            rows += 1
            if rows == 20:
                break
    if not rows:
        raise ValueError('perf report contained no sampled symbols')


if __name__ == '__main__':
    main()
