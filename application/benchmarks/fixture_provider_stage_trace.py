#!/usr/bin/env python3
"""Collect one fixture-only diagnostic, not ordinary benchmark timing.

Build with scripts/application/bench-build.sh. Use a fresh absolute file outside
cluster scratch. To attach capture to an existing workload, provision the file separately:
`python3 application/benchmarks/fixture_provider_stage_trace.py init FILE`.
Set RELMOOR_FIXTURE_STAGE_TRACE=FILE in a single existing fixture benchmark
invocation (one worker mode, one synchronous_commit setting, no restarts). After
its postmaster stops, unset the variable and run `report FILE --expect single`
(or `--expect split`). Keep an independent ordinary pass with the variable unset.
Do not truncate, resize, or reuse the capture file while PostgreSQL is running.
"""
import argparse
from bisect import bisect_right
from collections import Counter, defaultdict, namedtuple
import json
import os
from pathlib import Path
import struct
import sys


MAGIC = b'RLMSTG1\0'
HEADER = struct.Struct('<8sII')
ROW = struct.Struct('<7Q2i2I')
CAPACITY = 262144
SIZE = HEADER.size + CAPACITY * ROW.size
Sample = namedtuple('Sample', 'start end execution key offset bytes tag status detail pid kind')
PARSE, APPEND, REPLAY, QUIC = range(1, 5)
NAMES = {PARSE: 'provider_curl_sse_consume', APPEND: 'delta_append_call',
         REPLAY: 'replay_read_through_admission', QUIC: 'quic_enqueue_call'}
TOOL_ADMISSION, TOOL_CHUNK, TOOL_SETTLEMENT = range(5, 8)
TOOL_RECEIPT, RX_RECEIPT, RX_CHUNK, RX_COMPLETION, TOOL_COMMIT = range(8, 13)
TOOL_KINDS = {TOOL_ADMISSION, TOOL_CHUNK, TOOL_SETTLEMENT, TOOL_RECEIPT, RX_RECEIPT, RX_CHUNK, RX_COMPLETION, TOOL_COMMIT}
OUTCOMES = {-1: 'unusable', 0: 'committed', 1: 'aborted', 2: 'invalid_jsonb', 3: 'corrupt'}


def init(path):
    if not path.is_absolute():
        raise ValueError('the capture file path must be absolute')
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    try:
        with os.fdopen(fd, 'wb') as target:
            # Reserve real backing storage before the worker maps it.
            os.posix_fallocate(target.fileno(), 0, SIZE)
            target.write(HEADER.pack(MAGIC, 0, 0))
    except BaseException:
        path.unlink()
        raise


def load(path):
    with path.open('rb') as source:
        if os.fstat(source.fileno()).st_size != SIZE:
            raise ValueError('wrong capture file size')
        magic, reserved, overflow = HEADER.unpack(source.read(HEADER.size))
        if magic != MAGIC or reserved > CAPACITY or overflow not in (0, 1) or (overflow and reserved != CAPACITY):
            raise ValueError('invalid capture header')
        rows = []
        unpublished = 0
        for ordinal, raw in enumerate(ROW.iter_unpack(source.read(reserved * ROW.size)), 1):
            row = Sample(*raw)
            if not row.kind:
                unpublished += 1
                continue
            if (row.kind not in NAMES and row.kind not in TOOL_KINDS) or not (
                    0 < row.start <= row.end and row.execution and row.key and row.pid):
                raise ValueError(f'invalid capture row {ordinal}')
            if row.kind in TOOL_KINDS:
                if (row.status or row.detail or row.offset or
                        bool(row.tag) != (row.kind != TOOL_ADMISSION) or
                        (not (1 <= row.bytes <= 16384) if row.kind in (TOOL_CHUNK, RX_CHUNK) else row.bytes or row.key != 1)):
                    raise ValueError(f'invalid committed tool mark at row {ordinal}')
                rows.append(row)
                continue
            if not row.tag:
                raise ValueError(f'missing stage correlation tag at row {ordinal}')
            if row.kind == APPEND:
                if (row.status not in OUTCOMES or row.bytes > row.tag or
                        (row.status and (row.detail or row.bytes)) or
                        (not row.status and (not -1 <= row.detail <= 4 or bool(row.bytes) != (row.detail > 0)))):
                    raise ValueError(f'invalid append outcome at row {ordinal}')
            elif row.kind == PARSE:
                if row.status or row.detail < 0:
                    raise ValueError(f'invalid parse outcome at row {ordinal}')
            elif row.status or row.detail or row.offset:
                raise ValueError(f'invalid replay/QUIC outcome at row {ordinal}')
            rows.append(row)
    return rows, reserved, bool(overflow), unpublished


def stats(values):
    ordered = sorted(values)
    if not ordered:
        return {'count': 0, 'p50_ns': None, 'p95_ns': None, 'p99_ns': None}
    return {'count': len(ordered), **{
        f'p{p}_ns': ordered[(len(ordered) * p + 99) // 100 - 1] for p in (50, 95, 99)}}


def groups(rows, key):
    result = defaultdict(list)
    for row in rows:
        result[key(row)].append(row)
    return result


def bytestream(parse, append):
    def key(row):
        return row.execution, row.key  # execution, epoch

    def contiguous(rows):
        cursor = 0
        for row in rows:
            if row.offset != cursor:
                return False
            cursor += row.bytes
        return True

    producers = groups(parse, key)
    commits = groups((row for row in append if row.bytes), key)
    misses = Counter()
    gap, elapsed = [], []
    covered_bytes = 0
    for address, writes in commits.items():
        callbacks = producers.get(address, [])
        writes.sort(key=lambda r: r.offset)
        ranges = sorted((r for r in callbacks if r.bytes), key=lambda r: r.offset)
        if not ranges:
            misses['no_decoded_callback_range'] += len(writes)
            continue
        if len({(r.pid, r.tag) for r in callbacks}) != 1 or len({r.pid for r in writes}) != 1:
            misses['ambiguous_worker_or_transfer'] += len(writes)
            continue
        if not contiguous(ranges) or not contiguous(writes):
            misses['noncontiguous_or_overlapping_byte_ranges'] += len(writes)
            continue
        offsets = [r.offset for r in ranges]
        for row in writes:
            if row.offset + row.bytes > ranges[-1].offset + ranges[-1].bytes:
                misses['missing_decoded_bytes'] += 1
                continue
            first = bisect_right(offsets, row.offset) - 1
            last = bisect_right(offsets, row.offset + row.bytes - 1) - 1
            contributors = ranges[first:last + 1]
            ready = max(r.end for r in contributors)
            if ready > row.start:
                misses['callback_overlaps_or_follows_append_start'] += 1
                continue
            covered_bytes += row.bytes
            gap.append(row.start - ready)
            elapsed.append(row.end - min(r.start for r in contributors))
    decoded = sum(row.bytes for row in parse)
    committed = sum(row.bytes for row in append)
    return {'decoded_bytes': decoded, 'committed_bytes': committed, 'matched_bytes': covered_bytes,
            'decoded_bytes_not_matched_to_a_commit': decoded - covered_bytes,
            'committed_bytes_not_matched_to_a_callback': committed - covered_bytes,
            'unmatched_batches': dict(misses),
            'last_contributing_callback_end_to_append_start': stats(gap),
            'first_contributing_callback_start_to_append_return': stats(elapsed)}


def delivery(replay, quic):
    def key(row):
        return row.execution, row.key, row.tag  # execution, durable sequence, peer

    replay, quic = groups(replay, key), groups(quic, key)
    missing = Counter()
    nested, split_gap, split_overlap = [], [], []
    for address in replay.keys() | quic.keys():
        readings, queues = replay.get(address, []), quic.get(address, [])
        if not readings:
            missing['no_replay_admission'] += len(queues)
            continue
        if not queues:
            missing['no_quic_admission'] += len(readings)
            continue
        if len(readings) != 1 or len(queues) != 1:
            missing['ambiguous_repeated_key'] += 1
            continue
        read, send = readings[0], queues[0]
        if read.bytes != send.bytes or send.start < read.start:
            missing['inconsistent_pair'] += 1
        elif read.pid == send.pid:
            if send.end <= read.end:
                nested.append(send.end - send.start)
            else:
                missing['quic_not_nested_in_single_worker_replay'] += 1
        elif send.start >= read.end:
            split_gap.append(send.start - read.end)
        else:
            # The consumer may start while the producer returns from publication.
            split_overlap.append(read.end - send.start)
    return {'unmatched': dict(missing), 'nested_single_worker_quic': stats(nested),
            'split_replay_return_to_quic_start_no_overlap': stats(split_gap),
            'split_quic_start_before_replay_return': stats(split_overlap)}


def report(path):
    rows, reserved, overflow, unpublished = load(path)
    kinds = groups(rows, lambda row: row.kind)
    appends = kinds[APPEND]
    return {
        'clock': 'same-host CLOCK_MONOTONIC wall time',
        'capture': {'capacity': CAPACITY, 'reserved': reserved, 'published': len(rows),
                    'unpublished': unpublished, 'overflow': overflow},
        'spans': {name: {'pids': sorted({r.pid for r in kinds[kind]}),
                         'text_bytes': sum(r.bytes for r in kinds[kind]),
                         **stats(r.end - r.start for r in kinds[kind])} for kind, name in NAMES.items()},
        'append_outcomes': dict(Counter(
            'stale_no_write' if not r.status and r.detail < 0 else
            'committed_no_write' if not r.status and not r.detail else
            'committed_partial_prefix' if not r.status and r.bytes < r.tag else OUTCOMES[r.status]
            for r in appends)),
        'parse_to_append': bytestream(kinds[PARSE], appends),
        'replay_to_quic': delivery(kinds[REPLAY], kinds[QUIC]),
        'limitations': [
            'Instrumented fixture run only, including warmup; do not substitute for ordinary timing or claim a percentage decomposition.',
            'Provider clock starts after the curl pause gate, before SSE consume. It covers bytes handed to this callback, not network receive, TLS, pause time or earlier callbacks holding partial frames.',
            'The typed append call includes database setup, SPI and commit return under the run commit policy; it is not a commit-only timer or a WAL flush/durability measurement.',
            'Callback/append joins use overlap of FIFO decoded and committed byte intervals per execution and epoch. Coalesced/split batches share contributors; uncommitted suffixes, absent callbacks and worker/transfer ambiguity are not imputed.',
            'Replay spans include typed read, projection, staging delay if applicable and successful admission only. Same-page rows share read time; refused attempts, packet send, client delivery, and ACK are outside this observation.',
            'Single-worker replay includes QUIC admission. Split replay ends at the return from IPC publication; its endpoint can race the I/O worker, so gaps or overlap are not isolated IPC service times.',
            'Typed append does not expose durable sequences; no commit-to-replay pairing is asserted. These are two correlated subsets, not a full chain.',
            'Overflow, unpublished reservations and missing matches are explicit. Use a fresh one-cluster capture, without PID reuse, reattachments or worker restarts, for complete-coverage checks.',
        ],
    }


def check(result, mode):
    if (result['capture']['overflow'] or result['capture']['unpublished'] or
            any(not stage['count'] for stage in result['spans'].values())):
        raise ValueError('capture is empty, truncated, abandoned, or missing a stage')
    stream = result['parse_to_append']
    if stream['unmatched_batches'] or not stream['matched_bytes'] or stream['decoded_bytes_not_matched_to_a_commit']:
        raise ValueError('clean capture does not match all decoded and committed bytes')
    wire = result['replay_to_quic']
    nested = wire['nested_single_worker_quic']['count']
    split = (wire['split_replay_return_to_quic_start_no_overlap']['count'] +
             wire['split_quic_start_before_replay_return']['count'])
    spans = result['spans']
    provider_pids = spans[NAMES[PARSE]]['pids']
    db_pids = spans[NAMES[APPEND]]['pids']
    topology_matches = (nested > 0 and split == 0) if mode == 'single' else (split > 0 and nested == 0)
    if (wire['unmatched'] or not topology_matches or
            len(provider_pids) != 1 or len(db_pids) != 1 or
            (provider_pids == db_pids) != (mode == 'single') or
            spans[NAMES[REPLAY]]['pids'] != db_pids or spans[NAMES[QUIC]]['pids'] != provider_pids):
        raise ValueError(f'capture does not have complete {mode}-worker replay/QUIC correlation')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    command = parser.add_subparsers(dest='action', required=True)
    command.add_parser('init').add_argument('file', type=Path)
    read = command.add_parser('report')
    read.add_argument('file', type=Path)
    read.add_argument('--expect', choices=('single', 'split'), help='require a clean complete capture of this topology')
    args = parser.parse_args()
    try:
        if args.action == 'init':
            init(args.file)
            return
        result = report(args.file)
        print(json.dumps(result, indent=2))
        if args.expect:
            check(result, args.expect)
    except (OSError, ValueError, struct.error) as error:
        parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    main()
