#!/usr/bin/env python3
"""Coordinated diagnostic lock cut; never infer a percentile from a censor."""
import sys
import json
import os
import select
import subprocess
import time
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / 'harness'))

from runtime_cluster import wait_until
from runtime_v2 import blocked_pid, session_lock

PING_PATTERN = 'burst16-40ms-drain32ms'


class Lines:
    def __init__(self, process):
        self.process = process
        self.buffer = b''

    def read(self, timeout=30):
        deadline = time.monotonic() + timeout
        while b'\n' not in self.buffer:
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not select.select([self.process.stdout], [], [], remaining)[0]:
                raise RuntimeError('lock probe output timed out')
            chunk = os.read(self.process.stdout.fileno(), 65536)
            if not chunk:
                raise RuntimeError('lock probe exited before its next barrier')
            self.buffer += chunk
        line, self.buffer = self.buffer.split(b'\n', 1)
        return line.decode('utf-8')

    def send(self, line):
        self.process.stdin.write((line + '\n').encode())
        self.process.stdin.flush()


def run(f, binary, directory, split, count=5000, timeout_ms=750):
    """Open a fresh session, prove lock contention and audit the durable prompt."""
    directory = Path(directory)
    directory.mkdir()
    prompt = 'core3-benchmark-held-lock'
    command = [str(binary), '127.0.0.1', f.port, str(f.private / 'ca.crt'),
               str(f.private / 'pairing.key'), 'runtime-test', prompt, '1000', str(count), str(timeout_ms)]
    with (directory / 'probe.stderr').open('wb') as err:
        process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
        try:
            io = Lines(process)
            ready = io.read().split()
            if len(ready) != 2 or ready[0] != 'READY':
                raise RuntimeError(f'invalid lock probe readiness: {ready}')
            session = ready[1]
            with session_lock(f, session) as holder:
                io.send('ARM')
                if io.read() != 'ARMED':
                    raise RuntimeError('lock probe did not arm')
                worker = wait_until(lambda: blocked_pid(f, holder, split), timeout=8)
                query = f"SELECT count(*) FROM harness.app_event WHERE session='{session}' AND kind='user'"
                if f.psql(query) != '0':
                    raise RuntimeError('prompt durable before sampling')
                io.send('START')
                done = io.read(timeout=max(30, ((count + 15) // 16) * .072 + timeout_ms / 1000 + 10)).split()
                if len(done) != 2 or done[0] != 'DONE':
                    raise RuntimeError(f'invalid lock sample header: {done}')
                n = int(done[1])
                if not 1 <= n <= count:
                    raise RuntimeError('invalid lock sample count')
                rows = [io.read() for _ in range(n)]
                if io.read() != 'SAMPLES_END':
                    raise RuntimeError('missing sample terminator')
                if blocked_pid(f, holder, split) != worker or f.psql(query) != '0':
                    raise RuntimeError('lock wait or no-write invariant lost before release')
                samples = []
                for index, row in enumerate(rows):
                    parts = row.split(',')
                    if len(parts) != 6 or parts[0] != 'sample' or int(parts[1]) != index or parts[4] not in ('pong', 'censored'):
                        raise RuntimeError(f'invalid sample: {row}')
                    start, end, value = int(parts[2]), int(parts[3]), int(parts[5])
                    if end < start or value < 0:
                        raise RuntimeError('invalid sample clock')
                    samples.append({'start_ns': start, 'end_ns': end, 'status': parts[4], 'value_ns': value,
                                    'wake': index % 16 == 0})
                if any(s['status'] == 'censored' for s in samples[:-1]):
                    raise RuntimeError('samples continued after a censor')
                io.send('RELEASE')
                if io.read() != 'RELEASE_ACK':
                    raise RuntimeError('missing release barrier')
            complete = io.read().split()
            if len(complete) != 4 or complete[0] != 'COMPLETE':
                raise RuntimeError(f'invalid completion: {complete}')
            execution = int(complete[2])
            if f.psql(query + f' AND execution={execution}') != '1' or f.psql(query) != '1':
                raise RuntimeError('expected exactly one durable prompt after release')
            if process.wait(timeout=5):
                raise RuntimeError('lock probe exited unsuccessfully')
            (directory / 'samples.csv').write_text('kind,index,start_ns,end_ns,status,value_ns\n' + '\n'.join(rows) + '\n')
            result = {'schema_version': 1, 'scenario': 'held_row_lock_ping',
                      'workers': 'split' if split else 'single', 'session': session,
                      'blocked_worker_pid': worker, 'requested_samples': count,
                      'ping_pattern': PING_PATTERN,
                      'timeout_ms': timeout_ms, 'samples': samples,
                      'completed_execution': execution, 'late_pong_ns': None if complete[3] == '-' else int(complete[3]),
                      'qualification': 'invalid: one held-lock diagnostic, not a full timing battery',
                      'note': 'Censored values are lower bounds, not completed round trips.'}
            (directory / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
            return result
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()
            process.stdin.close()
            process.stdout.close()
