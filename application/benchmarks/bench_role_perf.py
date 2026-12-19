#!/usr/bin/env python3
"""Separate-pass, per-role perf collection for an already-running workload.

Construct RoleCollector before starting the profiling workload, using the
postmaster PID and the role records obtained outside the workload window.
Call start(), run the warmed workload, then stop(). This is not a timing run.
New postmaster children whose process titles contain a known role are tracked;
unknown titles are not guessed. Each PID incarnation has its own directory.
"""
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import threading
import time

import bench_discovery
import bench_perf


def _proc(pid):
    """Return an identity and raw counter snapshot, or the precise read error."""
    base = Path('/proc') / str(pid)
    try:
        stat = (base / 'stat').read_text()
        # comm can contain spaces and parentheses; numeric fields follow its last ')'.
        fields = stat[stat.rfind(')') + 2:].split()
        if len(fields) < 22:
            raise ValueError('short /proc stat')
        result = {'pid': pid, 'start_ticks': int(fields[19]), 'ppid': int(fields[1]),
                  'rss_pages': int(fields[21]), 'observed_monotonic_ns': time.monotonic_ns()}
        for name in ('status', 'schedstat', 'io'):
            try:
                result[name] = (base / name).read_text()
            except OSError as exc:
                result[name + '_error'] = str(exc)
        try:
            result['cmdline'] = (base / 'cmdline').read_bytes().replace(b'\0', b' ').decode(errors='replace').strip()
        except OSError as exc:
            result['cmdline_error'] = str(exc)
        # Reject a snapshot spanning exit and PID reuse.
        again = (base / 'stat').read_text()
        if int(again[again.rfind(')') + 2:].split()[19]) != result['start_ticks']:
            raise ValueError('PID reused during snapshot')
        return result
    except (OSError, ValueError, IndexError) as exc:
        return {'pid': pid, 'observed_monotonic_ns': time.monotonic_ns(), 'error': str(exc)}


class RoleCollector:
    """Collect each observed process incarnation without launching psql/Python.

    roles is an iterable of {'pid': int, 'backend_type': str}; postmaster must
    be included if desired. Discovery uses /proc, not SQL, and recognizes only
    titles containing the original backend_type, so unrecognized restarts are
    explicitly not claimed as observed. stop() generates reports after capture.
    """
    def __init__(self, postmaster, roles, directory, interval=0.5, capabilities=None, cpus=None):
        if interval <= 0:
            raise ValueError('interval must be positive')
        self.postmaster = int(postmaster)
        self.roles = [(int(r['pid']), str(r['backend_type'])) for r in roles]
        self.directory = Path(directory)
        self.interval = interval
        self.capabilities = capabilities if capabilities is not None else bench_discovery.discover()
        self.cpus = set(cpus) if cpus is not None else None
        self.instances = {}
        self.active = {}
        self.stop_event = threading.Event()
        self.thread = None
        self.errors = []

    def start(self):
        if self.thread is not None:
            raise RuntimeError('collector already started')
        self.directory.mkdir(parents=True, exist_ok=False)
        (self.directory / 'capabilities.json').write_text(json.dumps(self.capabilities, indent=2, sort_keys=True) + '\n')
        self.root = _proc(self.postmaster)
        if 'error' in self.root:
            raise RuntimeError('cannot identify postmaster: ' + self.root['error'])
        for pid, role in self.roles:
            sample = _proc(pid)
            if 'error' not in sample and pid != self.postmaster and sample['ppid'] != self.postmaster:
                self.errors.append({'role': role, 'pid': pid, 'error': 'initial PID is not a postmaster child'})
                continue
            self._observe(role, sample, initial=True)
        self.thread = threading.Thread(target=self._monitor, name='role-perf', daemon=True)
        self.thread.start()
        return self

    def _observe(self, role, sample, initial=False):
        pid = sample['pid']
        if 'error' in sample:
            if initial:
                self.errors.append({'role': role, **sample})
            return
        key = (role, pid, sample['start_ticks'])
        if key not in self.instances:
            # Never attach a new incarnation under an old PID merely because it
            # held that PID at startup; later discovery requires a matching title.
            slug = re.sub(r'[^a-zA-Z0-9_.-]+', '_', role).strip('_') or 'role'
            folder = self.directory / f'{slug}-{pid}-{sample["start_ticks"]}'
            folder.mkdir()
            item = {'role': role, 'pid': pid, 'start_ticks': sample['start_ticks'],
                    'directory': folder.name, 'samples': [], 'available': False}
            self.instances[key] = item
            self.active[key] = item
            perf = self.capabilities['perf']
            if perf['tier'] == 3 or not perf['path']:
                item['reason'] = perf.get('reason') or 'system perf unavailable'
            else:
                event, command = bench_discovery.perf_record_command(perf, pid, folder / 'perf.data')
                item['event'], item['callgraph'], item['command'] = event, perf.get('callgraph'), command
                try:
                    log = (folder / 'perf-record.log').open('w')
                    try:
                        previous = os.sched_getaffinity(0) if self.cpus is not None else None
                        try:
                            if self.cpus is not None:
                                os.sched_setaffinity(0, self.cpus)
                            item['_process'] = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=log)
                        finally:
                            if previous is not None:
                                os.sched_setaffinity(0, previous)
                    finally:
                        log.close()
                    identity = _proc(pid)
                    if identity.get('start_ticks') != sample['start_ticks']:
                        item['reason'] = 'PID identity changed during perf attach; recording cannot be attributed reliably'
                        self._finish_record(item)
                except OSError as exc:
                    item['reason'] = f'perf record launch failed: {exc}'
        self.instances[key]['samples'].append(sample)

    def _monitor(self):
        try:
            if self.cpus is not None:
                os.sched_setaffinity(0, self.cpus)
            while not self.stop_event.wait(self.interval):
                root = _proc(self.postmaster)
                if root.get('start_ticks') != self.root['start_ticks']:
                    self.errors.append({'role': 'postmaster', 'error': 'postmaster exited or PID identity changed', 'snapshot': root})
                    break
                seen = set()
                # Existing identities are sampled independently of title changes.
                for key, item in list(self.active.items()):
                    sample = _proc(item['pid'])
                    if sample.get('start_ticks') != item['start_ticks']:
                        item['end_reason'] = 'process exited or PID identity changed'
                        item['end_snapshot'] = sample
                        self._finish_record(item)
                        del self.active[key]
                    else:
                        item['samples'].append(sample)
                        seen.add(key)
                names = sorted({role for _, role in self.roles if role != 'postmaster'}, key=len, reverse=True)
                for path in Path('/proc').iterdir():
                    if not path.name.isdecimal():
                        continue
                    try:
                        stat = (path / 'stat').read_text()
                        if int(stat[stat.rfind(')') + 2:].split()[1]) != self.postmaster:
                            continue
                    except (OSError, ValueError, IndexError):
                        continue
                    sample = _proc(int(path.name))
                    if sample.get('ppid') != self.postmaster:
                        continue
                    title = sample.get('cmdline', '')
                    role = next((name for name in names if name in title), None)
                    if role and (role, sample['pid'], sample['start_ticks']) not in seen:
                        self._observe(role, sample)
        except Exception as exc:
            self.errors.append({'error': f'monitor failed: {type(exc).__name__}: {exc}'})

    def _finish_record(self, item):
        process = item.pop('_process', None)
        if process is None:
            return
        if process.poll() is None:
            try:
                process.send_signal(signal.SIGINT)
            except ProcessLookupError:
                pass
        try:
            process.wait(timeout=15)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()
            item['reason'] = 'perf record did not stop after SIGINT and was killed'
        item['record_returncode'] = process.returncode

    def stop(self):
        if self.thread is None:
            raise RuntimeError('collector not started')
        self.stop_event.set()
        self.thread.join()
        # Signal all recorders before waiting for any of them to flush.
        for item in self.active.values():
            process = item.get('_process')
            if process is not None and process.poll() is None:
                try:
                    process.send_signal(signal.SIGINT)
                except ProcessLookupError:
                    pass
        for item in self.active.values():
            sample = _proc(item['pid'])
            if sample.get('start_ticks') == item['start_ticks']:
                item['samples'].append(sample)
            else:
                item['end_reason'] = 'process exited or PID identity changed'
                item['end_snapshot'] = sample
            self._finish_record(item)
        perf = self.capabilities['perf']['path']
        for item in self.instances.values():
            folder = self.directory / item['directory']
            data = folder / 'perf.data'
            if 'record_returncode' in item and 'reason' not in item:
                log = (folder / 'perf-record.log').read_text(errors='replace').strip()
                if item['record_returncode'] not in (0, 130, -signal.SIGINT) or not data.exists() or not data.stat().st_size:
                    item['reason'] = log or f'perf record exited {item["record_returncode"]} without usable data'
                else:
                    try:
                        report = subprocess.run([perf, 'report', '--stdio', '--no-children', '--sort', 'comm,dso,symbol', '-i', str(data)], text=True, capture_output=True)
                        (folder / 'symbols.txt').write_text(report.stdout)
                        if report.returncode:
                            item['reason'] = report.stderr.strip() or f'perf report exited {report.returncode}'
                        else:
                            item['available'] = True
                            item['folded'] = bench_perf.fold(perf, data, folder / 'stacks.folded')
                            if item['folded']['available']:
                                item['summary'] = bench_perf.summarize_folded(folder / 'stacks.folded')
                    except OSError as exc:
                        item['reason'] = f'perf reporting failed: {exc}'
            (folder / 'result.json').write_text(json.dumps(item, indent=2, sort_keys=True) + '\n')
        result = {'postmaster': self.root, 'instances': list(self.instances.values()), 'errors': self.errors,
                  'discovery': 'Initial role PIDs and postmaster children with matching process titles only; short-lived or differently titled workers can be missed.',
                  'proc_note': 'Raw /proc counters are snapshots, not perf samples; compare only the same PID and start_ticks.'}
        (self.directory / 'result.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
        return result
