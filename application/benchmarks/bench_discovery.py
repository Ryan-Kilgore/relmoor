#!/usr/bin/env python3
"""Unprivileged host capability discovery for RELMOOR benchmark runs.

This module does not start PostgreSQL or alter kernel settings. Its affinity
probe only narrows the short-lived child process, never the caller.
"""
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SYS = Path('/sys/devices/system/cpu')


def text(path):
    try:
        return Path(path).read_text().strip()
    except (OSError, UnicodeError):
        return None


def cpus(value):
    result = set()
    for part in value.split(','):
        bounds = part.split('-')
        if len(bounds) == 1:
            result.add(int(bounds[0]))
        elif len(bounds) == 2:
            start, end = map(int, bounds)
            if start > end:
                raise ValueError('reversed CPU range')
            result.update(range(start, end + 1))
        else:
            raise ValueError('invalid CPU range')
    return sorted(result)


def system_tool(name):
    # Never use a checkout-local perf, including through PATH or a symlink.
    candidates = [shutil.which(name)] + [f'/usr/bin/{name}', f'/usr/sbin/{name}']
    for candidate in candidates:
        if not candidate:
            continue
        p = Path(candidate)
        try:
            resolved = p.resolve(strict=True)
            if name == 'perf' and (resolved == ROOT or ROOT in resolved.parents):
                continue
            if resolved.is_file() and os.access(resolved, os.X_OK):
                return str(resolved)
        except OSError:
            continue
    return None


def run(args, timeout=5):
    try:
        p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           text=True, timeout=timeout, check=False)
        return {'returncode': p.returncode, 'stdout': p.stdout.strip(),
                'stderr': p.stderr.strip()}
    except (OSError, subprocess.TimeoutExpired) as e:
        return {'returncode': None, 'stdout': '', 'stderr': str(e)}


def perf_attach_probe(perf, callgraph, user_callchains=True):
    # perf itself is a sibling of the benchmark's child process, as it is
    # when attaching to a PostgreSQL worker. Command-mode perf success alone
    # does not establish permission to attach to that worker.
    child = subprocess.Popen([sys.executable, '-c', 'x = 0\nfor i in range(50000000): x += i'])
    try:
        with tempfile.TemporaryDirectory(prefix='relmoor-perf-probe-') as directory:
            path = Path(directory) / 'perf.data'
            cmd = [perf, 'record', '--no-inherit', '-e', 'cpu-clock:u', '-F', '499']
            if user_callchains:
                cmd.append('--user-callchains')
            cmd.extend(['--call-graph', callgraph, '-p', str(child.pid), '-o', str(path)])
            process = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            try:
                out, err = process.communicate(timeout=.3)
            except subprocess.TimeoutExpired:
                process.send_signal(signal.SIGINT)
                try:
                    out, err = process.communicate(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    out, err = process.communicate()
            ok = process.returncode in (0, 130, -signal.SIGINT) and path.exists() and path.stat().st_size > 0
            if ok:
                # Verify that perf script actually unwinds multi-frame stacks rather
                # than silently accepting broken frame pointers.
                script = run([perf, 'script', '-i', str(path)], timeout=5)
                depth = max_depth = 0
                for line in script['stdout'].splitlines():
                    if not line.strip():
                        depth = 0
                    elif line[0].isspace():
                        depth += 1
                        if depth > max_depth:
                            max_depth = depth
                    else:
                        depth = 0
                if script['returncode'] != 0 or max_depth < 2:
                    ok = False
                    err = (err.strip() + f'\ncallgraph={callgraph} produced max stack depth {max_depth}').strip()
            return {'returncode': 0 if ok else process.returncode or 1,
                    'stdout': out.strip(), 'stderr': err.strip()}
    finally:
        child.terminate()
        child.wait()


def perf_record_command(perf_caps, pid, output_path, callgraph=None, *, frequency=499, clock=None):
    """Build the system perf record command for the discovered permission tier."""
    tier = perf_caps['tier']
    event = 'cycles' if tier == 1 else 'cpu-clock:u'
    cg = callgraph or perf_caps['callgraph']
    # --no-inherit keeps per-PID role profiles (especially postmaster) from
    # attributing forked autovacuum or psql children to the parent role.
    cmd = [perf_caps['path'], 'record', '--no-inherit', '-e', event, '-F', str(frequency)]
    if clock:
        cmd.extend(['--clockid', clock])
    if perf_caps.get('user_callchains', tier != 1):
        cmd.append('--user-callchains')
    if cg:
        cmd.extend(['--call-graph', cg])
    cmd.extend(['-p', str(pid), '-o', str(output_path)])
    return event, cmd


def _postgres_has_frame_pointers():
    pg_bin = Path(os.environ.get('HARNESS_PG_BIN', str(ROOT / '.local/postgres/postgresql-19.0/bin')))
    pg_config = pg_bin / 'pg_config'
    if not (pg_config.is_file() and os.access(pg_config, os.X_OK)):
        return False
    probe = run([str(pg_config), '--cflags'])
    return probe['returncode'] == 0 and '-fno-omit-frame-pointer' in probe['stdout'].split()



def sensors():
    patterns = [('/sys/devices/system/cpu', 'cpu[0-9]*/cpufreq/scaling_cur_freq', 'frequency_khz'),
                ('/sys/devices/system/cpu', 'cpu[0-9]*/cpufreq/scaling_governor', 'governor'),
                ('/sys/class/hwmon', 'hwmon*/temp*_input', 'temperature_millidegrees_c'),
                ('/sys/class/thermal', 'thermal_zone*/temp', 'temperature_millidegrees_c')]
    values = {}
    for base, pattern, kind in patterns:
        for path in sorted(Path(base).glob(pattern)):
            value = text(path)
            if value is not None:
                values[str(path)] = {'kind': kind, 'value': value}
    return values


def discover():
    tools = {name: system_tool(name) for name in ('perf', 'taskset', 'numactl', 'lscpu', 'c++', 'cc', 'cmake', 'ninja')}
    versions = {}
    for name in ('taskset', 'numactl', 'lscpu', 'cc', 'c++', 'cmake', 'ninja'):
        if tools[name]:
            probe = run([tools[name], '--version'])
            output = probe['stdout'] or probe['stderr']
            versions[name] = output.splitlines()[0] if output else None
    topology = run([tools['lscpu'], '--json']) if tools['lscpu'] else None
    uname = os.uname()
    cpuinfo = text('/proc/cpuinfo') or ''
    cpu_model = next((line.partition(':')[2].strip() for line in cpuinfo.splitlines()
                      if line.startswith('model name') and ':' in line), None)
    host = {'hostname': uname.nodename, 'kernel_release': uname.release,
            'architecture': uname.machine, 'cpu_model': cpu_model,
            'clocksource': text('/sys/devices/system/clocksource/clocksource0/current_clocksource')}
    allowed = sorted(os.sched_getaffinity(0))
    cores = {}
    for cpu in allowed:
        raw = text(SYS / f'cpu{cpu}/topology/thread_siblings_list')
        try:
            group = tuple(sorted(set(cpus(raw)) & set(allowed))) if raw else (cpu,)
        except ValueError:
            group = (cpu,)
        cores[group] = list(group)
    groups = sorted(cores.values(), key=lambda group: group[0])
    # Split by physical core, not by a hard-coded logical CPU numbering scheme.
    pg_count = min(4, len(groups) // 2)
    client_count = min(4, len(groups) - pg_count)
    pg = [cpu for group in groups[:pg_count] for cpu in group]
    client = [cpu for group in groups[pg_count:pg_count + client_count] for cpu in group]
    probe = run([sys.executable, '-c',
                 'import os,sys; os.sched_setaffinity(0,{int(sys.argv[1])}); '
                 'assert os.sched_getaffinity(0)=={int(sys.argv[1])}', str(allowed[0])]) if allowed else None
    restrictions = {key: text('/proc/sys/kernel/' + path) for key, path in (
        ('perf_event_paranoid', 'perf_event_paranoid'), ('kptr_restrict', 'kptr_restrict'),
        ('ptrace_scope', 'yama/ptrace_scope'))}
    perf = {'path': tools['perf'], 'version': None, 'tier': 3, 'reason': None,
            'hardware_probe': None, 'software_probe': None, 'attach_probe': {}, 'callgraph': None,
            'user_callchains': False}
    if not tools['perf']:
        perf['reason'] = 'system perf not found on PATH or in /usr/bin or /usr/sbin'
    else:
        version = run([tools['perf'], '--version'])
        perf['version'] = version['stdout'] or version['stderr']
        sw = run([tools['perf'], 'stat', '-e', 'cpu-clock:u', '--', sys.executable, '-c', 'pass'])
        perf['software_probe'] = sw
        if sw['returncode'] != 0:
            perf['reason'] = sw['stderr'] or f"software self-check failed ({sw['returncode']})"
        else:
            try:
                paranoid = int(restrictions['perf_event_paranoid'])
            except (TypeError, ValueError):
                paranoid = None
            if paranoid is not None and paranoid <= 1:
                hw = run([tools['perf'], 'stat', '-e', 'cycles,instructions,cache-misses,branch-misses',
                          '--', sys.executable, '-c', 'pass'])
                perf['hardware_probe'] = hw
                if hw['returncode'] == 0 and '<not supported>' not in hw['stderr'] and '<not counted>' not in hw['stderr']:
                    perf['tier'] = 1
                else:
                    perf['tier'] = 2
                    perf['reason'] = 'hardware PMU self-check failed: ' + (hw['stderr'] or str(hw['returncode']))
            else:
                perf['tier'] = 2
                perf['reason'] = f'using user-space software sampling (perf_event_paranoid={paranoid})'
            user_only = perf['tier'] != 1
            perf['user_callchains'] = user_only
            pg_fp = _postgres_has_frame_pointers()
            perf['postgres_frame_pointers'] = pg_fp
            # Only prefer fp unwinding when PostgreSQL itself is built with frame
            # pointers; otherwise dwarf avoids truncated [unknown] DB stacks.
            callgraph_order = ('fp', 'dwarf,8192') if pg_fp else ('dwarf,8192', 'fp')
            for callgraph in callgraph_order:
                try:
                    attach = perf_attach_probe(tools['perf'], callgraph, user_callchains=user_only)
                except OSError as exc:
                    attach = {'returncode': None, 'stdout': '', 'stderr': str(exc)}
                perf['attach_probe'][callgraph] = attach
                if attach['returncode'] == 0:
                    perf['callgraph'] = callgraph
                    break
            if not perf['callgraph']:
                perf['tier'] = 3
                perf['reason'] = 'perf attach self-check failed: ' + (attach['stderr'] or str(attach['returncode']))
    mem = {}
    for line in (text('/proc/meminfo') or '').splitlines():
        name, _, value = line.partition(':')
        if name in ('MemTotal', 'MemAvailable', 'SwapTotal', 'SwapFree'):
            parts = value.split()
            if parts and parts[0].isdigit():
                mem[name + '_bytes'] = int(parts[0]) * 1024
    try:
        shm = os.statvfs('/dev/shm')
        available = shm.f_bavail * shm.f_frsize
        shm_info = {'available_bytes': available, 'total_bytes': shm.f_blocks * shm.f_frsize,
                    'dynamic_shared_memory_type': 'posix' if available >= 6 * 1024**3 else 'mmap'}
    except OSError as e:
        shm_info = {'available_bytes': None, 'total_bytes': None,
                    'dynamic_shared_memory_type': 'mmap', 'reason': str(e)}
    return {'schema_version': 1, 'host': host, 'tools': tools, 'tool_versions': versions,
            'lscpu': topology, 'kernel_restrictions': restrictions,
            'perf': perf, 'affinity': {'allowed_cpus': allowed, 'physical_core_groups': groups,
                                       'default_pg_cpus': pg, 'default_client_cpus': client,
                                       'probe': probe},
            'memory': mem, 'shared_memory': shm_info, 'sensors': sensors()}


def main():
    print(json.dumps(discover(), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
