#!/usr/bin/env python3
"""Opt-in, out-of-client-process PostgreSQL and host benchmark telemetry.

CLI: bench_telemetry.py --duration SECONDS [--interval SECONDS] [--pid PID ...]
     [--dsn CONNECTION_STRING] [--output FILE]
The PostgreSQL observer uses one persistent libpq connection, with standard
connection environment variables if --dsn is omitted. Output is JSON containing
before/after PostgreSQL and process snapshots, plus a host sensor time series.

Library: use ``with Telemetry(pids, dsn) as t``; call ``t.snapshot(epoch)``
at workload boundaries and ``t.sample(epoch)`` during a workload. Epoch labels
are caller supplied and appear alongside both wall and monotonic timestamps.
``Telemetry.delta(before, after)`` reports only safely matched counters.
Sampling uses the existing connection; calls must not overlap. Missing data
and privilege failures carry reasons. PostgreSQL statistics can lag and can
be privilege-filtered; samples are observations, not proof of absence.
Linux schedstat reports individual tasks, not tick-derived CPU time.
"""
import argparse
import ctypes
import ctypes.util
import json
import os
from pathlib import Path
import time


VIEWS = ('pg_stat_wal', 'pg_stat_io', 'pg_stat_bgwriter', 'pg_stat_checkpointer',
         'pg_stat_database', 'pg_stat_user_tables', 'pg_statio_user_tables',
         'pg_stat_user_indexes', 'pg_statio_user_indexes', 'pg_stat_activity',
         'pg_stat_user_functions')


def missing(reason):
    return {'available': False, 'reason': str(reason)}


def read_text(path):
    try:
        return {'available': True, 'value': Path(path).read_text().strip()}
    except (OSError, UnicodeError) as exc:
        return missing(exc)


def read_integer(path):
    result = read_text(path)
    if result['available']:
        try:
            result['value'] = int(result['value'])
        except ValueError as exc:
            return missing(f'{path}: {exc}')
    return result


def timestamp():
    return {'wall_time_ns': time.time_ns(), 'monotonic_ns': time.monotonic_ns()}


class Postgres:
    """A single libpq observer connection; each query returns one JSON value."""
    def __init__(self, dsn=None):
        self.lib = None
        self.connection = None
        self.error = None
        try:
            name = ctypes.util.find_library('pq')
            if not name:
                raise OSError('libpq not found')
            self.lib = ctypes.CDLL(name)
            for name, result, arguments in (
                ('PQconnectdb', ctypes.c_void_p, [ctypes.c_char_p]),
                ('PQstatus', ctypes.c_int, [ctypes.c_void_p]),
                ('PQerrorMessage', ctypes.c_char_p, [ctypes.c_void_p]),
                ('PQexec', ctypes.c_void_p, [ctypes.c_void_p, ctypes.c_char_p]),
                ('PQresultStatus', ctypes.c_int, [ctypes.c_void_p]),
                ('PQntuples', ctypes.c_int, [ctypes.c_void_p]),
                ('PQnfields', ctypes.c_int, [ctypes.c_void_p]),
                ('PQgetisnull', ctypes.c_int, [ctypes.c_void_p, ctypes.c_int, ctypes.c_int]),
                ('PQgetvalue', ctypes.c_char_p, [ctypes.c_void_p, ctypes.c_int, ctypes.c_int]),
                ('PQclear', None, [ctypes.c_void_p]),
                ('PQfinish', None, [ctypes.c_void_p]),
            ):
                function = getattr(self.lib, name)
                function.restype, function.argtypes = result, arguments
            self.connection = self.lib.PQconnectdb((dsn or '').encode())
            if not self.connection:
                raise OSError('PQconnectdb returned null')
            if self.lib.PQstatus(self.connection) != 0:
                raise OSError(self.lib.PQerrorMessage(self.connection).decode(errors='replace').strip())
            result = self.query("SELECT to_json(set_config('statement_timeout', '15s', false))")
            if not result['available']:
                self.error = result['reason']
        except (OSError, AttributeError) as exc:
            self.error = str(exc)

    def query(self, sql):
        if self.error:
            return missing(self.error)
        result = self.lib.PQexec(self.connection, sql.encode())
        if not result:
            return missing(self.lib.PQerrorMessage(self.connection).decode(errors='replace').strip())
        try:
            if self.lib.PQresultStatus(result) != 2:
                return missing(self.lib.PQerrorMessage(self.connection).decode(errors='replace').strip())
            if self.lib.PQntuples(result) != 1 or self.lib.PQnfields(result) != 1:
                return missing('telemetry query did not return one JSON value')
            if self.lib.PQgetisnull(result, 0, 0):
                return {'available': True, 'value': None}
            try:
                return {'available': True, 'value': json.loads(self.lib.PQgetvalue(result, 0, 0))}
            except (ValueError, UnicodeError) as exc:
                return missing(f'invalid telemetry JSON: {exc}')
        finally:
            self.lib.PQclear(result)

    def snapshot(self):
        identity = self.query("SELECT json_build_object('version', version(), 'database', current_database(), "
                              "'user', current_user, 'database_oid', (SELECT oid FROM pg_database WHERE datname = current_database()), "
                              "'postmaster_start_time', pg_postmaster_start_time(), "
                              "'server_version_num', current_setting('server_version_num'), "
                              "'track_functions', current_setting('track_functions'))")
        self.query('SELECT to_json(pg_stat_clear_snapshot())')
        views = {}
        for name in VIEWS:
            present = self.query("SELECT to_json(to_regclass('pg_catalog." + name + "') IS NOT NULL)")
            if not present['available']:
                views[name] = present
            elif not present['value']:
                views[name] = missing('view not supported by this PostgreSQL server')
            else:
                views[name] = self.query('SELECT coalesce(json_agg(row_to_json(s)), \'[]\'::json) '
                                         'FROM pg_catalog.' + name + ' AS s')
        sizes = self.query("""SELECT coalesce(json_agg(row_to_json(s)), '[]'::json) FROM (
            SELECT c.oid, n.nspname AS schema, c.relname, c.relkind,
                   pg_relation_size(c.oid) AS relation_bytes,
                   pg_indexes_size(c.oid) AS index_bytes,
                   CASE WHEN c.reltoastrelid = 0 THEN 0 ELSE
                     pg_total_relation_size(c.reltoastrelid) END AS toast_bytes,
                   pg_total_relation_size(c.oid) AS total_bytes
            FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace
            WHERE n.nspname = 'harness' AND c.relkind IN ('r', 'm', 'p')
            ORDER BY c.oid) s""")
        return {'identity': identity, 'views': views, 'relation_sizes': sizes,
                'statements': self.statements()}

    def statements(self):
        # Locate the installed extension and probe its actual columns rather than
        # assuming a particular pg_stat_statements release or search_path.
        probe = self.query("""SELECT (SELECT json_build_object(
            'schema', n.nspname,
            'columns', (SELECT json_agg(a.attname) FROM pg_attribute a
                        WHERE a.attrelid = c.oid AND a.attnum > 0 AND NOT a.attisdropped),
            'info', to_regclass(format('%I.pg_stat_statements_info', n.nspname)) IS NOT NULL)
            FROM pg_extension e JOIN pg_namespace n ON n.oid = e.extnamespace
            LEFT JOIN pg_class c ON c.relnamespace = n.oid AND c.relname = 'pg_stat_statements'
            WHERE e.extname = 'pg_stat_statements')""")
        if not probe['available']:
            return probe
        if not probe['value']:
            return missing('pg_stat_statements extension is not installed')
        info = probe['value']
        if not info['columns']:
            return missing('pg_stat_statements view not found in extension schema')
        schema = '"' + info['schema'].replace('"', '""') + '"'
        rows = self.query("SELECT coalesce(json_agg(row_to_json(s)), '[]'::json) FROM "
                          + schema + ".pg_stat_statements s")
        reset = (self.query('SELECT row_to_json(s) FROM ' + schema + '.pg_stat_statements_info s')
                 if info['info'] else missing('pg_stat_statements_info is not supported'))
        return {'available': True, 'columns': info['columns'], 'rows': rows, 'info': reset}

    def activity(self):
        self.query('SELECT to_json(pg_stat_clear_snapshot())')
        return self.query("""SELECT coalesce(json_agg(row_to_json(s)), '[]'::json)
            FROM (SELECT pid, backend_start, backend_type, state, wait_event_type,
                         wait_event, datid FROM pg_catalog.pg_stat_activity) s""")

    def close(self):
        if self.connection:
            self.lib.PQfinish(self.connection)
            self.connection = None


def task_snapshot(root):
    stat = read_text(root / 'stat')
    if stat['available']:
        try:
            # comm is parenthesized and can contain spaces or closing parentheses.
            fields = stat['value'].rsplit(')', 1)[1].split()
            stat['value'] = {'starttime_ticks': int(fields[19])}
        except (IndexError, ValueError) as exc:
            stat = missing(f'{root / "stat"}: {exc}')
    sched = read_text(root / 'schedstat')
    if sched['available']:
        try:
            values = [int(x) for x in sched['value'].split()]
            if len(values) != 3:
                raise ValueError('expected three schedstat fields')
            sched['value'] = dict(runtime_ns=values[0], runqueue_wait_ns=values[1], timeslices=values[2])
        except ValueError as exc:
            sched = missing(f'{root / "schedstat"}: {exc}')
    status = read_text(root / 'status')
    if status['available']:
        fields = dict(line.split(':', 1) for line in status['value'].splitlines() if ':' in line)
        wanted = ('VmSize', 'VmRSS', 'RssAnon', 'RssFile', 'RssShmem', 'VmSwap')
        status['value'] = {key: fields[key].strip() if key in fields
                           else missing('field absent from task status') for key in wanted}
    return {'identity': stat, 'schedstat': sched, 'memory': status}


def process_snapshot(pid):
    root = Path('/proc') / str(pid)
    status = read_text(root / 'status')
    if status['available']:
        wanted = {'Name', 'State', 'Tgid', 'Pid', 'Threads', 'VmPeak', 'VmSize', 'VmRSS',
                  'RssAnon', 'RssFile', 'RssShmem', 'VmSwap', 'voluntary_ctxt_switches',
                  'nonvoluntary_ctxt_switches'}
        fields = dict(line.split(':', 1) for line in status['value'].splitlines() if ':' in line)
        status['value'] = {key: fields[key].strip() if key in fields else missing('field absent from proc status')
                           for key in sorted(wanted)}
    leader = task_snapshot(root)
    try:
        tasks = {path.name: task_snapshot(path) for path in sorted((root / 'task').iterdir())
                 if path.name.isdigit()}
        tasks = {'available': True, 'value': tasks}
    except OSError as exc:
        tasks = missing(exc)
    return {'status': status, 'identity': leader['identity'],
            'schedstat': leader['schedstat'], 'tasks': tasks}


def host_memory():
    result = {}
    for path, keys in [('/proc/meminfo', {'SwapTotal', 'SwapFree', 'SwapCached', 'MemAvailable'}),
                       ('/proc/vmstat', {'pswpin', 'pswpout'})]:
        data = read_text(path)
        if data['available']:
            fields = {}
            for line in data['value'].splitlines():
                parts = line.replace(':', '').split()
                if parts and parts[0] in keys:
                    fields[parts[0]] = ' '.join(parts[1:])
            data['value'] = {key: fields[key] if key in fields else missing(f'field absent from {path}')
                             for key in sorted(keys)}
        result[Path(path).name] = data
    return result


def sensor_files(pattern, unit):
    paths = sorted(Path('/').glob(pattern.lstrip('/')))
    if not paths:
        return missing(f'no files matching {pattern}')
    return {'available': True, 'unit': unit, 'values': {str(p): read_integer(p) for p in paths}}


def counter_delta(before, after, fields):
    result = {}
    for field in fields:
        a, b = before.get(field), after.get(field)
        if type(a) is not int or type(b) is not int:
            result[field] = missing('counter absent or not an integer in both snapshots')
        elif b < a:
            result[field] = missing('counter decreased; reset or replacement possible')
        else:
            result[field] = {'available': True, 'value': b - a}
    return result


def task_delta(before, after):
    if not before['identity']['available'] or not after['identity']['available']:
        return missing('task identity unavailable')
    if before['identity']['value'] != after['identity']['value']:
        return missing('task identity changed')
    if not before['schedstat']['available'] or not after['schedstat']['available']:
        return missing('task schedstat unavailable')
    return {'available': True, 'counters': counter_delta(
        before['schedstat']['value'], after['schedstat']['value'],
        ('runtime_ns', 'runqueue_wait_ns', 'timeslices'))}


def _view_delta(before, after, keys, fields):
    """Match cumulative view rows only across unchanged per-row reset times."""
    if not before['available'] or not after['available']:
        return missing('statistics view unavailable in one snapshot')
    def indexed(rows):
        result = {}
        for row in rows:
            key = tuple(row.get(name) for name in keys)
            if None in key or key in result:
                return None
            result[key] = row
        return result
    old, new = indexed(before['value']), indexed(after['value'])
    if not old or not new or old.keys() != new.keys():
        return missing('statistics rows empty, identities missing, duplicated, or changed')
    result = []
    for key, row in new.items():
        previous = old[key]
        if not row.get('stats_reset') or row['stats_reset'] != previous.get('stats_reset'):
            return missing('statistics reset identity unavailable or changed')
        counters = {}
        for field in fields:
            a, b = previous.get(field), row.get(field)
            if type(a) not in (int, float) or type(b) not in (int, float) or b < a:
                counters[field] = missing('counter absent, non-numeric, or decreased')
            else:
                counters[field] = {'available': True, 'value': b - a}
        result.append({'key': dict(zip(keys, key)), 'stats_reset': row['stats_reset'],
                       'counters': counters})
    return {'available': True, 'rows': result}


def _table_delta(before, after):
    """Observed table-counter differences; PostgreSQL exposes no per-table reset time."""
    if not before['available'] or not after['available']:
        return missing('table statistics unavailable in one snapshot')
    def indexed(rows):
        return {row['relid']: row for row in rows if row.get('schemaname') == 'harness' and row.get('relid') is not None}
    old, new = indexed(before['value']), indexed(after['value'])
    if not old or old.keys() != new.keys():
        return missing('harness table identities empty or changed')
    fields = ('seq_scan', 'seq_tup_read', 'idx_scan', 'idx_tup_fetch', 'n_tup_ins',
              'n_tup_upd', 'n_tup_del', 'n_tup_hot_upd', 'n_tup_newpage_upd',
              'vacuum_count', 'autovacuum_count', 'analyze_count', 'autoanalyze_count')
    rows = []
    for oid, row in new.items():
        previous = old[oid]
        if (row.get('schemaname'), row.get('relname')) != (previous.get('schemaname'), previous.get('relname')):
            return missing('table name changed')
        rows.append({'relid': oid, 'name': row.get('relname'),
                     'counters': counter_delta(previous, row, fields),
                     'n_live_tup': row.get('n_live_tup'), 'n_dead_tup': row.get('n_dead_tup')})
    return {'available': True, 'qualified': False, 'rows': rows,
            'reason': 'per-table counter resets cannot be detected when counters later increase'}


def _function_delta(before, after):
    """Match observed function counters; per-function resets have no identity."""
    if not before['available'] or not after['available']:
        return missing('function statistics unavailable in one snapshot')
    def indexed(rows):
        return {row['funcid']: row for row in rows
                if row.get('schemaname') == 'harness' and row.get('funcid') is not None}
    old, new = indexed(before['value']), indexed(after['value'])
    rows = []
    for oid in old.keys() & new.keys():
        a, b = old[oid], new[oid]
        if a.get('funcname') != b.get('funcname'):
            continue
        counters = counter_delta(a, b, ('calls',))
        for field in ('total_time', 'self_time'):
            x, y = a.get(field), b.get(field)
            counters[field] = ({'available': True, 'value': y - x}
                               if type(x) in (int, float) and type(y) in (int, float) and y >= x
                               else missing('counter absent, non-numeric, or decreased'))
        rows.append({'funcid': oid, 'name': b.get('funcname'), 'counters': counters})
    rows.sort(key=lambda row: row['funcid'])
    return {'available': True, 'qualified': False, 'rows': rows,
            'unmatched_before': len(old.keys() - new.keys()),
            'unmatched_after': len(new.keys() - old.keys()),
            'reason': 'function resets cannot be detected when counters later increase; times are milliseconds; '
                      'zero deltas do not prove a worker flushed its statistics'}


def _size_delta(before, after):
    if not before['available'] or not after['available']:
        return missing('relation sizes unavailable in one snapshot')
    old = {row['oid']: row for row in before['value']}
    new = {row['oid']: row for row in after['value']}
    if not old or old.keys() != new.keys():
        return missing('relation identities empty or changed')
    fields = ('relation_bytes', 'index_bytes', 'toast_bytes', 'total_bytes')
    rows = []
    for oid, row in new.items():
        previous = old[oid]
        if any(row.get(k) != previous.get(k) for k in ('schema', 'relname', 'relkind')):
            return missing('relation name or kind changed')
        changes = {}
        for field in fields:
            a, b = previous.get(field), row.get(field)
            changes[field] = ({'available': True, 'before': a, 'after': b, 'change': b - a}
                              if type(a) is int and type(b) is int
                              else missing('size absent or not an integer in both snapshots'))
        rows.append({'oid': oid, 'name': row['relname'], 'sizes': changes})
    return {'available': True, 'rows': rows,
            'note': 'Physical sizes are not direct estimates of bloat; snapshots are not atomic.'}


def postgres_delta(before, after):
    a, b = before['identity'], after['identity']
    if not a['available'] or not b['available']:
        return missing('PostgreSQL identity unavailable')
    keys = ('database_oid', 'postmaster_start_time', 'server_version_num')
    if any(a['value'].get(k) is None or a['value'].get(k) != b['value'].get(k) for k in keys):
        return missing('PostgreSQL identity changed or incomplete')
    result = {}
    a, b = before['views']['pg_stat_wal'], after['views']['pg_stat_wal']
    if not a['available'] or not b['available'] or len(a['value']) != 1 or len(b['value']) != 1:
        result['wal'] = missing('pg_stat_wal unavailable or unexpected row count')
    else:
        a, b = a['value'][0], b['value'][0]
        if not a.get('stats_reset') or a.get('stats_reset') != b.get('stats_reset'):
            result['wal'] = missing('WAL statistics reset identity unavailable or changed')
        else:
            result['wal'] = {'available': True, 'counters': counter_delta(
                a, b, ('wal_records', 'wal_fpi', 'wal_bytes', 'wal_buffers_full',
                       'wal_write', 'wal_sync'))}
            times = _view_delta(before['views']['pg_stat_wal'], after['views']['pg_stat_wal'], (),
                                ('wal_write_time', 'wal_sync_time'))
            if times['available']:
                result['wal']['counters'].update(times['rows'][0]['counters'])
    result['io'] = _view_delta(before['views']['pg_stat_io'], after['views']['pg_stat_io'],
                               ('backend_type', 'object', 'context'),
                               ('reads', 'read_time', 'writes', 'write_time', 'writebacks',
                                'writeback_time', 'extends', 'extend_time', 'hits', 'evictions',
                                'reuses', 'fsyncs', 'fsync_time'))
    result['bgwriter'] = _view_delta(before['views']['pg_stat_bgwriter'], after['views']['pg_stat_bgwriter'],
                                     (), ('buffers_clean', 'maxwritten_clean', 'buffers_alloc'))
    result['checkpointer'] = _view_delta(
        before['views']['pg_stat_checkpointer'], after['views']['pg_stat_checkpointer'], (),
        ('num_timed', 'num_requested', 'num_done', 'write_time', 'sync_time', 'buffers_written'))
    result['tables'] = _table_delta(before['views']['pg_stat_user_tables'],
                                    after['views']['pg_stat_user_tables'])
    if before['identity']['value'].get('track_functions') == 'none' or \
            after['identity']['value'].get('track_functions') == 'none':
        result['functions'] = missing('track_functions was disabled in a snapshot')
    else:
        result['functions'] = _function_delta(before['views']['pg_stat_user_functions'],
                                              after['views']['pg_stat_user_functions'])
    result['relation_sizes'] = _size_delta(before['relation_sizes'], after['relation_sizes'])
    a, b = before['statements'], after['statements']
    if not a['available'] or not b['available']:
        result['statements'] = missing('pg_stat_statements unavailable')
    elif not a['info']['available'] or not b['info']['available']:
        result['statements'] = missing('statement reset and eviction metadata unavailable')
    elif (not a['info']['value'] or not b['info']['value']
          or not a['info']['value'].get('stats_reset')
          or a['info']['value'].get('stats_reset') != b['info']['value'].get('stats_reset')
          or a['info']['value'].get('dealloc') is None
          or a['info']['value'].get('dealloc') != b['info']['value'].get('dealloc')):
        result['statements'] = missing('statement statistics reset, evicted, or metadata incomplete')
    elif not a['rows']['available'] or not b['rows']['available']:
        result['statements'] = missing('statement rows unavailable')
    elif 'stats_since' not in a['columns'] or 'stats_since' not in b['columns']:
        result['statements'] = missing('per-statement reset identity not supported')
    else:
        keys = ('userid', 'dbid', 'toplevel', 'queryid')
        previous = {tuple(row.get(k) for k in keys): row for row in a['rows']['value']}
        rows = []
        fields = ('calls', 'rows', 'shared_blks_hit', 'shared_blks_read',
                  'shared_blks_dirtied', 'shared_blks_written', 'local_blks_hit',
                  'local_blks_read', 'local_blks_dirtied', 'local_blks_written',
                  'temp_blks_read', 'temp_blks_written', 'wal_records', 'wal_fpi', 'wal_bytes')
        for row in b['rows']['value']:
            key = tuple(row.get(k) for k in keys)
            old = previous.get(key)
            if None in key or old is None or not row.get('stats_since') or row['stats_since'] != old.get('stats_since'):
                continue
            rows.append({'key': dict(zip(keys, key)), 'stats_since': row['stats_since'],
                         'counters': counter_delta(old, row, fields)})
        result['statements'] = {'available': True, 'rows': rows,
                                'note': 'Only matched rows with unchanged reset identity are included.'}
    return {'available': True, 'value': result}


class Telemetry:
    def __init__(self, pids=(), dsn=None):
        self.pids = tuple(int(pid) for pid in pids)
        self.pg = Postgres(dsn)
        self.samples = []

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()

    def close(self):
        self.pg.close()

    def snapshot(self, epoch=None):
        start = timestamp()
        postgres = self.pg.snapshot()
        processes = {str(pid): process_snapshot(pid) for pid in self.pids}
        memory = host_memory()
        return {'timestamp': start, 'finished_timestamp': timestamp(), 'epoch': epoch,
                'postgres': postgres, 'processes': processes, 'memory': memory}

    def sample_activity(self, epoch=None):
        """Capture a lightweight wait-event observation using the persistent session."""
        return {'timestamp': timestamp(), 'epoch': epoch, 'activity': self.pg.activity()}

    def sample(self, epoch=None, activity=False):
        sample = {'timestamp': timestamp(), 'epoch': epoch,
                  'frequency': sensor_files('/sys/devices/system/cpu/cpu[0-9]*/cpufreq/scaling_cur_freq', 'kHz'),
                  'temperature': sensor_files('/sys/class/thermal/thermal_zone*/temp', 'millidegrees_C'),
                  'memory': host_memory()}
        if activity:
            sample['activity'] = self.pg.activity()
        self.samples.append(sample)
        return sample

    @staticmethod
    def delta(before, after):
        processes = {}
        for pid in before['processes'].keys() | after['processes'].keys():
            a, b = before['processes'].get(pid), after['processes'].get(pid)
            if a is None or b is None:
                processes[pid] = missing('process absent from one snapshot')
                continue
            entry = {'leader': task_delta(a, b)}
            if not a['tasks']['available'] or not b['tasks']['available']:
                entry['tasks'] = missing('task listing unavailable')
            elif not entry['leader']['available']:
                entry['tasks'] = missing('process identity unavailable or changed')
            else:
                old, new = a['tasks']['value'], b['tasks']['value']
                entry['tasks'] = {tid: (task_delta(old[tid], new[tid]) if tid in old and tid in new
                                         else missing('task absent from one snapshot'))
                                  for tid in old.keys() | new.keys()}
            processes[pid] = entry
        return {'before_epoch': before.get('epoch'), 'after_epoch': after.get('epoch'),
                'postgres': postgres_delta(before['postgres'], after['postgres']),
                'processes': processes}

    def frequency_drops(self):
        baseline = {}
        drops = {}
        for sample in self.samples:
            frequency = sample['frequency']
            if not frequency['available']:
                continue
            for path, reading in frequency['values'].items():
                if not reading['available']:
                    continue
                value = reading['value']
                if path not in baseline and value > 0:
                    baseline[path] = value
                    drops[path] = {'baseline_khz': value, 'drop_over_10_percent': False,
                                   'minimum_khz': value, 'first_drop_monotonic_ns': None}
                if path in baseline:
                    entry = drops[path]
                    entry['minimum_khz'] = min(entry['minimum_khz'], value)
                    if value * 10 < baseline[path] * 9:
                        entry['drop_over_10_percent'] = True
                        if entry['first_drop_monotonic_ns'] is None:
                            entry['first_drop_monotonic_ns'] = sample['timestamp']['monotonic_ns']
        return {'available': True, 'cpus': drops} if drops else missing('no readable positive CPU frequency samples')


def _activity_counts(samples):
    counts = {}
    unavailable = 0
    for sample in samples:
        activity = sample.get('activity')
        if not activity or not activity['available']:
            unavailable += 1
            continue
        for row in activity['value']:
            key = (row.get('backend_type'), row.get('wait_event_type'), row.get('wait_event'))
            counts[key] = counts.get(key, 0) + 1
    return {'unavailable_samples': unavailable,
            'observations': [{'backend_type': key[0], 'wait_event_type': key[1],
                              'wait_event': key[2], 'count': count}
                             for key, count in counts.items()]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--duration', type=float, required=True, help='sampling window in seconds')
    parser.add_argument('--interval', type=float, default=1.0, help='sensor sampling interval in seconds')
    parser.add_argument('--pid', type=int, action='append', default=[])
    parser.add_argument('--dsn', help='libpq connection string (otherwise libpq environment defaults)')
    parser.add_argument('--output', help='JSON output file (default stdout)')
    parser.add_argument('--activity', action='store_true', help='sample PostgreSQL waits (profiling only)')
    parser.add_argument('--pg-interval', type=float,
                        help='snapshot PostgreSQL at this interval (dedicated profiling only)')
    args = parser.parse_args()
    if not 0 < args.interval < float('inf') or not 0 <= args.duration < float('inf'):
        parser.error('duration must be finite and nonnegative; interval must be finite and positive')
    if args.pg_interval is not None and not 0 < args.pg_interval < float('inf'):
        parser.error('pg-interval must be finite and positive')
    if any(pid <= 0 for pid in args.pid):
        parser.error('PIDs must be positive')
    with Telemetry(args.pid, args.dsn) as telemetry:
        before = telemetry.snapshot()
        snapshots = [before]
        next_pg = time.monotonic() + args.pg_interval if args.pg_interval is not None else None
        end = time.monotonic() + args.duration
        while True:
            telemetry.sample(activity=args.activity)
            if next_pg is not None and next_pg <= time.monotonic() < end:
                snapshots.append(telemetry.snapshot())
                next_pg = time.monotonic() + args.pg_interval
            remaining = end - time.monotonic()
            if remaining <= 0:
                break
            until_pg = max(0, next_pg - time.monotonic()) if next_pg is not None else remaining
            time.sleep(min(args.interval, remaining, until_pg))
        after = telemetry.snapshot()
        snapshots.append(after)
        result = {'schema_version': 2, 'before': before, 'after': after,
                  'delta': telemetry.delta(before, after), 'samples': telemetry.samples,
                  'frequency_drops': telemetry.frequency_drops()}
        if args.pg_interval is not None:
            result['profile_snapshots'] = snapshots
            result['profile_deltas'] = [telemetry.delta(a, b) for a, b in zip(snapshots, snapshots[1:])]
        if args.activity:
            result['activity_counts'] = _activity_counts(telemetry.samples)
    text = json.dumps(result, indent=2, allow_nan=False) + '\n'
    if args.output:
        Path(args.output).write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
