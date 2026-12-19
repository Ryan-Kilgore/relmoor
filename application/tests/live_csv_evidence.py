#!/usr/bin/env python3
"""Keep only socket ownership counts and verify the scoped CSV readback."""

import json
import os
from pathlib import Path
import sys
import time

PROC = Path('/proc')
FORBIDDEN_ENV = {
    b'OPENAI_API_KEY', b'OPENAI_BASE_URL', b'CODEX_HOME', b'CHATGPT_TOKEN', b'OAUTH_ACCESS_TOKEN',
    b'HTTP_PROXY', b'HTTPS_PROXY', b'ALL_PROXY', b'http_proxy', b'https_proxy', b'all_proxy',
}


def is_pid(value):
    return value.isascii() and value.isdecimal() and 1 < int(value) <= 2 ** 31 - 1


def socket_inodes(pid):
    inodes = set()
    for fd in (PROC / pid / 'fd').iterdir():
        try:
            target = os.readlink(fd)
        except FileNotFoundError:
            continue
        if target.startswith('socket:[') and target.endswith(']'):
            inodes.add(target[8:-1])
    return inodes


def network_inodes():
    tcp, udp, https = set(), set(), set()
    for name in ('tcp', 'tcp6', 'udp', 'udp6'):
        for line in (PROC / 'net' / name).read_text().splitlines()[1:]:
            fields = line.split()
            inode = fields[9]
            if name.startswith('tcp'):
                tcp.add(inode)
                if fields[3] == '01' and fields[2].endswith(':01BB'):
                    https.add(inode)
            else:
                udp.add(inode)
    return tcp, udp, https


def provider_workers(postmaster):
    children = PROC / postmaster / 'task' / postmaster / 'children'
    for pid in children.read_text().split():
        try:
            title = (PROC / pid / 'cmdline').read_bytes().split(b'\0', 1)[0]
        except FileNotFoundError:
            continue
        if b': harness application' in title:
            yield pid


def has_client_credentials(pid):
    # Count unsafe variable names only. Never retain or report their values.
    with (PROC / pid / 'environ').open('rb') as source:
        for entry in source.read().split(b'\0'):
            key = entry.partition(b'=')[0]
            if key.startswith((b'PG', b'OPENAI_', b'CODEX_', b'CHATGPT_', b'OAUTH_')) or key in FORBIDDEN_ENV:
                return True
    return False


def monitor(client, postmaster, stop, output):
    counts = dict(samples=0, worker_https=0, client_udp=0, client_other_socket=0,
                  client_credential_env=0, unreadable=0)
    if not is_pid(postmaster):
        raise ValueError('invalid profile postmaster PID')
    deadline = time.monotonic() + 30 * 60
    while not stop.exists() and time.monotonic() < deadline:
        if (client / 'inference.ready').is_file():
            try:
                pid = (client / 'client.pid').read_text().strip()
                if not is_pid(pid):
                    raise ValueError('invalid acceptance client PID')
                sockets = socket_inodes(pid)
                tcp, udp, https = network_inodes()
                # Socket FDs can close while /proc table snapshots are read.
                sockets &= socket_inodes(pid)
                credentials = has_client_credentials(pid)
                found_provider = False
                if (client / 'inference.active').is_file():
                    for worker in provider_workers(postmaster):
                        try:
                            found_provider |= bool(socket_inodes(worker) & https)
                        except FileNotFoundError:
                            continue
                counts['samples'] += 1
                counts['worker_https'] += found_provider
                counts['client_udp'] += bool(sockets & udp)
                counts['client_other_socket'] += bool((sockets & tcp) or sockets - udp)
                counts['client_credential_env'] += credentials
            except (FileNotFoundError, ProcessLookupError):
                # Stop can race a normal client exit. It cannot make a sample pass.
                pass
            except OSError:
                counts['unreadable'] += 1
        time.sleep(0.05)
    output.write_text(json.dumps(counts, sort_keys=True) + '\n')


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def verify(trace, sockets):
    require(trace['extension'] == '0.0.1' and trace['state'] == 'completed', 'execution did not complete on 0.0.1')
    inferences, tools, events = (trace[k] for k in ('inferences', 'tools', 'events'))
    require(len(inferences) >= 3 and all(i['state'] == 'succeeded' and i['provider_kind'] == 'oauth_codex' and
            i['model'] and all(type(i[n]) is int and i[n] >= 0 for n in (
                'input_tokens', 'output_tokens', 'cached_input_tokens', 'reasoning_tokens', 'duration_ms'))
            for i in inferences), 'missing successful typed OAuth inference epochs')
    final_epoch = inferences[-1]['epoch']
    tool_epochs = {t['epoch'] for t in tools}
    require(len(tool_epochs) >= 2 and max(tool_epochs) < final_epoch, 'fewer than two tool-bearing epochs before final')
    require(all(t['operation'] and t['attempt'] and t['generation'] and t['received'] and
                t['completion'] and t['joined_evidence'] and t['report'] in {'committed', 'notCommitted'} and
                t['obligation'] == 'discharged' for t in tools), 'tool authority, evidence, or discharge unconfirmed')
    require([e['sequence'] for e in events] == list(range(1, len(events) + 1)), 'durable events are not contiguous')
    status = [e for e in events if e['kind'] == 'status']
    final = [e for e in events if e['kind'] == 'assistant_message' and e['epoch'] == final_epoch]
    require(len(final) == 1 and status and status[-1]['phase'] == 6 and final[0]['sequence'] < status[-1]['sequence'],
            'missing typed durable final followed by Completed')
    observations = [e for e in events if e['kind'] == 'tool_observation']
    observed = {e['operation']: e for e in observations}
    require(len(observations) == len(observed) and set(observed) == {t['operation'] for t in tools} and
            all(e['outcome'] in (1, 2) for e in observations), 'missing, declined, or unresolved tool observation')
    require(any(t['action'] in {'write_file', 'replace_text'} and observed[t['operation']]['outcome'] == 1 for t in tools),
            'no successful approved file write')
    require(any(t['action'] == 'run_shell' and observed[t['operation']]['outcome'] == 1 and
                observed[t['operation']]['exit_code'] == 0 for t in tools), 'no successful sandbox command')
    require(sockets['samples'] > 0 and sockets['worker_https'] > 0 and sockets['client_udp'] > 0 and
            sockets['client_other_socket'] == sockets['client_credential_env'] == sockets['unreadable'] == 0,
            'missing provider socket ownership proof or unexpected client authority')


def main(args):
    if len(args) == 5 and args[0] == 'monitor':
        _, client, postmaster, stop, output = args
        monitor(Path(client), postmaster, Path(stop), Path(output))
    elif len(args) == 3 and args[0] == 'verify':
        verify(*(json.loads(Path(name).read_text()) for name in args[1:]))
        print('PASS: scoped durable, tool, and socket evidence; operator must still review final and tests')
    else:
        raise ValueError('usage: live_csv_evidence.py monitor CLIENT_DIR POSTMASTER_PID STOP_FILE OUTPUT_JSON | verify TRACE_JSON SOCKET_JSON')


if __name__ == '__main__':
    try:
        main(sys.argv[1:])
    except (KeyError, TypeError, OSError, ValueError) as exc:
        # JSON decoding diagnostics could echo fields. Report rule text only.
        if type(exc) is ValueError:
            sys.exit(f'CSV evidence rejected: {exc}')
        sys.exit('CSV evidence rejected: missing, malformed or unreadable evidence')
