"""Concurrent requests after commit or writer death, on a disposable v2 database.

Run: python3 application/tests/server_v2_session_race.py --disposable-dsn DSN
The fixture creates two small durable scopes in that test database only. Its
connection needs the extension owner and pg_terminate_backend permissions.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import time
import uuid


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'harness'))
from sql_session import Session
from runtime_cluster import require


def cut(command, saved):
    owner, workspace, key = (uuid.uuid4() for _ in range(3))
    open_sql = f"""SELECT r.session::text || '|' || coalesce(r.replayed,false)::text
        FROM harness._app_v2_session_command(1,'{owner}','{workspace}','{key}',sha256('race'::bytea),
            NULL,0,'fixture-model',NULL,NULL,NULL,NULL,NULL) r WHERE r.outcome=0;"""

    def control(sql):
        result = subprocess.run([*command, '-c', sql], check=True, text=True, capture_output=True, timeout=8)
        return result.stdout.strip()

    with Session(command) as first, Session(command) as second:
        writer = int(first.execute('SELECT pg_backend_pid();'))
        waiter = int(second.execute('SELECT pg_backend_pid();'))
        first.send("BEGIN; SET LOCAL synchronous_commit=off;")
        first_id, first_replayed = first.execute(open_sql).split('|')
        require(first_replayed == 'false', 'first request reused unexpected durable receipt')
        require(first.execute('SHOW synchronous_commit;') == 'on', 'Open did not force durable commit')
        second.send(open_sql)
        deadline = time.monotonic() + 5
        while control(f'SELECT {writer} = ANY(pg_blocking_pids({waiter}));') != 't':
            require(time.monotonic() < deadline, 'second request did not wait for idempotence authority')
            time.sleep(0.02)
        require(control(f"SELECT count(*) FROM harness.app_v2_request WHERE request_id='{key}';") == '0',
                'response became visible before commit')
        if saved:
            first.send('COMMIT;')  # No first command receipt is delivered to the retrying client.
        else:
            require(control(f'SELECT pg_terminate_backend({writer}, 5000);') == 't', 'failed to end uncommitted writer')
        next_id, replayed = second.answer().split('|')
        require((next_id == first_id) == saved and (replayed == 'true') == saved,
                'retry misclassified the first transaction boundary')
        # psql completes implicit commit before starting the next statement.
        require(second.execute('SELECT 1;') == '1', 'retry transaction did not finish')
        require(control(f"""SELECT (count(*)=1 AND bool_and(session='{next_id}')) FROM harness.app_v2_request
            WHERE (owner,workspace,request_id)=('{owner}','{workspace}','{key}');""") == 't',
                'retry published other than one exact durable result')
        require(control(f"""SELECT count(*) FROM harness.app_v2_session
            WHERE (owner,workspace)=('{owner}','{workspace}');""") == '1', 'duplicate session survived the cut')


def begin_order(command):
    owner, workspace = (uuid.uuid4() for _ in range(2))
    args = f"'{owner}','{workspace}',gen_random_uuid(),sha256('begin-order'::bytea)"
    with Session(command) as first, Session(command) as second:
        first.execute(f"""SELECT harness.app_v2_put_credential('{owner}',gen_random_uuid(),0,
            'oauth_codex','https://api.openai.com/v1',NULL,NULL,true);""")
        executions = []
        for prompt in ('older', 'newer'):
            session = first.execute(f"""SELECT session FROM harness._app_v2_session_command(
                1,{args},NULL,0,'fixture-model',NULL,NULL,NULL,NULL,NULL);""")
            executions.append(int(first.execute(f"""SELECT execution FROM harness._app_v2_session_command(
                3,{args},'{session}',0,NULL,'{prompt}',NULL,NULL,NULL,NULL);""")))
        older, newer = executions
        target = f'SELECT disposition FROM harness._app_v2_begin({newer},NULL,NULL);'
        second.send('BEGIN;')
        require(second.execute(target) == '0', 'target bypassed an unlocked older row')
        first.send('BEGIN;')
        require(first.execute(f'SELECT id FROM harness.app_execution WHERE id={older} FOR UPDATE NOWAIT;')
                == str(older), 'declined targeted Begin retained an older lock')
        require(second.execute(target) == '3', 'target did not skip older locked row')
        second.send('ROLLBACK;')
        require(second.execute(f"""SELECT state,epoch,
            (SELECT count(*) FROM harness.app_inference WHERE execution={newer}),
            (SELECT count(*) FROM harness.app_event WHERE execution={newer} AND phase=2)
            FROM harness.app_execution WHERE id={newer};""") == 'ready|0|0|0',
            'rolled-back Begin left an execution or event partially advanced')
        require(second.execute(target) == '3', 'target retry did not claim exactly one inference')
        first.send('ROLLBACK;')
        require(first.execute(f'SELECT execution FROM harness._app_v2_begin(NULL::bigint,NULL,NULL);')
                == str(older), 'regular Begin did not pick up the older row after unlock')

        exhausted_session = first.execute(f"""SELECT session FROM harness._app_v2_session_command(
            1,{args},NULL,0,'fixture-model',NULL,NULL,NULL,NULL,NULL);""")
        exhausted = int(first.execute(f"""SELECT execution FROM harness._app_v2_session_command(
            3,{args},'{exhausted_session}',0,NULL,'exhausted',NULL,NULL,NULL,NULL);"""))
        first.send(f'UPDATE harness.app_execution SET epoch=24 WHERE id={exhausted};')
        require(first.execute(f'SELECT disposition FROM harness._app_v2_begin({exhausted},NULL,NULL);') == '0',
                'targeted Begin attempted to allocate an exhausted epoch')
        require(first.execute('SELECT disposition FROM harness._app_v2_begin(NULL::bigint,NULL,NULL);') == '2',
                'regular Begin did not report progress for an exhausted execution')
        require(first.execute(f"""SELECT state,epoch,
            (SELECT count(*) FROM harness.app_event WHERE execution={exhausted} AND phase=7)
            FROM harness.app_execution WHERE id={exhausted};""") == 'failed|24|1',
            'exhausted execution did not receive its terminal event')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--disposable-dsn', required=True)
    parser.add_argument('--psql', default=os.environ.get('PSQL', 'psql'))
    args = parser.parse_args()
    command = [args.psql, '-XAtq', '-v', 'ON_ERROR_STOP=1', '--dbname', args.disposable_dsn]
    cut(command, saved=True)
    cut(command, saved=False)
    begin_order(command)
    print('PASS: Begin preserves oldest claimable order across two connections')
    print('PASS: exact concurrent Open retry across committed and aborted writer boundaries')


if __name__ == '__main__':
    main()
