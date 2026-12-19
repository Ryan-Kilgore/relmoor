"""Exercise the packaged RELMOOR server on a disposable database in either worker mode."""

import argparse
import json
import ssl
import subprocess
import threading
import time
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'harness'))
from sql_session import Session
from runtime_cluster import require


def sse_frame(kind, fields):
    payload = json.dumps({"type": kind, **fields}, ensure_ascii=False, indent=2).encode()
    return b"event: " + kind.encode() + b"\r\n" + b"".join(b"data: " + part + b"\r\n"
                                                           for part in payload.split(b"\n")) + b"\r\n"


class Responses(BaseHTTPRequestHandler):
    def do_GET(self):
        try:
            require(self.path == '/v1/models' and self.headers['Authorization'] == 'Bearer fixture-bearer',
                    'wrong BYOK catalog route or bearer')
            code = self.server.model_status.pop(0)
            self.send_response(code)
            self.send_header('Content-Length', '0')
            if code == 429:
                self.send_header('Retry-After', '7')
            self.end_headers()
        except (AssertionError, IndexError, OSError) as exc:
            self.server.error = exc

    def do_POST(self):
        try:
            request = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
            latest = next(item for item in reversed(request['input']) if item.get('role') == 'user')
            prompt = latest['content'][0]['text']
            require(self.path == '/v1/responses' and self.headers['Authorization'] == 'Bearer fixture-bearer',
                    'wrong BYOK host, path or bearer')
            if prompt == 'hold for rpc interrupt':
                self.send_response(200)
                self.send_header('Content-Type', 'text/event-stream')
                self.end_headers()
                self.server.interrupt_started.set()
                require(self.server.interrupt_released.wait(10), 'live RPC cut did not release canceled provider')
                return
            if prompt == 'held-row exactly once':
                with self.server.invocation_lock:
                    self.server.held_invocations += 1
            require(prompt in ('held-row exactly once', 'display ceiling plus one', 'remember me',
                               'recall me', 'rpc committed without reply'), 'wrong provider prompt')
            overflow = prompt == 'display ceiling plus one'
            if prompt == 'rpc committed without reply':
                final, preview = 'committed', b''
            elif prompt in ('remember me', 'recall me'):
                expected = [('user', prompt)] if prompt == 'remember me' else [
                    ('user', 'remember me'), ('assistant', 'remembered'), ('user', 'recall me')]
                observed = [(item['role'], item['content'][0]['text']) for item in request['input']]
                require(observed == expected, 'provider memory was omitted, duplicated or reordered')
                final = 'remembered' if prompt == 'remember me' else 'recalled'
                preview = b''
            else:
                prefix = '\x01é中'
                final = prefix + 'x' * (1047552 + overflow - len(prefix.encode()))
                preview = b'' if overflow else sse_frame('response.output_text.delta', {'delta': prefix})
            completion = sse_frame('response.completed', {'response': {
                'id': f'resp_v2_{prompt.replace(" ", "_")}', 'status': 'completed', 'output': [
                    {'type': 'message', 'role': 'assistant', 'content': [{'type': 'output_text', 'text': final}]}
                ], 'usage': {'input_tokens': 29, 'output_tokens': 13, 'input_tokens_details': {'cached_tokens': 10}}
            }})
            self.send_response(200)
            self.send_header('Content-Type', 'text/event-stream')
            self.send_header('Content-Length', str(len(preview) + len(completion)))
            self.end_headers()
            require(self.server.preview.wait(5), 'never reached inference frontier')
            self.wfile.write(preview)
            self.wfile.flush()
            require(self.server.complete.wait(5), 'preview never arrived before final')
            self.wfile.write(completion)
        except (AssertionError, OSError, ValueError) as exc:
            self.server.error = exc

    def log_message(self, *_):
        pass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--disposable-dsn', required=True)
    parser.add_argument('--psql', default='psql')
    parser.add_argument('--client', required=True)
    parser.add_argument('--ca', required=True)
    parser.add_argument('--cert', required=True)
    parser.add_argument('--key', required=True)
    parser.add_argument('--port', required=True, type=int)
    args = parser.parse_args()
    psql = [args.psql, '-XAtq', '-v', 'ON_ERROR_STOP=1', '--dbname', args.disposable_dsn]

    def sql(query):
        return subprocess.check_output([*psql, '-c', query], text=True, timeout=5).strip()

    require(sql("SELECT extversion FROM pg_extension WHERE extname='harness'") == '0.0.1',
            'expected packaged v2 catalog')
    split = sql('SHOW harness.split_workers') == 'on'
    with ThreadingHTTPServer(('127.0.0.1', 0), Responses) as provider:
        provider.invocation_lock = threading.Lock()
        provider.held_invocations = 0
        provider.preview = threading.Event()
        provider.complete = threading.Event()
        provider.interrupt_started = threading.Event()
        provider.interrupt_released = threading.Event()
        provider.model_status = [401, 402, 429]
        provider.error = None
        tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        tls.load_cert_chain(args.cert, args.key)
        provider.socket = tls.wrap_socket(provider.socket, server_side=True)
        thread = threading.Thread(target=provider.serve_forever, daemon=True)
        thread.start()
        try:
            exercise(args, sql, psql, split, provider)
            require(provider.error is None, f'BYOK fixture error: {provider.error}')
            require(not provider.model_status, 'provider failure mapping fixture requests were not made')
        finally:
            provider.interrupt_released.set()
            provider.shutdown()
            thread.join()


def exercise(args, sql, psql, split, provider):
    ca_sql = Path(args.ca).read_text().replace("'", "''")
    sql(f"""
        SELECT harness.app_v2_add_ca('01010101-0101-0101-0101-010101010101',
            '04040404-0404-0404-0404-040404040404', '{ca_sql}');
        SELECT harness.app_v2_put_credential(
            '01010101-0101-0101-0101-010101010101', '03030303-0303-0303-0303-030303030303',
            0, 'openai_compatible', 'https://127.0.0.1:{provider.server_port}/v1',
            '04040404-0404-0404-0404-040404040404', 'fixture-bearer', true);
        SELECT harness.app_v2_put_credential(
            'a0a0a0a0-a0a0-a0a0-a0a0-a0a0a0a0a0a0', 'a1a1a1a1-a1a1-a1a1-a1a1-a1a1a1a1a1a1',
            0, 'oauth_codex', 'https://api.openai.com/v1', NULL, NULL, true);
        SELECT harness.app_v2_put_binding(
            '07070707-0707-0707-0707-070707070707', 1,
            '01010101-0101-0101-0101-010101010101', '02020202-0202-0202-0202-020202020202',
            1, 'workspace', decode('d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a', 'hex'),
            NULL, NULL, NULL, NULL, NULL, ARRAY[]::text[], ARRAY[]::integer[]);
        CREATE FUNCTION public.core3_live_verifier(uuid) RETURNS bigint
            LANGUAGE C STRICT AS 'harness', 'harness_app_v2_fixture_verifier';
        CREATE SEQUENCE public.fusion_abort_once;
        CREATE FUNCTION public.fusion_abort_at_commit() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN
            IF NEW.epoch = 1 AND EXISTS (SELECT FROM harness.app_execution
                    WHERE id=NEW.execution AND prompt='held-row exactly once')
                    AND nextval('public.fusion_abort_once') = 1 THEN
                RAISE EXCEPTION USING ERRCODE='40001', MESSAGE='fixture outer commit abort';
            END IF;
            RETURN NEW;
        END $$;
        CREATE CONSTRAINT TRIGGER fusion_abort AFTER INSERT ON harness.app_inference
            DEFERRABLE INITIALLY DEFERRED FOR EACH ROW EXECUTE FUNCTION public.fusion_abort_at_commit();
    """)
    deadline = time.monotonic() + 3
    while sql("SELECT public.core3_live_verifier('07070707-0707-0707-0707-070707070707')") == '0':
        require(time.monotonic() < deadline, 'fixture binding was not published by the lease holder')
        time.sleep(0.01)
    mode = '--live' if split else '--live-single'
    with Session([args.client, mode, args.ca, str(args.port)]) as client:
        session = uuid.UUID(hex=client.answer())
        executions = f"SELECT count(*) FROM harness.app_execution WHERE session='{session}'"
        capacity_rows = "SELECT count(*) FROM harness.app_v2_session WHERE labels @> '{\"test\":\"capacity-cut\"}'"
        capacity_receipts = ("SELECT count(*) FROM harness.app_v2_request "
                             "WHERE request_id='00000000-0000-0000-0000-000000000016'")
        require(sql(capacity_rows) == '0' and sql(capacity_receipts) == '0',
                'capacity refusal wrote a durable Open or receipt')
        require(sql(executions) == '0' and sql("""SELECT count(*) FROM harness.app_v2_request
            WHERE request_id IN ('00000000-0000-0000-0000-000000000019',
                                 '00000000-0000-0000-0000-00000000001a')""") == '0',
                'foreign credential refusal left durable work or receipts')
        if split:
            with Session(psql) as locker:
                holder = int(locker.execute(f"BEGIN; SELECT pg_backend_pid() FROM harness.app_session "
                                            f"WHERE id='{session}' FOR NO KEY UPDATE;"))
                client.send('locked')
                require(client.answer() == 'submitted', 'fixture did not submit Prompt')
                deadline = time.monotonic() + 3
                while sql(f"SELECT count(*) FROM pg_stat_activity WHERE backend_type='harness database' "
                          f"AND {holder} = ANY(pg_blocking_pids(pid))") != '1':
                    require(time.monotonic() < deadline, 'Prompt never entered the real database lock wait')
                    time.sleep(0.01)
                require(sql("SELECT pg_try_advisory_xact_lock(4859972357858807)") == 'f',
                        'registry revocation could overtake a locked Prompt')
                client.send('blocked')
                require(client.answer() == 'pong', 'no authenticated Pong while DB worker blocked')
                require(sql(executions) == '0', 'Prompt wrote before releasing the session row')
                require(locker.execute("COMMIT; SELECT 'released';") == 'released', 'could not release row')
            client.send('released')
        else:
            client.send('start')
        require(client.answer() == 'fusion aborted', 'outer commit was not aborted')
        require(sql(executions) == '0' and
                sql(f"SELECT count(*) FROM harness.app_v2_request WHERE session='{session}' AND kind=3") == '0' and
                sql(f"SELECT count(*) FROM harness.app_inference i JOIN harness.app_execution e ON e.id=i.execution WHERE e.session='{session}'") == '0' and
                sql(f"SELECT count(*) FROM harness.app_event WHERE session='{session}'") == '0',
                'aborted Prompt left durable rows')
        with provider.invocation_lock:
            require(provider.held_invocations == 0, 'provider received an aborted inference')
        client.send('retry fusion')
        require(client.answer() == 'committed', 'no committed/retried Prompt receipt')
        require(sql(executions) == '1', 'exact Prompt retry created another execution')
        client.send('drain')
        require(client.answer() == 'inferencing', 'did not reach committed inference frontier')
        provider.preview.set()
        require(client.answer() == 'preview', 'missing ephemeral Preview before provider final')
        require(sql(f"SELECT count(*) FROM harness.app_event WHERE session='{session}' AND kind='assistant_message'") == '0',
                'preview became durable before the provider final')
        provider.complete.set()
        final_cursor = int(client.answer())
        require(sql(f"""SELECT count(*) FROM harness.app_event WHERE session='{session}' AND kind='assistant_message'
                AND body IS NULL AND display_text IS NULL AND display_bytes=1047552""") == '1',
                'final text was not committed as a typed provider-context reference')
        require(int(sql(f"SELECT acknowledged FROM harness.app_session WHERE id='{session}'")) == final_cursor,
                'final cursor was not committed')
        with provider.invocation_lock:
            require(provider.held_invocations == 1, 'committed Prompt invoked provider more than once')
        require(sql(f"SELECT harness._app_v2_prune_requests('{session}', 8)") == '0',
                'pruning must not retire receipts from hot history')
        client.send('overflow')
        require(client.answer() == 'overflow rejected', 'provider display ceiling +1 was not rejected')
        require(sql(f"SELECT count(*) FROM harness.app_event WHERE session='{session}' AND kind='assistant_message'") == '1',
                'oversize provider result appended a durable AssistantMessage')
        latest = int(sql(f"SELECT latest FROM harness.app_session WHERE id='{session}'"))
        sql(f"""SELECT harness._app_v2_record_archive('{session}', 1, {latest},
                 'file:///synthetic-test-manifest.parquet', sha256('fixture'::bytea))""")
        require(sql(f"SELECT harness._app_v2_prune_requests('{session}', 8)") == '0',
                'archival cannot retire receipts before the TTL')
        sql(f"UPDATE harness.app_v2_request SET created_at = now() - interval '15 days' WHERE session='{session}'")
        require(sql(f"SELECT harness._app_v2_prune_requests('{session}', 1)") == '1' and
                sql(f"SELECT harness._app_v2_prune_requests('{session}', 8)") == '2' and
                sql(f"SELECT harness._app_v2_prune_requests('{session}', 8)") == '0',
                'archived receipt retirement must honor the batch limit and be idempotent')
        client.send(str(latest))
        require(client.answer() == 'stale attachment fenced', 'late detach/ACK did not match retired A')
        require(int(sql(f"SELECT acknowledged FROM harness.app_session WHERE id='{session}'")) == final_cursor,
                'late ACK advanced the stored cursor after replacement B attached')
        client.send('fenced')
        require(client.answer() == 'retention checked', 'missing wire-level CURSOR_EXPIRED cut')
        require(sql(executions) == '4', 'retry after receipt retirement duplicated a mutation')
        require(sql(capacity_rows) == '1' and sql(capacity_receipts) == '1',
                'same-key Open retry after attachment retirement did not commit exactly once')
        rpc_isolation(args, sql, psql, split, provider)
        require(sql("SELECT harness.app_v2_revoke_binding('07070707-0707-0707-0707-070707070707', 1)") == 't',
                'live binding revocation did not commit')
        client.send('revoked')
        require(client.answer() == 'both instances fenced', 'existing CLIENT instances kept revoked authority')
        require(sql(executions) == '4' and sql("""SELECT count(*) FROM harness.app_v2_request
            WHERE request_id='00000000-0000-0000-0000-00000000001b'""") == '0',
                'post-revocation Prompt left a durable mutation')

    cut = 'Ping during actual DB wait, no early receipt' if split else 'single-worker pairing and list'
    print(f'PASS: packaged HARNESS-LANES {cut}, CLIENT isolation, Preview, durable ceiling, overflow, cursor ACK and archival floor')

def rpc_isolation(args, sql, psql, split, provider):
    mode = '--rpc-live' if split else '--rpc-live-single'
    with Session([args.client, mode, args.ca, str(args.port)]) as peer:
        canceled, prompted, execution = peer.answer().split()
        canceled, prompted, execution = uuid.UUID(canceled), uuid.UUID(prompted), int(execution)
        require(provider.interrupt_started.wait(3), 'Interrupt target did not enter provider I/O')
        predicate = f"(session='{canceled}' AND kind=4) OR (session='{prompted}' AND kind=3)"
        receipts = f"SELECT count(*) FROM harness.app_v2_request WHERE {predicate}"
        if split:
            with Session(psql) as locker:
                holder = int(locker.execute('BEGIN; SELECT pg_backend_pid();'))
                # Lock both rows; the Control Interrupt and the independent
                # Prompt compete for the same DB worker, not for the same row.
                require(locker.execute(f"SELECT count(*) FROM (SELECT id FROM harness.app_session "
                                       f"WHERE id IN ('{canceled}','{prompted}') FOR NO KEY UPDATE) AS locked;") == '2',
                        'could not lock both RPC isolation rows')
                peer.send('submit')
                require(peer.answer() == 'queued', 'did not submit both mutations')
                until = time.monotonic() + 3
                while sql(f"SELECT count(*) FROM pg_stat_activity WHERE backend_type='harness database' "
                          f"AND {holder} = ANY(pg_blocking_pids(pid))") != '1':
                    require(time.monotonic() < until, 'both queued mutations bypassed the row-lock cut')
                    time.sleep(0.01)
                peer.send('blocked')
                require(peer.answer() == 'pong' and sql(receipts) == '0', 'early durable outcome under held lock')
                require(locker.execute("COMMIT; SELECT 'released';") == 'released', 'could not release mutation locks')
        else:
            peer.send('submit')
            require(peer.answer() == 'queued', 'did not submit both mutations')
        until = time.monotonic() + 3
        while sql(receipts) != '2':
            require(time.monotonic() < until, 'missing committed Prompt or Interrupt before resetting the RPC')
            time.sleep(0.01)
        admitted = sql(f"SELECT id FROM harness.app_execution WHERE session='{prompted}'")
        require(admitted.isdigit() and sql(f"SELECT state FROM harness.app_execution WHERE id={execution}") == 'canceled',
                'mutations did not commit exactly one Prompt and one cancellation')
        provider.interrupt_released.set()
        peer.send(admitted)
        require(peer.answer() == 'exact retry, replay, watch, list', 'missing live RPC isolation outcomes')
        require(sql(receipts) == '2' and sql(f"SELECT id FROM harness.app_execution WHERE session='{prompted}'") == admitted,
                'retry after losing the RPC receipt duplicated a mutation')
    print(f'PASS: parked cap-sized ListSessions, Watch STOP, contiguous replay, Prompt receipt loss and Interrupt (split={int(split)})')



if __name__ == '__main__':
    main()
