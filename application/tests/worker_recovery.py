"""Restart the lease holder while all eight handoffs on a secondary are occupied."""
import http.server
import json
import subprocess
import threading

from runtime_v2 import PG, fixture, require, wait_until
from sql_session import Session


def recovery(assets):
    release = threading.Event()

    class Responses(http.server.BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers['Content-Length']))
            if not release.wait(30):
                return
            event = {'type': 'response.completed', 'response': {'id': 'resp_restart', 'status': 'completed',
                     'usage': {'input_tokens': 1, 'output_tokens': 1}, 'output': [{'type': 'message', 'role': 'assistant',
                     'content': [{'type': 'output_text', 'text': 'x'}]}]}}
            self.send_response(200)
            self.send_header('Content-Type', 'text/event-stream')
            self.end_headers()
            try:
                self.wfile.write(f'event: response.completed\ndata: {json.dumps(event)}\n\n'.encode())
            except (BrokenPipeError, ConnectionResetError):
                pass

    with http.server.ThreadingHTTPServer(('127.0.0.1', 0), Responses) as provider:
        thread = threading.Thread(target=provider.serve_forever, daemon=True)
        thread.start()
        try:
            with fixture(assets, evidence=True, environment={'RELMOOR_SPLIT_WORKERS': '1',
                    'RELMOOR_PROVIDER_TEST_BASE_URL': f'http://127.0.0.1:{provider.server_port}'}) as f:
                f.psql('ALTER SYSTEM SET harness.db_workers = 3')
                f.restart()
                args = [assets / 'harness-stream-test', f.port, f.private / 'ca.crt',
                        f.private / 'pairing.key', f.directory / 'sessions.csv']
                f.ping()
                worker_query = "SELECT pid FROM pg_stat_activity WHERE backend_type='harness database'"
                lease = """SELECT pid FROM pg_locks WHERE locktype='advisory' AND granted AND objsubid=1
                           AND (classid::bigint << 32) + objid::bigint = 4859972357858806"""
                with Session([PG / 'psql', '-XAtq', '-h', f.state / 's', '-U', 'core3_admin',
                              '-d', 'postgres', '-v', 'ON_ERROR_STOP=1']) as observer:
                    backend = observer.execute('SELECT pg_backend_pid();')
                    for iteration in range(2):
                        before = set(f.psql(worker_query).splitlines())
                        require(len(before) == 3, 'expected all three DB workers')
                        primary = int(f.psql(lease))
                        require(str(primary) in before, 'missing primary lease')
                        # A ready-work scan may race fused prompt admission on another worker.
                        # Defer that scan exactly as a busy execution row would.
                        f.psql(f"""CREATE OR REPLACE FUNCTION public.hold_other_workers() RETURNS trigger
                            LANGUAGE plpgsql AS $$ BEGIN
                              IF NEW.epoch=1 AND NEW.worker_index <> {iteration + 1} THEN
                                RAISE lock_not_available;
                              END IF;
                              RETURN NEW;
                            END $$;""")
                        if iteration == 0:
                            f.psql("CREATE TRIGGER hold_other_workers BEFORE INSERT ON harness.app_inference "
                                   "FOR EACH ROW EXECUTE FUNCTION public.hold_other_workers()")
                        release.clear()
                        with subprocess.Popen(args, stdout=subprocess.DEVNULL,
                                stderr=subprocess.PIPE, text=True) as client:
                            try:
                                def held():
                                    if client.poll() is not None:
                                        raise AssertionError(client.stderr.read())
                                    rows = f.psql("SELECT execution FROM harness.app_inference WHERE state='started' "
                                                  f"AND epoch=1 AND worker_index={iteration + 1}").splitlines()
                                    return list(map(int, rows)) if len(rows) == 8 else None
                                try:
                                    executions = wait_until(held, timeout=15)
                                except TimeoutError as exc:
                                    state = f.psql("SELECT worker_index, epoch, state, count(*) FROM harness.app_inference "
                                                   "GROUP BY 1,2,3 ORDER BY 1,2,3")
                                    raise AssertionError(f"secondary {iteration + 1} did not fill its handoffs: {state}") from exc
                                ids = ','.join(map(str, executions))
                                require(f.psql(f'SELECT pg_terminate_backend({primary})') == 't', 'worker termination failed')
                                wait_until(lambda: f.psql(f"SELECT count(*) FROM harness.app_inference "
                                    f"WHERE execution IN ({ids}) AND epoch=1 AND state='abandoned'") == '8', timeout=12)
                                wait_until(lambda: len(set(f.psql(worker_query).splitlines()) - before) == 3)
                                require(observer.execute('SELECT pg_backend_pid();') == backend, 'observer connection changed')
                                release.set()
                                wait_until(lambda: f.psql(f"SELECT count(*) FROM harness.app_execution WHERE id IN ({ids}) "
                                    "AND epoch=2 AND interruptions=1 AND state='completed'") == '8', timeout=15)
                                require(client.wait(timeout=8) == 75, f'expected association loss: {client.stderr.read()}')
                            finally:
                                release.set()
                                if client.poll() is None:
                                    client.terminate()
                        f.ping()
                print('PASS: two primary restarts fenced active and idle secondary workers, recovered eight '
                      'inferences each, and preserved the observer connection', flush=True)
        finally:
            release.set()
            provider.shutdown()
            thread.join()
