import http.server
import json
import socketserver
import threading
import time

FIRST_TURN_PROMPT = 'Read file_1.txt and report what it says.'

class MockProviderHandler(http.server.BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def do_POST(self):
        length = int(self.headers.get('Content-Length', '0'))
        body = json.loads(self.rfile.read(length).decode('utf-8'))
        items = body.get('input', [])
        prompt = ''
        calls = []
        outputs = []
        for it in items:
            if it.get('role') == 'user':
                prompt = it['content'][0]['text']
                calls = []
                outputs = []
            elif it.get('type') == 'function_call':
                calls.append(it.get('call_id'))
            elif it.get('type') == 'function_call_output':
                outputs.append(it.get('call_id'))

        self.send_response(200)
        self.send_header('Content-Type', 'text/event-stream')
        self.send_header('Connection', 'close')
        self.end_headers()

        def send_completed(output_items):
            frame = {
                'type': 'response.completed',
                'response': {
                    'id': 'resp_m4',
                    'output': output_items,
                    'usage': {'input_tokens': 10, 'output_tokens': 5},
                },
            }
            self.wfile.write(f'event: response.completed\ndata: {json.dumps(frame)}\n\n'.encode('utf-8'))
            self.wfile.flush()

        if prompt.startswith('m4_fast_ping'):
            send_completed([{'type': 'message', 'role': 'assistant',
                             'content': [{'type': 'output_text', 'text': 'pong'}]}])
            return

        if prompt == FIRST_TURN_PROMPT or prompt.startswith('m4_parallel '):
            demo = prompt == FIRST_TURN_PROMPT
            k = 1 if demo else int(prompt.split()[1])
            expected_ids = [f'call_m4_{i + 1}' for i in range(k)]
            if getattr(self.server, 'allocation_preview', False):
                for _ in range(4):
                    self.wfile.write(b'event: response.output_text.delta\r\ndata: {"type":"response.output_text.delta","delta":"working"}\r\n\r\n')
                    self.wfile.flush()
                    time.sleep(0.05)
            if not calls:
                out = []
                for i in range(k):
                    out.append({
                        'type': 'function_call',
                        'call_id': expected_ids[i],
                        'name': 'read_file',
                        'arguments': json.dumps({'path': f'file_{i + 1}.txt', 'offset': 0, 'limit': 64}) +
                                     (' ' * (1024 * [150, 112, 200, 108][i]) if getattr(self.server, 'pressure', False) else ''),
                    })
                send_completed(out)
            else:
                if outputs != expected_ids:
                    err = {'type': 'response.failed', 'response': {'error': {
                        'code': 'ordinal_order_mismatch',
                        'message': f'expected {expected_ids}, got {outputs}',
                    }}}
                    self.wfile.write(f'event: response.failed\ndata: {json.dumps(err)}\n\n'.encode('utf-8'))
                    return
                send_completed([{'type': 'message', 'role': 'assistant',
                                 'content': [{'type': 'output_text', 'text': 'Read file_1.txt.' if demo else f'ok:{len(outputs)}'}]}])
            return

        if prompt == 'm4_long_tool':
            expected_ids = ['call_slow_1', 'call_fast_2']
            if not calls:
                send_completed([
                    {'type': 'function_call', 'call_id': 'call_slow_1', 'name': 'read_file',
                     'arguments': json.dumps({'path': 'slow_tool.txt', 'offset': 0, 'limit': 64})},
                    {'type': 'function_call', 'call_id': 'call_fast_2', 'name': 'read_file',
                     'arguments': json.dumps({'path': 'fast_tool.txt', 'offset': 0, 'limit': 64})},
                ])
            else:
                if outputs != expected_ids:
                    err = {'type': 'response.failed', 'response': {'error': {
                        'code': 'ordinal_order_mismatch',
                        'message': f'expected {expected_ids}, got {outputs}',
                    }}}
                    self.wfile.write(f'event: response.failed\ndata: {json.dumps(err)}\n\n'.encode('utf-8'))
                    return
                send_completed([{'type': 'message', 'role': 'assistant',
                                 'content': [{'type': 'output_text', 'text': 'long_ok'}]}])
            return

        send_completed([{'type': 'message', 'role': 'assistant',
                         'content': [{'type': 'output_text', 'text': 'default'}]}])


class ThreadedHTTPServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True


def start_mock_provider():
    srv = ThreadedHTTPServer(('127.0.0.1', 0), MockProviderHandler)
    port = srv.server_address[1]
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    return srv, port
