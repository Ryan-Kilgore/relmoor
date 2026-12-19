#!/usr/bin/env python3
"""Drive the production curl socket adapter against a disposable HTTP/2 TLS listener."""
import argparse
import hashlib
import os
from pathlib import Path
import socket
import ssl
import subprocess
import sys
import threading

ROOT = Path(__file__).resolve().parents[2]
WHEELS = ROOT / '.local/application/http2-wheels'
PAYLOAD = bytes(range(256)) * 512


def provision_imports():
    for line in (ROOT / 'toolchain/application/http2.sha256').read_text().splitlines():
        digest, name = line.split()
        wheel = WHEELS / name
        if hashlib.sha256(wheel.read_bytes()).hexdigest() != digest:
            raise RuntimeError(f'fixture wheel digest differs: {name}')
        sys.path.insert(0, str(wheel))


class H2Server:
    def __init__(self, cert, key):
        self.tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        self.tls.minimum_version = ssl.TLSVersion.TLSv1_3
        self.tls.set_alpn_protocols(['h2'])
        self.tls.load_cert_chain(cert, key)
        self.listener = socket.create_server(('127.0.0.1', 0))
        self.listener.settimeout(.1)
        self.port = self.listener.getsockname()[1]
        self.stop = threading.Event()
        self.threads = []
        self.errors = []
        self.paths = []
        self.resets = []

    def __enter__(self):
        self.owner = threading.Thread(target=self.accept)
        self.owner.start()
        return self

    def __exit__(self, kind, *_):
        self.stop.set()
        self.owner.join(timeout=3)
        self.listener.close()
        for thread in self.threads:
            thread.join(timeout=3)
        if kind is None and (self.errors or self.owner.is_alive() or any(t.is_alive() for t in self.threads)):
            raise RuntimeError(f'HTTP/2 fixture did not retire cleanly: {self.errors}')

    def accept(self):
        while not self.stop.is_set():
            try:
                connection, peer = self.listener.accept()
            except TimeoutError:
                continue
            if not peer[0].startswith('127.'):
                connection.close()
                continue
            thread = threading.Thread(target=self.serve, args=(connection, len(self.threads) + 1))
            self.threads.append(thread)
            thread.start()

    def serve(self, sock, connection_id):
        from h2.config import H2Configuration
        from h2.connection import H2Connection
        from h2.events import ConnectionTerminated, RequestReceived, StreamReset
        from h2.exceptions import ProtocolError, StreamClosedError

        try:
            with sock:
                sock.settimeout(1)
                try:
                    stream = self.tls.wrap_socket(sock, server_side=True)
                except (ssl.SSLError, EOFError, TimeoutError, ConnectionResetError):
                    # Clients with the wrong CA/hostname abort before HTTP.
                    return
                with stream:
                    if stream.selected_alpn_protocol() != 'h2' or stream.version() != 'TLSv1.3':
                        raise RuntimeError('fixture negotiated unexpected TLS version or ALPN')
                    stream.settimeout(.05)
                    connection = H2Connection(config=H2Configuration(client_side=False, header_encoding='utf-8'))
                    connection.initiate_connection()
                    stream.sendall(connection.data_to_send())
                    responses = {}
                    while not self.stop.is_set():
                        try:
                            data = stream.recv(65536)
                        except TimeoutError:
                            continue
                        if not data:
                            break
                        for event in connection.receive_data(data):
                            if isinstance(event, ConnectionTerminated):
                                return
                            if isinstance(event, StreamReset):
                                self.resets.append((connection_id, event.stream_id))
                                responses.pop(event.stream_id, None)
                            if not isinstance(event, RequestReceived):
                                continue
                            headers = dict(event.headers)
                            if headers.get(':method') != 'GET' or headers.get('user-agent') != 'RELMOOR/0.0.1':
                                raise RuntimeError('fixture did not receive shared easy-handle policy')
                            path, sid = headers[':path'], event.stream_id
                            self.paths.append((path, connection_id, sid))
                            reply = [(':status', '200'), ('x-fixture-connection', str(connection_id)),
                                     ('x-fixture-tls', stream.version())]
                            if path == '/stream':
                                connection.send_headers(sid, reply)
                                responses[sid] = 0
                            elif path in ('/hold', '/slow'):
                                connection.send_headers(sid, reply)
                                connection.send_data(sid, b'ready')
                            elif path == '/retry':
                                connection.send_headers(sid, [(':status', '429'), *reply[1:], ('retry-after', '2')])
                                connection.send_data(sid, b'{"error":"fixture_rate_limit"}', end_stream=True)
                            elif path in ('/id', '/turn'):
                                connection.send_headers(sid, reply)
                                connection.send_data(sid, b'fixture-id', end_stream=True)
                            else:
                                raise RuntimeError(f'unexpected fixture path {path}')
                        for sid, offset in list(responses.items()):
                            while offset < len(PAYLOAD):
                                try:
                                    length = min(connection.local_flow_control_window(sid), connection.max_outbound_frame_size,
                                                 len(PAYLOAD) - offset)
                                    if length <= 0:
                                        break
                                    connection.send_data(sid, PAYLOAD[offset:offset + length],
                                                         end_stream=offset + length == len(PAYLOAD))
                                    offset += length
                                except StreamClosedError:
                                    offset = len(PAYLOAD)
                            if offset == len(PAYLOAD):
                                del responses[sid]
                            else:
                                responses[sid] = offset
                        if outgoing := connection.data_to_send():
                            stream.sendall(outgoing)
        except (BrokenPipeError, ConnectionResetError, ssl.SSLEOFError):
            pass
        except (OSError, ProtocolError, ValueError, RuntimeError) as error:
            self.errors.append(repr(error))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--driver', type=Path, required=True)
    parser.add_argument('cert', type=Path)
    parser.add_argument('key', type=Path)
    parser.add_argument('ca', type=Path)
    parser.add_argument('wrong_ca', type=Path)
    args = parser.parse_args()
    provision_imports()
    with H2Server(args.cert, args.key) as server:
        subprocess.run([args.driver, str(server.port), args.ca, args.wrong_ca], check=True, timeout=20,
                       env=dict(os.environ, LC_ALL='C'))
    requests = {path: [(conn, sid) for seen, conn, sid in server.paths if seen == path]
                for path in ('/id', '/hold', '/slow', '/stream', '/retry', '/turn')}
    if [len(requests[path]) for path in requests] != [2, 1, 1, 1, 1, 1]:
        raise RuntimeError(f'wrong request accounting: {requests}')
    if len({conn for received in requests.values() for conn, _ in received}) != 1:
        raise RuntimeError(f'HTTP/2 successful transfers did not reuse/multiplex one TLS association: {requests}')
    if requests['/hold'][0] not in server.resets:
        raise RuntimeError('cancel did not produce HTTP/2 RST_STREAM for the parked request')
    print('PASS: TLS listener observed one reused h2 connection and an isolated RST_STREAM; no HTTP on failed TLS/DNS')


if __name__ == '__main__':
    main()
