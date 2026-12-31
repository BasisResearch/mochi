#!/usr/bin/env python3
"""Full/compact status parity and --from's compact transport, on private stores."""
import argparse
import http.client
import http.server
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import threading
import time
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis


def main():
    repo = Path(__file__).resolve().parents[2]
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mochi', type=Path, default=repo/'spec/.lake/build/bin/mochi')
    p.add_argument('--mochid', type=Path, default=repo/'spec/.lake/build/bin/mochid')
    a = p.parse_args()
    cli, server = str(a.mochi.resolve()), str(a.mochid.resolve())
    env = {k: v for k, v in os.environ.items() if not k.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(LEAN_NUM_THREADS='6', MOCHI_LEAN_THREADS='6', MOCHI_AUTO_UPGRADE='0',
               MOCHI_NO_MIRROR='1', MOCHI_DISK_FLOOR='1G')
    checks = 0
    with tempfile.TemporaryDirectory(prefix='mochi-status-basis-') as tmp:
        root = Path(tmp)
        for mode in ('serve',):
            base = root/mode
            store, source, client = [base/n for n in ('store', 'source', 'client')]
            for d in (store, source, client):
                d.mkdir(parents=True)
            (source/'edit.txt').write_text('base\n')
            (source/'gone.txt').write_text('delete me\n')

            def run(words, cwd=client, remote=None, expected=0):
                result = subprocess.run([cli, *words, *(['--remote', remote] if remote else [])],
                    cwd=cwd, env=env, capture_output=True, timeout=60)
                assert result.returncode == expected, (words, result.returncode, result.stdout, result.stderr)
                return result.returncode, result.stdout, result.stderr

            env.update(genesis(cli, server, store, source))
            with socket.socket() as reserve:
                reserve.bind(('127.0.0.1', 0))
                port = reserve.getsockname()[1]
            url = f'http://127.0.0.1:{port}'
            logpath = base/'daemon.log'
            with logpath.open('wb') as log:
                daemon = subprocess.Popen([server, 'serve', '--plan-pool', '1',
                    '--port', str(port)],
                    cwd=store, env=env, stdout=log, stderr=log)
            requests = []
            compact = True
            forbid_second_full = False
            full_count = 0

            class Proxy(http.server.BaseHTTPRequestHandler):
                def log_message(self, *args):
                    pass

                def do_GET(self):
                    self.forward()

                def do_POST(self):
                    self.forward()

                def forward(self):
                    nonlocal full_count
                    body = self.rfile.read(int(self.headers.get('Content-Length', '0')))
                    requests.append((self.command, self.path))
                    if (not compact and (self.path.startswith('/api/cli/basis/') or
                                         self.path == '/api/cli/status')):
                        self.send_response(404)
                        self.end_headers()
                        return
                    if self.path.startswith('/api/v1'):
                        full_count += 1
                        if forbid_second_full and full_count > 1:
                            self.send_response(503)
                            self.end_headers()
                            return
                    connection = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
                    try:
                        connection.request(self.command, self.path, body,
                            {'Content-Type': 'application/octet-stream'})
                        reply = connection.getresponse()
                        data = reply.read()
                        self.send_response(reply.status)
                        self.end_headers()
                        self.wfile.write(data)
                    finally:
                        connection.close()

            proxy = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Proxy)
            thread = threading.Thread(target=proxy.serve_forever, daemon=True)
            thread.start()
            proxyurl = f'http://127.0.0.1:{proxy.server_port}'
            try:
                deadline = time.monotonic()+30
                while 'ready on' not in logpath.read_text():
                    assert daemon.poll() is None and time.monotonic() < deadline, logpath.read_text()
                    time.sleep(.02)
                run(['workspace', 'new', 'old', '--base', '1'], remote=proxyurl)
                old = client/'ws/old'
                # Cold and warm historical bases, in text and JSON; then edits.
                for changed in (False, True):
                    if changed:
                        (old/'edit.txt').write_text('my edit\n')
                        (old/'added.txt').write_text('my addition\n')
                        (old/'gone.txt').unlink()
                    for json in ([], ['--json']):
                        compact = False
                        full = run(['workspace', 'status', 'old', *json], remote=proxyurl)
                        compact = True
                        reference = run(['workspace', 'status', 'old', *json], remote=proxyurl)
                        assert full == reference, (mode, changed, json, full, reference)
                        checks += 1
                run(['workspace', 'new', 'writer', '--base', '1'], remote=proxyurl)
                (client/'ws/writer/upstream.txt').write_text('upstream\n')
                run(['land', '--agent', 'writer', '--intent', 'unrelated upstream file', 'writer'], remote=proxyurl)
                saved = {str(f.relative_to(old)): f.read_bytes() for f in old.rglob('*') if f.is_file()}
                # The first full request creates the destination. The status
                # helper must use the supported compact route for the carry.
                full_count = 0
                requests.clear()
                forbid_second_full = True
                run(['workspace', 'new', 'new', '--base', '2', '--from', 'old'], remote=proxyurl)
                new = client/'ws/new'
                assert (new/'edit.txt').read_text() == 'my edit\n', (mode, 'edit not carried', requests)
                assert (new/'added.txt').read_text() == 'my addition\n'
                assert not (new/'gone.txt').exists()
                assert (new/'upstream.txt').read_text() == 'upstream\n'
                assert (new/'.mochi/base').read_text().strip() == '2'
                assert saved == {str(f.relative_to(old)): f.read_bytes() for f in old.rglob('*') if f.is_file()}
                assert full_count == 1 and ('GET', '/api/cli/diff-basis/1') in requests, requests
                checks += 7
                forbid_second_full = False
                # A cache may outlive a request's pinned publication. An
                # unlanded base must still get the original refusal.
                basefile = old/'.mochi/base'
                original_base = basefile.read_bytes()
                try:
                    basefile.write_text('999999\n')
                    compact = False
                    full = run(['workspace', 'status', 'old'], remote=proxyurl, expected=1)
                    compact = True
                    reference = run(['workspace', 'status', 'old'], remote=proxyurl, expected=1)
                    assert full == reference and b'has not landed' in full[2]
                    checks += 1
                finally:
                    basefile.write_bytes(original_base)
                # A refused sibling retains its original basis and local edit.
                for who in ('alice', 'bob'):
                    run(['workspace', 'new', who, '--base', '2'], remote=proxyurl)
                    (client/f'ws/{who}/edit.txt').write_text(who+' side\n')
                run(['land', '--agent', 'alice', 'alice'], remote=proxyurl)
                _, _, refusal = run(['land', '--agent', 'bob', 'bob'], remote=proxyurl, expected=1)
                assert b'private proposal' in refusal
                assert (client/'ws/bob/.mochi/base').read_text().strip() == '2'
                assert (client/'ws/bob/edit.txt').read_text() == 'bob side\n'
                run(['workspace', 'new', 'current', '--base', 'head'], remote=proxyurl)
                assert (client/'ws/current/edit.txt').read_text() == 'alice side\n'
                for json in ([], ['--json']):
                    compact = False
                    full = run(['workspace', 'status', 'bob', *json], remote=proxyurl)
                    compact = True
                    reference = run(['workspace', 'status', 'bob', *json], remote=proxyurl)
                    assert full == reference, (mode, 'bob', json, full, reference)
                    assert b'edit.txt' in full[1]
                    checks += 2
            finally:
                proxy.shutdown()
                proxy.server_close()
                thread.join()
                daemon.terminate()
                try:
                    daemon.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    daemon.kill()
                    daemon.wait()
    print(f'checks {checks}, mismatches 0; full/compact status and carry')


if __name__ == '__main__':
    main()
