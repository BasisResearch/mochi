#!/usr/bin/env python3
"""Capture a private workspace's native refresh request without applying a reply.

The owned HTTP recorder deliberately refuses with HTTP500. This is setup, never
a successful benchmark. A full backup and full recursive diff bracket refresh.
"""
import argparse
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from pathlib import Path
import subprocess
import threading


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('client', type=Path)
    ap.add_argument('workspace_backup', type=Path)
    ap.add_argument('out', type=Path)
    a = ap.parse_args()
    client, backup, out = (p.resolve() for p in [a.client, a.workspace_backup, a.out])
    out.mkdir(parents=True, exist_ok=False)
    (out / 'client/ws').mkdir(parents=True)
    ws = out / 'client/ws/stale0'
    subprocess.run(['cp', '-a', str(backup), str(ws)], check=True)
    own_backup = out / 'stale0.bak'
    subprocess.run(['cp', '-a', str(ws), str(own_backup)], check=True)

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            count = int(self.headers['Content-Length'])
            with (out / 'refresh.request.bin').open('wb') as f:
                while count:
                    chunk = self.rfile.read(min(count, 1048576))
                    if not chunk:
                        raise RuntimeError('short native request')
                    f.write(chunk)
                    count -= len(chunk)
            self.send_response(500)
            self.send_header('Content-Length', '0')
            self.send_header('Connection', 'close')
            self.end_headers()

    server = HTTPServer(('127.0.0.1', 0), Handler)
    thread = threading.Thread(target=server.handle_request, daemon=True)
    thread.start()
    env = dict(os.environ, MOCHI_AUTO_UPGRADE='0', MOCHI_CAS='0',
               MOCHI_TOKEN='private-cove-dogfood', LEAN_NUM_THREADS='6')
    env.pop('MOCHI_REMOTE', None)
    command = [str(client), 'refresh', 'stale0', '--json', '--remote',
               f'http://127.0.0.1:{server.server_port}']
    try:
        with (out / 'capture.out').open('wb') as so, (out / 'capture.err').open('wb') as se:
            result = subprocess.run(command, cwd=out / 'client', env=env,
                                    stdout=so, stderr=se, timeout=60)
        assert result.returncode == 1
        assert (out / 'refresh.request.bin').stat().st_size > 0
    finally:
        thread.join(timeout=5)
        server.server_close()
        with (out / 'full-diff.log').open('wb') as diff:
            code = subprocess.run(['diff', '-r', str(own_backup), str(ws)], stdout=diff).returncode
        assert code == 0, 'failed recorder refresh unexpectedly edited the workspace'
    (out / 'capture.json').write_text(json.dumps(dict(argv=command, expected_refusal=1,
                                                     full_diff_exit=code), indent=2) + '\n')


if __name__ == '__main__':
    main()
