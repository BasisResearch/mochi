#!/usr/bin/env python3
"""Profile unchanged full-clone client against an exact retained loopback reply.

The server streams canonical object/log bytes. It does not interpret requests
other than the precise empty-store pull, and it never contacts production.
This isolates client work from daemon boot/planning. Run one own profile at a time.
"""
import argparse
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import resource
import subprocess
import threading
import time


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def nat(n):
    result = bytearray()
    while n >= 128:
        result.append((n & 127) | 128)
        n >>= 7
    result.append(n)
    return bytes(result)


def same(a, b):
    with a.open('rb') as x, b.open('rb') as y:
        while True:
            aa, bb = x.read(1048576), y.read(1048576)
            if aa != bb:
                return False
            if not aa:
                return True


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('client', type=Path)
    ap.add_argument('store', type=Path)
    ap.add_argument('out', type=Path)
    ap.add_argument('--perf', action='store_true')
    args = ap.parse_args()
    client, store, out = (p.resolve() for p in [args.client, args.store, args.out])
    if out.exists() or store == out or store in out.parents:
        ap.error('OUT must be new and outside the retained store')
    out.mkdir(parents=True)
    files = [store / '.mochi' / n for n in ['objects', 'log']]
    lengths = [nat(p.stat().st_size) for p in files]
    total = 2 + sum(len(n) + p.stat().st_size for n, p in zip(lengths, files))
    expected = bytes([3, 1, 0, 32]) + hashlib.sha256(b'').digest() + b'\0'
    requests = []

    class Handler(BaseHTTPRequestHandler):
        protocol_version = 'HTTP/1.1'

        def log_message(self, *a):
            pass

        def do_POST(self):
            count = int(self.headers.get('Content-Length', '0'))
            if self.path != '/api/v1/read' or count != len(expected):
                self.send_error(400)
                return
            body = self.rfile.read(count)
            if body != expected:
                self.send_error(400)
                return
            requests.append(dict(path=self.path, request_sha256=hashlib.sha256(body).hexdigest(),
                                 response_bytes=total))
            self.send_response(200)
            self.send_header('Content-Type', 'application/octet-stream')
            self.send_header('Content-Length', str(total))
            self.send_header('Connection', 'close')
            self.end_headers()
            self.wfile.write(bytes([3, 1]))
            for prefix, p in zip(lengths, files):
                self.wfile.write(prefix)
                with p.open('rb') as f:
                    while data := f.read(1048576):
                        self.wfile.write(data)
            self.wfile.flush()

    server = ThreadingHTTPServer(('127.0.0.1', 0), Handler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    env = dict(os.environ, MOCHI_AUTO_UPGRADE='0', MOCHI_CAS='0', LEAN_NUM_THREADS='6',
               MOCHI_TOKEN='private-clone-profile', PERF_BUILDID_DIR=str(out / 'buildids'))
    for name in ['MOCHI_REMOTE', 'MOCHID_FOOTPRINT']:
        env.pop(name, None)
    command = [str(client), 'clone', f'http://127.0.0.1:{server.server_port}', str(out / 'clone')]
    if args.perf:
        command = ['perf', 'record', '--no-buildid-cache', '--clockid', 'mono', '-e', 'cpu-clock:u',
                   '-F', '99', '-m', '256', '-o', str(out / 'perf.data'), '--', *command]
    report = dict(client_sha256=sha(client), store_sha256={p.name: sha(p) for p in files},
                  command=command, profiling=args.perf)
    start = time.monotonic_ns()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        with (out / 'stdout').open('wb') as so, (out / 'stderr').open('wb') as se:
            r = subprocess.run(command, cwd=out, env=env, stdout=so, stderr=se, timeout=300)
        later = resource.getrusage(resource.RUSAGE_CHILDREN)
        report.update(seconds=(time.monotonic_ns()-start)/1e9, exit=r.returncode,
                      cpu_s=later.ru_utime + later.ru_stime - before.ru_utime - before.ru_stime,
                      client_user_s=later.ru_utime - before.ru_utime,
                      client_system_s=later.ru_stime - before.ru_stime,
                      client_peak_kib=later.ru_maxrss,
                      requests=requests)
        if r.returncode != 0:
            raise RuntimeError('clone failed; inspect stderr')
        assert len(requests) == 1
        report['literal_byte_equality'] = {p.name: same(p, out / 'clone/.mochi' / p.name) for p in files}
        assert all(report['literal_byte_equality'].values())
        assert report['store_sha256'] == {p.name: sha(p) for p in files}
        report['passed'] = True
        if args.perf:
            with (out / 'perf-report.txt').open('wb') as f:
                subprocess.run(['perf', 'report', '--stdio', '--no-children', '--percent-limit', '.3',
                                '-s', 'comm,symbol,dso', '-i', str(out / 'perf.data')],
                               env=env, stdout=f, check=True)
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=2)
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
