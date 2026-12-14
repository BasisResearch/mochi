#!/usr/bin/env python3
"""Create a real two-author resolve fixture on a fresh private history copy.

Never contacts production. Copies only immutable store data, creates workspaces
through Mochi, edits its own probe file, and captures the native resolve request
without sending it to the daemon. The input store and source workspaces stay put.
"""
import argparse
import hashlib
import http.server
import json
import os
from pathlib import Path
import socket
import subprocess
import threading
import time


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ('mochi', 'mochid', 'history', 'out'):
        ap.add_argument(name, type=Path)
    ap.add_argument('--source-head', required=True, type=int)
    ap.add_argument('--flags', type=Path)
    args = ap.parse_args()
    mochi, mochid, history, out = (getattr(args, k).resolve() for k in ('mochi', 'mochid', 'history', 'out'))
    out.mkdir(parents=True, exist_ok=False)
    store = out/'store'
    (store/'.mochi').mkdir(parents=True)
    original = {name: sha(history/'.mochi'/name) for name in ('objects', 'log')}
    for name in original:
        subprocess.run(['cp', '--reflink=auto', str(history/'.mochi'/name), str(store/'.mochi'/name)], check=True)
    if args.flags:
        (store/'.mochi-flags').write_bytes(args.flags.read_bytes())
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G', PYTHONDONTWRITEBYTECODE='1')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHID_FOOTPRINT', 'MOCHI_AUTO_UPGRADE', 'MOCHI_LEANFACTS'):
        env.pop(key, None)
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    url = f'http://127.0.0.1:{port}'
    logpath = out/'daemon.log'
    with logpath.open('wb') as log:
        daemon = subprocess.Popen([str(mochid), 'serve', '--hot', '--no-mapped', '--plan-pool', '1', '--port', str(port)],
                                  cwd=store, env=env, stdout=log, stderr=log)
    steps = []
    def cli(words, expected=(0,)):
        start = time.monotonic()
        p = subprocess.run([str(mochi), *words, '--remote', url], cwd=store, env=env, capture_output=True, timeout=900)
        label = f'{len(steps):02d}-{words[0]}'
        (out/(label+'.out')).write_bytes(p.stdout)
        (out/(label+'.err')).write_bytes(p.stderr)
        steps.append(dict(args=words, exit=p.returncode, seconds=time.monotonic()-start))
        (out/'setup.json').write_text(json.dumps(steps, indent=2)+'\n')
        assert p.returncode in expected, (words, p.returncode, p.stdout[:300], p.stderr[:300])
        return p.stdout
    try:
        deadline = time.monotonic()+600
        while 'ready on' not in logpath.read_text():
            assert daemon.poll() is None and time.monotonic() < deadline, logpath.read_text()[-1000:]
            time.sleep(.1)
        cli(['workspace', 'new', 'resolve-setup', '--base', 'head'])
        probe = 'c27-resolve-speed-probe.txt'
        assert not (store/'ws/resolve-setup'/probe).exists(), 'probe already exists in this history'
        (store/'ws/resolve-setup'/probe).write_text('base resolve probe\n')
        seed = json.loads(cli(['land', '--intent', 'private resolve fixture seed', 'resolve-setup', '--json']))['change']
        for name in ('resolve-alice', 'resolve-bob'):
            cli(['workspace', 'new', name, '--base', 'head'])
        (store/'ws/resolve-alice'/probe).write_text('alice side\n')
        (store/'ws/resolve-bob'/probe).write_text('bob side nonempty\n')
        cli(['land', '--intent', 'private alice side', 'resolve-alice', '--json'])
        bob = json.loads(cli(['land', '--intent', 'private bob side', 'resolve-bob', '--json'], (3,)))
        cli(['refresh', 'resolve-bob'], (0, 3, 4))
        (store/'ws/resolve-bob'/probe).write_text('alice side\nbob side nonempty\nmerged private resolve\n')
        conflicts = json.loads(cli(['conflicts', '--json'], (4,)))
        ids = [item['id'] for item in conflicts['items'] if item['open']]
        assert any(i.startswith('F') for i in ids) and f'L{bob["change"]}' in ids, ids
        class Capture(http.server.BaseHTTPRequestHandler):
            def do_POST(self):
                assert self.path == '/api/v1', self.path
                (out/'resolve.request.bin').write_bytes(self.rfile.read(int(self.headers['Content-Length'])))
                self.send_response(503)
                self.end_headers()
                self.wfile.write(b'private request captured without writes\n')
            def log_message(self, *args):
                pass
        server = http.server.HTTPServer(('127.0.0.1', 0), Capture)
        server.timeout = 60
        thread = threading.Thread(target=server.handle_request)
        thread.start()
        try:
            capture = subprocess.run([str(mochi), 'resolve', *ids, '--workspace', 'resolve-bob', '--json',
                                      '--remote', f'http://127.0.0.1:{server.server_port}'], cwd=store, env=env,
                                     capture_output=True, timeout=60)
            thread.join(61)
            assert not thread.is_alive() and (out/'resolve.request.bin').is_file(), capture.stderr
        finally:
            server.server_close()
        metadata = dict(ids=ids, source_head=args.source_head, seed_change=seed,
                        conflicting_change=bob['change'], data_main=int((store/'ws/resolve-bob/.mochi/base').read_text()),
                        source_sha256=original, binaries={p.name: sha(p) for p in (mochi, mochid)})
        (out/'request-meta.json').write_text(json.dumps(metadata, indent=2)+'\n')
        assert original == {name: sha(history/'.mochi'/name) for name in original}
        print(json.dumps(metadata, indent=2))
    finally:
        daemon.terminate()
        try:
            daemon.wait(timeout=15)
        except subprocess.TimeoutExpired:
            daemon.kill()
            daemon.wait()


if __name__ == '__main__':
    main()
