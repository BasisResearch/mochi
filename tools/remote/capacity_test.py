#!/usr/bin/env python3
"""Admission regression and optional production-copy before/after comparison.

Only starts loopback daemons on private copies; never sends production requests.
Usage: python3 tools/remote/capacity_test.py [--seed DIR --baseline MOCHID]
"""
import argparse
import hashlib
import http.client
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
from fuzz.checked_genesis import genesis
BIN = ROOT / 'spec/.lake/build/bin'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def request_http(port, body=b'x', target='/api/v1', auth=True):
    c = http.client.HTTPConnection('127.0.0.1', port, timeout=120)
    try:
        headers = {'Authorization': 'Bearer capacity-test'} if auth else {}
        c.request('POST' if target == '/api/v1' else 'GET', target, body, headers)
        r = c.getresponse()
        return r.status, r.read()
    finally:
        c.close()


def run(binary, seed, out, args, count=None, request=None):
    out.mkdir()
    shutil.copytree(seed / '.mochi', out / '.mochi')
    before = {n: digest(out / '.mochi' / n) for n in ('objects', 'log')}
    (out / 'token').write_text('capacity-test\n')
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        port = probe.getsockname()[1]
    log = out / 'daemon.log'
    holders = []
    started = time.monotonic()
    with log.open('wb') as stream:
        p = subprocess.Popen([str(binary), 'serve', '--port', str(port),
                              '--token-file', str(out / 'token'), *args],
                             cwd=out, stdout=stream, stderr=stream)
        try:
            until = time.monotonic() + 120
            while 'ready on' not in log.read_text():
                assert p.poll() is None, log.read_text()
                assert time.monotonic() < until, 'boot deadline'
                time.sleep(.05)
            ready = next(l for l in log.read_text().splitlines() if 'ready on' in l)
            if count is None:
                pool = int(re.search(r'pool (\d+)', ready)[1])
                count = max(9, 4 * pool)
            # Keep the separate connection bound out of this admission test.
            assert count < 256
            for _ in range(count):
                s = socket.create_connection(('127.0.0.1', port), timeout=5)
                s.settimeout(.05)
                s.sendall(b'POST /api/v1 HTTP/1.1\r\nHost: localhost\r\n'
                          b'Authorization: Bearer capacity-test\r\nContent-Length: 1\r\n\r\n')
                try:
                    early = s.recv(1, socket.MSG_PEEK)
                    raise AssertionError(f'admitted request answered early: {early!r}')
                except socket.timeout:
                    pass
                holders.append(s)
            status, refusal = request_http(port)
            assert status == 503 and b'too many landings queued' in refusal, (status, refusal)
            status, _ = request_http(port, target='/api', auth=False)
            assert status != 503, 'landing slots blocked reads'
            # Completing the bodies releases slots through the ordinary handler.
            for s in holders:
                s.sendall(b'x')
                s.settimeout(10)
                response = b''
                while True:
                    chunk = s.recv(4096)
                    if not chunk:
                        break
                    response += chunk
                assert b' 200 ' in response.split(b'\r\n', 1)[0], response[:100]
                s.close()
            holders.clear()
            reply = None
            if count:
                status, reply = request_http(port, request if request is not None else b'x')
                assert status == 200, (status, reply[:100])
            elif request is not None:
                raise AssertionError('cannot compare a request with --lands 0')
            after = {n: digest(out / '.mochi' / n) for n in ('objects', 'log')}
            assert before == after, 'admission/workspace-new changed store bytes'
            rss = None
            status_file = Path(f'/proc/{p.pid}/status')
            if status_file.exists():
                rss = re.search(r'^VmHWM:\s+(\d+) kB', status_file.read_text(), re.M)
                rss = int(rss[1]) if rss else None
            result = {'args': args, 'admitted': count, 'excess_status': 503,
                      'store_unchanged': True, 'store_sha256': before,
                      'elapsed_s': round(time.monotonic() - started, 3),
                      'parent_peak_kib': rss, 'ready': ready,
                      'reply_bytes': len(reply) if reply is not None else None,
                      'reply_sha256': hashlib.sha256(reply).hexdigest() if reply is not None else None}
            if reply is not None:
                (out / 'reply.bin').write_bytes(reply)
            (out / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
            print(json.dumps(result), flush=True)
            return reply
        finally:
            for s in holders:
                s.close()
            if p.poll() is None:
                p.terminate()
            try:
                p.wait(timeout=10)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--seed', type=Path)
    ap.add_argument('--baseline', type=Path)
    ap.add_argument('--output', type=Path)
    options = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='mochi-capacity-') as temp:
        root = options.output or Path(temp)
        root.mkdir(exist_ok=True)
        seed = options.seed
        if seed is None:
            seed = root / 'seed'
            seed.mkdir()
            (root / 'source').mkdir()
            os.environ.update(genesis(BIN / 'mochi', BIN / 'mochid', seed, root / 'source'))
        if options.baseline:
            assert options.seed, '--baseline requires --seed'
            request = bytes.fromhex((ROOT / 'tools/diag/concurrency-bench/request.hex').read_text())
            old = run(options.baseline.resolve(), seed, root / 'before',
                      ['--plan-pool', '8', '--conns', '256'], count=9, request=request)
            new = run(BIN / 'mochid', seed, root / 'after',
                      ['--plan-pool', '8', '--conns', '256'], count=32, request=request)
            assert old == new, 'workspace-new reply bytes differ'
            print('production-copy reply comparison: mismatches 0', flush=True)
        else:
            for name, args, count in [
                ('pool1', ['--plan-pool', '1'], 9),
                ('pool8', ['--plan-pool', '8'], 32),
                ('explicit2', ['--plan-pool', '8', '--lands', '2'], 2),
                ('explicit0', ['--plan-pool', '8', '--lands', '0'], 0),
                ('automatic', [], None),
            ]:
                run(BIN / 'mochid', seed, root / name, ['--conns', '256', *args], count=count)
            print('PASS pool sizing, explicit overrides, exact admission, slot release and independent reads', flush=True)


if __name__ == '__main__':
    main()
