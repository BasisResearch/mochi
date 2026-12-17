#!/usr/bin/env python3
"""Compare multi-owner and empty searches through both mapped wire routes."""
import argparse
import fcntl
import http.client
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import time
from urllib.parse import quote


def enc_nat(value):
    out = bytearray()
    while value >= 128:
        out.append(value % 128 + 128)
        value //= 128
    out.append(value)
    return bytes(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    bins, out = args.bin.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_TYPED_RESOLVE='0',
               MOCHI_DISK_FLOOR='1G', MOCHI_AUTO_UPGRADE='0', MOCHI_TEST_EXPORT='0')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHID_FOOTPRINT', 'MOCHI_LEANFACTS'):
        env.pop(key, None)
    results = []
    with open('/tmp/mochi-footcheck.lock', 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        for mode, flag in [('loaded', '--no-mapped'), ('footprint', '--footprint')]:
            root = out / mode
            store = root / 'store'
            (store / 'src').mkdir(parents=True)
            target = store / 'src/pathonly marker.txt'
            target.write_text('marker alpha\nmarker beta\nmarker alpha\n')
            (store / 'src/other.txt').write_text('quoted "marker" \\ slash\nplain\n')
            for argv in [['init'], ['snapshot', '--agent', 'setup', 'src']]:
                subprocess.run([str(bins / 'mochi'), *argv], cwd=store, env=env,
                               capture_output=True, check=True, timeout=120)
            target.write_text('marker alpha\nmarker changed\nmarker alpha\n')
            subprocess.run([str(bins / 'mochi'), 'snapshot', '--agent', 'second', 'src'],
                           cwd=store, env=env, capture_output=True, check=True, timeout=120)
            with socket.socket() as sock:
                sock.bind(('127.0.0.1', 0))
                port = sock.getsockname()[1]
            result = dict(mode=mode, rows=[], passed=False)
            with (root / 'daemon.log').open('w') as log:
                proc = subprocess.Popen([str(bins / 'mochid'), 'serve', '--hot', flag,
                                         '--plan-pool', '1', '--port', str(port)],
                                        cwd=store, env=env, stdout=log, stderr=log,
                                        start_new_session=True)
                try:
                    for _ in range(1200):
                        if proc.poll() is not None:
                            raise AssertionError('daemon stopped before ready')
                        if 'ready on' in (root / 'daemon.log').read_text():
                            break
                        time.sleep(.1)
                    else:
                        raise AssertionError('daemon boot deadline')
                    assert ('(footprint;' in (root / 'daemon.log').read_text()) == (mode == 'footprint')
                    for needle in ['marker', 'pathonly', 'no-such-search-hit']:
                        connection = http.client.HTTPConnection('127.0.0.1', port, timeout=45)
                        connection.request('GET', '/api/forge/search/' + quote(needle, safe=''))
                        response = connection.getresponse()
                        body = response.read()
                        connection.close()
                        assert response.status == 200, (needle, response.status, body)
                        value = json.loads(body)
                        if needle == 'marker':
                            assert sorted(hit['text'] for hit in value['lines']) == [
                                'marker alpha', 'marker alpha', 'marker changed',
                                'quoted "marker" \\ slash']
                            assert len({hit['change'] for hit in value['lines']}) == 2
                        elif needle == 'pathonly':
                            assert value['paths'] and value['lines'] == []
                        else:
                            assert value['paths'] == [] and value['lines'] == []
                        # Wire v3: Req.forge (.search needle). The CLI's current
                        # command parser has no remote `forge search` spelling.
                        request = bytes([3, 2, 8]) + enc_nat(len(needle))
                        request += b''.join(enc_nat(ord(char)) for char in needle)
                        connection = http.client.HTTPConnection('127.0.0.1', port, timeout=45)
                        connection.request('POST', '/api/v1/read', body=request,
                                           headers={'Content-Type': 'application/octet-stream'})
                        response = connection.getresponse()
                        protocol = response.read()
                        connection.close()
                        # Resp.acts [Action.out body], with no trailing actions.
                        assert response.status == 200 and protocol == (
                            bytes([3, 0, 1, 0]) + enc_nat(len(body)) + body)
                        if mode == 'footprint':
                            assert body == (out / 'loaded' / (needle + '.out')).read_bytes()
                        (root / (needle + '.out')).write_bytes(body)
                        result['rows'].append(dict(needle=needle, lines=len(value['lines']),
                                                   paths=len(value['paths']), bytes=len(body)))
                    result['passed'] = True
                finally:
                    (root / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
                    try:
                        os.killpg(proc.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    try:
                        proc.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
            results.append(result)
            print(json.dumps(result), flush=True)
    (out / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
    print('search owner memo: loaded/mapped HTTP/protocol bytes identical; mismatches 0')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
