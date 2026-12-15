"""Measure cold flags on a private reflink; retain the complete wire reply."""
import argparse
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import signal
import socket
import subprocess
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('binary', type=Path)
p.add_argument('seed', type=Path)
p.add_argument('out', type=Path)
p.add_argument('--at-boot', action='store_true')
p.add_argument('--mapped', action='store_true')
p.add_argument('--timeout', type=float, default=1800)
p.add_argument('--land-mem-mb', type=int, help='optional scratch-daemon planner cap, applied equally to both arms')
p.add_argument('--expect-error', action='store_true', help='capture an expected Wire v3 error reply for a negative comparison')
a = p.parse_args()
out, seed, binary = a.out.resolve(), a.seed.resolve(), a.binary.resolve()
out.mkdir(exist_ok=False)
store = out / 'store'
(store / '.mochi').mkdir(parents=True)
for name in ['objects', 'log']:
    subprocess.run(['cp', '--reflink=always', '-a', str(seed / '.mochi' / name),
                    str(store / '.mochi' / name)], check=True)

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def hashes():
    return {n: digest(store / '.mochi' / n) for n in ['objects', 'log']}

def usage(pid):
    status = Path('/proc', str(pid), 'status').read_text()
    assert not re.search(r'^State:\s+Z', status, re.M), 'daemon became a zombie'
    stat = Path('/proc', str(pid), 'stat').read_text().rsplit(')', 1)[1].split()
    return {'cpu_s': (int(stat[11]) + int(stat[12])) / os.sysconf('SC_CLK_TCK'),
            'kib': {k: int(v) for k, v in re.findall(
                r'^(VmRSS|VmHWM|RssAnon|RssFile):\s+(\d+) kB', status, re.M)}}

with socket.socket() as sock:
    sock.bind(('127.0.0.1', 0))
    port = sock.getsockname()[1]
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}
for key in ['MOCHI_TOKEN', 'MOCHI_REMOTE', 'MOCHID_FOOTPRINT']:
    env.pop(key, None)
args = [str(binary), 'serve', '--hot', '--port', str(port), '--plan-pool', '1',
        '--boot-rows-max', '1000000' if a.at_boot else '0',
        '--footprint' if a.mapped else '--no-mapped']
if a.land_mem_mb is not None:
    args += ['--land-mem-mb', str(a.land_mem_mb)]
result = {'binary': str(binary), 'binary_sha256': digest(binary), 'args': args,
          'before_sha256': hashes(), 'loadavg': Path('/proc/loadavg').read_text().split()[:3]}
start = time.monotonic()
with (out / 'daemon.log').open('wb') as log:
    daemon = subprocess.Popen(args, cwd=store, env=env, stdout=log, stderr=log,
                              start_new_session=True)
    try:
        while True:
            assert daemon.poll() is None, 'daemon exited; see daemon.log'
            assert time.monotonic() - start < a.timeout, 'boot deadline'
            if 'ready on' in (out / 'daemon.log').read_text():
                break
            time.sleep(.05)
        result['boot_s'] = time.monotonic() - start
        result['at_ready'] = usage(daemon.pid)
        print('ready', round(result['boot_s'], 3), flush=True)
        # Wire v3: agent (conflicts true) with the nine empty/default Input fields.
        request = bytes([3, 0, 4, 1] + [0] * 9)
        t = time.monotonic()
        c = http.client.HTTPConnection('127.0.0.1', port, timeout=a.timeout)
        try:
            c.request('POST', '/api/v1', request,
                      {'Content-Type': 'application/octet-stream'})
            r = c.getresponse()
            reply = r.read()
            headers, status = r.getheaders(), r.status
        finally:
            c.close()
        result['request_s'] = time.monotonic() - t
        (out / 'reply.bin').write_bytes(reply)
        result['reply'] = {'status': status, 'headers': headers, 'bytes': len(reply),
                           'sha256': hashlib.sha256(reply).hexdigest()}
        result['after_reply'] = usage(daemon.pid)
        assert status == 200 and reply[:2] == bytes([3, 2 if a.expect_error else 0]), result['reply']
        result['reply_class'] = 'error' if a.expect_error else 'success'
        result['ok'] = True
        print('reply', round(result['request_s'], 3), result['reply'], flush=True)
    finally:
        try:
            result['at_stop'] = usage(daemon.pid)
        except OSError:
            pass
        try:
            os.killpg(daemon.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        try:
            daemon.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(daemon.pid, signal.SIGKILL)
            daemon.wait()
        result['elapsed_s'] = time.monotonic() - start
        result['after_sha256'] = hashes()
        result['store_unchanged'] = result['before_sha256'] == result['after_sha256']
        (out / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
        print('result', out / 'result.json', flush=True)
assert result['store_unchanged']
