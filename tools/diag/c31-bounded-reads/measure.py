"""Serial scratch-store read measurements, including planning-child memory.

Cold means absent saved footprint/flags unless explicitly supplied. OS page
caches are not flushed on this shared machine. RSS samples have a 20 ms period;
kernel VmHWM is retained separately, including the boot high-water mark.
"""
import argparse
import fcntl
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import signal
import socket
import subprocess
import threading
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('binary', type=Path)
p.add_argument('seed', type=Path)
p.add_argument('out', type=Path)
p.add_argument('--kind', default='conflicts')
p.add_argument('--path', default='README.md')
p.add_argument('--change', type=int, default=1)
p.add_argument('--inode', type=int, default=1)
p.add_argument('--loaded', action='store_true')
p.add_argument('--pss', action='store_true', help='sample summed daemon/child PSS every 100 ms')
p.add_argument('--flags', type=Path)
p.add_argument('--tables', type=Path)
p.add_argument('--memory-mb', type=int, default=2048)
p.add_argument('--repeat', type=int, default=2)
p.add_argument('--timeout', type=float, default=1800)
a = p.parse_args()

locks = []
while True:
    try:
        for name in ['/tmp/c27s4-footcheck.lock', '/tmp/mochi-footcheck.lock']:
            f = open(name, 'a')
            locks.append(f)
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        break
    except BlockingIOError:
        for f in locks:
            f.close()
        locks.clear()
        time.sleep(1)

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

out, seed, binary = a.out.resolve(), a.seed.resolve(), a.binary.resolve()
out.mkdir(exist_ok=False)
store = out / 'store'
(store / '.mochi').mkdir(parents=True)
for name in ['objects', 'log']:
    subprocess.run(['cp', '-a', '--reflink=always', str(seed / '.mochi' / name),
                    str(store / '.mochi' / name)], check=True)
if a.flags:
    subprocess.run(['cp', '-a', '--reflink=always', str(a.flags),
                    str(store / '.mochi-flags')], check=True)
if a.tables:
    subprocess.run(['cp', '-a', '--reflink=always', str(a.tables),
                    str(store / '.mochi' / 'footprint')], check=True)

def hashes():
    return {n: digest(store / '.mochi' / n) for n in ['objects', 'log']}

def usage(pid):
    text = Path('/proc', str(pid), 'status').read_text()
    if re.search(r'^State:\s+Z', text, re.M):
        return None
    return {k: int(v) for k, v in re.findall(
        r'^(VmRSS|VmHWM|RssAnon|RssFile):\s+(\d+) kB', text, re.M)}

def descendants(pid):
    found = {pid}
    pending = [pid]
    while pending:
        parent = pending.pop()
        try:
            for task in Path('/proc', str(parent), 'task').iterdir():
                for child in (task / 'children').read_text().split():
                    child = int(child)
                    if child not in found:
                        found.add(child)
                        pending.append(child)
        except OSError:
            pass
    return found

with socket.socket() as sock:
    sock.bind(('127.0.0.1', 0))
    port = sock.getsockname()[1]
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}
for key in ['MOCHI_TOKEN', 'MOCHI_REMOTE', 'MOCHID_FOOTPRINT']:
    env.pop(key, None)
args = [str(binary), 'serve', '--hot', '--port', str(port), '--plan-pool', '1',
        '--boot-rows-max', '0', '--land-mem-mb', str(a.memory_mb),
        '--no-mapped' if a.loaded else '--footprint']
result = {'binary': str(binary), 'binary_sha256': digest(binary), 'args': args,
          'before_sha256': hashes(), 'kind': a.kind, 'flags_supplied': bool(a.flags),
          'tables_supplied': bool(a.tables), 'sample_ms': 20,
          'loadavg': Path('/proc/loadavg').read_text().split()[:3], 'reads': []}
start = time.monotonic()
with (out / 'daemon.log').open('wb') as log:
    daemon = subprocess.Popen(args, cwd=store, env=env, stdout=log, stderr=log,
                              start_new_session=True)
    try:
        while 'ready on' not in (out / 'daemon.log').read_text():
            assert daemon.poll() is None, 'daemon exited; see daemon.log'
            assert time.monotonic() - start < a.timeout, 'boot deadline'
            time.sleep(.05)
        result['boot_s'] = time.monotonic() - start
        result['at_ready'] = usage(daemon.pid)
        print('ready', round(result['boot_s'], 3), result['at_ready'], flush=True)
        for rep, kind in enumerate(a.kind.split(',') * a.repeat):
            peak = {}
            aggregate = {'pss_peak_kib': 0, 'samples': 0}
            done = threading.Event()
            def monitor():
                last_pss = 0.0
                while not done.is_set():
                    for pid in descendants(daemon.pid):
                        try:
                            u = usage(pid)
                            if u:
                                row = peak.setdefault(str(pid), {'parent': pid == daemon.pid})
                                for k, v in u.items():
                                    row[k] = max(row.get(k, 0), v)
                        except OSError:
                            pass
                    if a.pss and time.monotonic()-last_pss >= .1:
                        total = 0
                        for pid in descendants(daemon.pid):
                            try:
                                smaps = Path('/proc', str(pid), 'smaps_rollup').read_text()
                                total += int(re.search(r'^Pss:\s+(\d+) kB', smaps, re.M).group(1))
                            except (OSError, AttributeError):
                                pass
                        aggregate['pss_peak_kib'] = max(aggregate['pss_peak_kib'], total)
                        aggregate['samples'] += 1
                        last_pss = time.monotonic()
                    done.wait(.02)
            thread = threading.Thread(target=monitor)
            thread.start()
            t = time.monotonic()
            try:
                method, target, body = 'GET', '/api/forge/' + kind, None
                if kind in ['proto-raws', 'proto-bundle']:
                    method, target = 'POST', '/api/v1'
                    body = bytes([3, 2, 11 if kind == 'proto-raws' else 4])
                elif kind in ['conflicts', 'obligations']:
                    method, target = 'POST', '/api/v1'
                    body = bytes([3, 0, 4 if kind == 'conflicts' else 5, 1] + [0]*9)
                elif kind == 'show':
                    target = '/api/cli/raw/' + a.path
                elif kind == 'log':
                    target = '/api/cli/log-all/20'
                elif kind == 'diff':
                    target = '/api/forge/change/' + str(a.change)
                elif kind == 'headck':
                    target = '/api/headck'
                elif kind == 'headck-stream':
                    target = '/api/headck?stream'
                elif kind == 'file-at':
                    target = f'/api/forge/file-at/{a.change}/{a.inode}'
                elif kind == 'forge-conflicts':
                    target = '/api/forge/conflicts'
                elif kind == 'tree':
                    target += '/'
                elif kind == 'search':
                    target += '/Mochi'
                elif kind in ['blame', 'history', 'raw']:
                    target += '/' + a.path
                conn = http.client.HTTPConnection('127.0.0.1', port, timeout=a.timeout)
                try:
                    conn.request(method, target, body, {'Content-Type': 'application/octet-stream'})
                    response = conn.getresponse()
                    data = response.read()
                    row = {'kind': kind, 'wall_s': time.monotonic()-t, 'status': response.status,
                           'headers': response.getheaders(), 'bytes': len(data),
                           'sha256': hashlib.sha256(data).hexdigest(),
                           'wire_error': method == 'POST' and data[:2] == bytes([3, 2])}
                    (out / f'reply-{rep}.bin').write_bytes(data)
                finally:
                    conn.close()
            finally:
                done.set()
                thread.join()
            row['process_peaks_kib'] = peak
            row['aggregate_pss'] = aggregate if a.pss else None
            result['reads'].append(row)
            print('read', rep, row, flush=True)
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
        result['after_sha256'] = hashes()
        result['store_unchanged'] = result['before_sha256'] == result['after_sha256']
        (out / 'result.json').write_text(json.dumps(result, indent=2)+'\n')
        for f in locks:
            f.close()
assert result['store_unchanged']
