#!/usr/bin/env python3
"""Measure idle boot on a new private store copy; send no requests."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import socket
import subprocess
import time


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def proc(pid):
    rows = Path(f'/proc/{pid}/status').read_text().splitlines()
    keys = ('VmRSS', 'VmHWM', 'RssAnon', 'RssFile')
    result = {key + '_KiB': int(next(row.split()[1] for row in rows
              if row.startswith(key + ':'))) for key in keys}
    stat = Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()
    result['cpu_seconds'] = (int(stat[11]) + int(stat[12])) / os.sysconf('SC_CLK_TCK')
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('binary', type=Path)
    ap.add_argument('seed', type=Path)
    ap.add_argument('output', type=Path)
    ap.add_argument('--dirty-marker', action='store_true')
    ap.add_argument('--torn-object-tail', action='store_true')
    ap.add_argument('--expect-arrays', action='store_true')
    ap.add_argument('--expect-recovery', action='store_true')
    args = ap.parse_args()
    binary, seed, out = [p.resolve() for p in (args.binary, args.seed, args.output)]
    out.mkdir(parents=True, exist_ok=False)
    store = out / 'store'
    (store / '.mochi').mkdir(parents=True)
    for name in ('objects', 'log'):
        shutil.copyfile(seed / '.mochi' / name, store / '.mochi' / name)
    clean = {n: digest(store / '.mochi' / n) for n in ('objects', 'log')}
    if args.dirty_marker:
        (store / '.mochi/dirty').write_bytes(b'')
    if args.torn_object_tail:
        with (store / '.mochi/objects').open('ab') as f:
            f.write(b'\x80')
    before = {n: digest(store / '.mochi' / n) for n in ('objects', 'log')}
    result = dict(binary_sha256=digest(binary), input_sha256=before,
                  input_bytes={n: (store / '.mochi' / n).stat().st_size for n in before})
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        port = s.getsockname()[1]
    log_path = out / 'daemon.log'
    env = dict(os.environ, LEAN_NUM_THREADS='6')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN'):
        env.pop(key, None)
    with log_path.open('wb') as log:
        start = time.monotonic()
        daemon = subprocess.Popen([str(binary), 'serve', '--hot', '--port', str(port),
                                   '--plan-pool', '8'], cwd=store, env=env,
                                  stdout=log, stderr=subprocess.STDOUT)
        try:
            while True:
                ready = next((line for line in log_path.read_text(errors='replace').splitlines()
                              if line.startswith('mochid: ready on ')), None)
                if ready:
                    text = log_path.read_text(errors='replace')
                    if args.expect_arrays:
                        assert 'mochid: boot: clean arrays' in text
                    if args.expect_recovery:
                        assert 'mochid: boot: protocol recovery' in text
                    result.update(boot_seconds=time.monotonic() - start, ready_log=ready,
                                  parent_ready=proc(daemon.pid))
                    time.sleep(.3)
                    result['parent_idle'] = proc(daemon.pid)
                    break
                if daemon.poll() is not None:
                    raise RuntimeError('daemon exited before ready')
                if time.monotonic() - start > 180:
                    raise TimeoutError('boot exceeded 180 seconds')
                time.sleep(.02)
        except Exception as error:
            result['error'] = str(error)
            raise
        finally:
            if daemon.poll() is None:
                daemon.terminate()
            try:
                daemon.wait(timeout=5)
            except subprocess.TimeoutExpired:
                daemon.kill()
                daemon.wait()
            result['peak_process_wait4_KiB'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            result['after_sha256'] = {n: digest(store / '.mochi' / n) for n in before}
            result['store_unchanged'] = result['after_sha256'] == before
            result['matches_clean_seed'] = result['after_sha256'] == clean
            result['dirty_removed'] = not (store / '.mochi/dirty').exists()
            (out / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
    assert result['matches_clean_seed'] and result['dirty_removed']
    print(json.dumps(result, indent=2))
    print('mismatches 0')


if __name__ == '__main__':
    main()
