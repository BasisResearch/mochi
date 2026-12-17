#!/usr/bin/env python3
"""Same-daemon head/view A/B on a private copy: MOCHI MOCHID SEED OUT.

The seed is read only. OUT must be new; it retains the binaries, store, replies,
file manifests and daemon log. No request is sent to the seed's remote. Default
limits and a single planner are used, as in full_footprint_bench.py.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import socket
import stat
import subprocess
import threading
import time


def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for part in iter(lambda: f.read(1 << 20), b''):
            h.update(part)
    return h.hexdigest()


def store_hashes(p):
    return {n: sha(p / '.mochi' / n) for n in ('objects', 'log')}


def manifest(root):
    result = {}
    for p in sorted(root.rglob('*')):
        rel = p.relative_to(root)
        if '.mochi' in rel.parts:
            continue
        mode = p.lstat().st_mode
        if stat.S_ISLNK(mode):
            result[str(rel)] = dict(kind='link', target=os.readlink(p))
        elif stat.S_ISREG(mode):
            result[str(rel)] = dict(kind='file', sha256=sha(p), executable=bool(mode & 0o111))
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ('mochi', 'mochid', 'seed', 'out'):
        ap.add_argument(name, type=Path)
    ap.add_argument('--mode', choices=['footprint', 'loaded'], default='footprint')
    ap.add_argument('--copy-caches', action='store_true', help='copy stamped footprint tables from seed; boot verifies them')
    a = ap.parse_args()
    seed, out = a.seed.resolve(), a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(mode=a.mode, seed=str(seed), fixture_before=store_hashes(seed), requests=[])
    save = lambda: (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    save()
    with open('/tmp/mochi-footcheck.lock', 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        bins, store, client = out / 'bin', out / 'store', out / 'client'
        bins.mkdir(); (store / '.mochi').mkdir(parents=True); client.mkdir()
        for name, src in [('mochi', a.mochi), ('mochid', a.mochid)]:
            shutil.copy2(src.resolve(), bins / name)
        report['binaries'] = {n: sha(bins / n) for n in ('mochi', 'mochid')}
        for name in ('objects', 'log'):
            shutil.copy2(seed / '.mochi' / name, store / '.mochi' / name)
        if a.copy_caches:
            cache = seed / '.mochi/footprint'
            if not cache.is_dir():
                raise RuntimeError('--copy-caches requires stamped tables in the seed')
            shutil.copytree(cache, store / '.mochi/footprint')
        env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_TYPED_RESOLVE='0', MOCHI_DISK_FLOOR='1G', MOCHI_AUTO_UPGRADE='0')
        for key in ['MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT', 'MOCHID_FOOTPRINT_TRACE', 'MOCHID_PARENT_PHASES']:
            env.pop(key, None)
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0)); port = s.getsockname()[1]
        url = f'http://127.0.0.1:{port}'
        serve = [str(bins / 'mochid'), 'serve', '--hot', '--plan-pool', '1', '--port', str(port),
                 '--footprint' if a.mode == 'footprint' else '--no-mapped']
        report['serve_args'] = serve[1:]
        report['copied_caches'] = a.copy_caches
        stop = threading.Event(); peak = [0]
        with (out / 'daemon.log').open('w') as log:
            start = time.monotonic()
            proc = subprocess.Popen(serve, cwd=store, env=env, stdout=log, stderr=log, start_new_session=True)
            def sample():
                while not stop.wait(.05):
                    try:
                        for line in Path(f'/proc/{proc.pid}/status').read_text().splitlines():
                            if line.startswith(('VmRSS:', 'VmHWM:')):
                                peak[0] = max(peak[0], int(line.split()[1]))
                    except (OSError, ValueError):
                        pass
            sampler = threading.Thread(target=sample, daemon=True); sampler.start()
            try:
                while 'ready on' not in (out / 'daemon.log').read_text():
                    if proc.poll() is not None:
                        raise RuntimeError('daemon stopped during boot')
                    if time.monotonic() - start > 600:
                        raise RuntimeError('boot did not become ready in 600 s')
                    time.sleep(.1)
                report['boot_seconds'] = time.monotonic() - start
                baseline = None
                # View first: a preceding --base head must not merge away the state
                # whose read-only checkout we are meant to verify.
                for i, view in enumerate([True, False, True, False]):
                    name = ('view' if view else 'head') + str(i)
                    before = store_hashes(store)
                    cmd = [str(bins / 'mochi'), 'workspace', 'new', name, '--base', 'head']
                    if view:
                        cmd.append('--view')
                    cmd += ['--remote', url]
                    t = time.monotonic()
                    with (out / (name + '.out')).open('w') as output:
                        q = subprocess.run(cmd, cwd=client, env=env, stdout=output, stderr=output, timeout=650)
                    row = dict(name=name, view=view, seconds=time.monotonic()-t, exit=q.returncode,
                               store_before=before, store_after=store_hashes(store))
                    report['requests'].append(row); save()
                    if q.returncode:
                        raise RuntimeError(name + ' failed; see its reply')
                    files = manifest(client / 'ws' / name)
                    (out / (name + '.manifest.json')).write_text(json.dumps(files, indent=2)+'\n')
                    if baseline is None:
                        baseline = files
                    assert files == baseline, name + ': checkout bytes, executable bits or links differ'
                    if view:
                        assert row['store_after'] == before, name + ': view appended to main'
                        assert (client / 'ws' / name / '.mochi/base').read_text().startswith('view '), 'missing view marker'
                    print(name, round(row['seconds'], 3), 's; files', len(files), '; store unchanged', before == row['store_after'], flush=True)
                if a.mode == 'footprint':
                    assert (out / 'daemon.log').read_text().count('foot: agent:workspace-view answered by wsFootAttempt') >= 2, 'view did not use prefix route'
                report['files_compared'] = len(baseline)
                report['checks'] = len(baseline)*3 + 4
                report['mismatches'] = 0
                report['passed'] = True
            finally:
                stop.set(); sampler.join()
                report['parent_peak_kb'] = peak[0]
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGTERM)
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL); proc.wait()
                report['daemon_exit'] = proc.returncode
                report['fixture_after'] = store_hashes(seed)
                save()
                assert report['fixture_after'] == report['fixture_before'], 'source fixture changed'
    print('mismatches 0', flush=True)


if __name__ == '__main__':
    main()
