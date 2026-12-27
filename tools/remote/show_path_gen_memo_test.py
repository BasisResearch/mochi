#!/usr/bin/env python3
"""`mochi show PATH` answers from a per-generation flattening, and it moves with main.

SPEED-show-path-flattens-main, fix (b). `Repo.files` -- main's whole directory-tree
flattening -- is a function of the publication alone, and the footprint route (the one
production runs) built it on EVERY request: measured at 485 ms per request on a clone of
production with 4,481 live files, for a reply of 8 KB. The loaded route has had a
per-generation cache for this since `serveCliRead`; this is its footprint twin
(`CliReadRd.replyPaths`, licensed by `replyPaths_eq`).

WHAT THIS PINS, and the second half is the one that matters:

(a) The flattening is built ONCE per generation. A regression that goes back to building
    it per request shows up as a second `cli paths: built gen=` line for one generation,
    and as several reads of one generation each costing the full flatten.

(b) A landing MOVES it. A cache that outlived its generation would answer `mochi show` from
    an older list of live files: a file a landing added would come back 404 and a file it
    deleted would still be served, both silently, and `mochi show` is the read agents call
    most. Here a landing adds a file; the next `show` of that path must return its bytes,
    the file count on the new generation's line must have moved, and a path that was never
    there must still be a 404.

Usage: show_path_gen_memo_test.py --mochi PATH --mochid PATH
"""
import argparse
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

BUILT = re.compile(r'cli paths: built gen=(\d+) files=(\d+) ms=(\d+)')


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def fail(msg):
    print(f'REPRODUCED: {msg}')
    sys.exit(1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    args = ap.parse_args()

    work = Path(tempfile.mkdtemp(prefix='show-path-gen-memo-'))
    env = dict(os.environ)
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_READS_LOG', 'MOCHI_AUTO_UPGRADE'):
        env.pop(key, None)
    env.update(MOCHI_DISK_FLOOR='0')
    store, client = work / 'store', work / 'client'
    store.mkdir()
    client.mkdir()
    M, D = args.mochi, args.mochid
    logpath = work / 'daemon.log'

    def run(cmd, cwd, check=True, timeout=900):
        r = subprocess.run([M, *cmd], cwd=cwd, env=env, capture_output=True, timeout=timeout)
        out = (r.stdout + r.stderr).decode('utf-8', 'replace')
        if check and r.returncode != 0:
            fail(f'{" ".join(cmd)} failed ({r.returncode}): {out.strip()}')
        return r.returncode, out

    def builds():
        """gen -> list of (files, ms) for each time that generation flattened main."""
        out = {}
        for gen, files, ms in BUILT.findall(logpath.read_text()):
            out.setdefault(int(gen), []).append((int(files), int(ms)))
        return out

    try:
        subprocess.run([M, 'init'], cwd=store, env=env, check=True, capture_output=True)
        src = work / 'src'
        (src / 'sub').mkdir(parents=True)
        for i in range(30):
            (src / f'f{i:02d}.txt').write_text(f'line {i}\n')
        (src / 'readme.txt').write_text('the base readme\n')
        (src / 'sub' / 'deep.txt').write_text('deep file\n')
        subprocess.run([M, 'snapshot', '--agent', 'memo', '--intent', 'the base', str(src)],
                       cwd=store, env=env, check=True, capture_output=True)

        port = free_port()
        url = f'http://127.0.0.1:{port}'
        log = logpath.open('w')
        daemon = subprocess.Popen([D, 'serve', '--hot', '--footprint', '--port', str(port)],
                                  cwd=store, env=env, stdout=log, stderr=log,
                                  start_new_session=True)
        try:
            for _ in range(6000):
                if daemon.poll() is not None:
                    fail('the daemon exited during boot (setup, not the bug)')
                if 'ready on' in logpath.read_text():
                    break
                time.sleep(0.1)
            else:
                fail('the daemon never became ready (setup, not the bug)')

            # (a) several reads of one generation flatten main once.
            first = [run(['show', p, '--remote', url], client, check=False)
                     for p in ('readme.txt', 'sub/deep.txt', 'readme.txt', 'f07.txt')]
            if first[0][0] != 0 or 'the base readme' not in first[0][1]:
                fail(f'show did not return the file: {first[0][1].strip()[:300]!r}')
            if first[2][1] != first[0][1]:
                fail('two shows of one path in one generation differed;\n'
                     f'first: {first[0][1]!r}\nsecond: {first[2][1]!r}')
            if 'deep file' not in first[1][1]:
                fail(f'show of a path in a subdirectory failed: {first[1][1].strip()[:300]!r}')

            b = builds()
            if not b:
                fail('the daemon never logged `cli paths: built gen=`; the per-generation '
                     'flattening is not on the path this pins, so (a) proves nothing')
            for gen, rows in b.items():
                if len(rows) != 1:
                    fail(f'generation {gen} flattened main {len(rows)} times for four reads; '
                         'a generation must flatten it once')
            gen0 = max(b)
            files0 = b[gen0][0][0]

            # A path that is not there is a 404, not a 500 and not someone else's bytes.
            rc, out = run(['show', 'no/such/file.txt', '--remote', url], client, check=False)
            if rc == 0:
                fail(f'show of a path that does not exist succeeded: {out.strip()[:300]!r}')
            if 'no file' not in out:
                fail(f'show of a missing path did not say so: {out.strip()[:300]!r}')

            # (b) a landing that ADDS a file moves the flattening.
            run(['workspace', 'new', 'a', '--base', 'head', '--remote', url], client)
            (client / 'ws/a/added-by-the-landing.txt').write_text('added by the landing\n')
            _, out = run(['land', '--agent', 'memo', '--intent', 'add a file', 'a',
                          '--remote', url], client, check=False)
            if 'landed' not in out:
                fail(f'the landing did not land, so (b) proves nothing: {out.strip()[:400]}')

            rc, out = run(['show', 'added-by-the-landing.txt', '--remote', url], client,
                          check=False)
            if rc != 0 or 'added by the landing' not in out:
                fail('a file added by a landing is not served afterwards: the flattening '
                     f'outlived its generation (rc {rc}): {out.strip()[:300]!r}')
            rc, out = run(['show', 'readme.txt', '--remote', url], client, check=False)
            if rc != 0 or 'the base readme' not in out:
                fail(f'a file that was there all along stopped being served: {out.strip()[:300]!r}')
            rc, out = run(['show', 'no/such/file.txt', '--remote', url], client, check=False)
            if rc == 0:
                fail('a path that does not exist became readable after a landing')

            b = builds()
            if len(b) < 2:
                fail('main was never flattened again for a later generation, so (b) passed '
                     'without the cache ever being invalidated')
            for gen, rows in b.items():
                if len(rows) != 1:
                    fail(f'generation {gen} flattened main {len(rows)} times after the landing')
            gen1 = max(b)
            files1 = b[gen1][0][0]
            if files1 != files0 + 1:
                fail(f'the new generation flattened {files1} files where the old one had '
                     f'{files0}; a landing that adds one file must add one live file, so '
                     'this is not the new generation\'s list')
            print(f'--- generations that flattened main: '
                  f'{ {g: rows[0] for g, rows in sorted(b.items())} } ---')
            print('PASS: one flattening per generation, repeated reads identical within a '
                  'generation, and a landing that adds a file serves it next')
            return 0
        finally:
            try:
                os.killpg(daemon.pid, signal.SIGTERM)
                daemon.wait(timeout=20)
            except (ProcessLookupError, subprocess.TimeoutExpired):
                try:
                    os.killpg(daemon.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            log.close()
            if os.environ.get('KEEP_WORK'):
                print(f'work kept at {work}')
    finally:
        if not os.environ.get('KEEP_WORK'):
            subprocess.run(['rm', '-rf', str(work)])


if __name__ == '__main__':
    sys.exit(main())
