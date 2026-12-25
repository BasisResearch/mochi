#!/usr/bin/env python3
"""`mochi conflicts` answers from a per-generation memo, and the memo moves with main.

C31-R-conflicts-gen. `ConflictsDrops.itemsOf` is a function of the publication alone:
the key tables, the head source, the conflicted and dropped files, and the flag rows
pinned with it. Every request rebuilt all of it. Measured on a clone of production's
store at 2,118 changes: 15 s and 3.0 GB of churn per `mochi conflicts`, of which 7 s was
spent before a single flag row was looked at, and the answer was the same every time.

The daemon now keeps the items for one generation and renders either reply mode from
them (`planWith_itemsOf`), and builds them off the request path at every publication.
Production clone after: 0.18 s per request, 23 MB.

WHAT THIS PINS, and the second half is the one that matters:

(a) Two `mochi conflicts` of the same generation give byte-identical output and the
    daemon builds the items ONCE. A regression that rebuilds per request shows up as
    a second `conflicts items: built` line for the same generation.

(b) A landing that CHANGES the answer changes the answer. A memo that outlived its
    generation would report an open conflict as absent -- silently, which is the worst
    failure this code has: an agent reads `mochi conflicts` to find what it must
    resolve. Here workspace `b`, cut at a base that predates `a`'s landing, lands an
    overlapping edit to the same file; the conflict must appear in the next reply.

Usage: conflicts_gen_memo_test.py --mochi PATH --mochid PATH
"""
import argparse
import os
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path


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

    work = Path(tempfile.mkdtemp(prefix='conflicts-gen-memo-'))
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

    def built_for(journal, gen):
        return journal.count(f'conflicts items: built gen={gen} ')

    try:
        subprocess.run([M, 'init'], cwd=store, env=env, check=True, capture_output=True)
        src = work / 'src'
        src.mkdir()
        for i in range(20):
            (src / f'f{i:02d}.txt').write_text(f'line {i}\n')
        (src / 'shared.txt').write_text('one\ntwo\nthree\n')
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

            run(['workspace', 'new', 'a', '--base', 'head', '--remote', url], client)
            base = (client / 'ws/a/.mochi/base').read_text().strip()
            run(['workspace', 'new', 'b', '--base', base, '--remote', url], client)

            # (a) the same generation answers twice, built once.
            rc1, out1 = run(['conflicts', '--all', '--remote', url], client, check=False)
            rc2, out2 = run(['conflicts', '--all', '--remote', url], client, check=False)
            if rc1 not in (0, 4) or rc2 not in (0, 4):
                fail(f'conflicts did not answer (rc {rc1}, {rc2}): {out1.strip()[:300]}')
            if out1 != out2:
                fail('two conflicts of one generation gave different output;\n'
                     f'first: {out1.strip()[:300]!r}\nsecond: {out2.strip()[:300]!r}')
            journal = logpath.read_text()
            gens = sorted({int(l.split('gen=')[1].split(' ')[0])
                           for l in journal.splitlines()
                           if 'conflicts items: built gen=' in l})
            if not gens:
                fail('the daemon never logged that it built the conflicts items; the memo '
                     'is not on the path this pins')
            for g in gens:
                if built_for(journal, g) != 1:
                    fail(f'generation {g} built its conflicts items {built_for(journal, g)} '
                         'times; a generation must build them once')

            # (b) a landing that changes the answer changes the answer.
            (client / 'ws/a/shared.txt').write_text('one\nA EDIT\nthree\n')
            run(['land', '--agent', 'memo', '--intent', 'a edits shared.txt', 'a',
                 '--remote', url], client)
            (client / 'ws/b/shared.txt').write_text('one\nB EDIT\nthree\n')
            code, out = run(['land', '--agent', 'memo', '--intent', 'b edits shared.txt too',
                             'b', '--remote', url], client, check=False)
            # A conflicted landing lands and reports the conflict with a non-zero exit;
            # that is the fixture working, not a failure. What must not happen is the
            # landing not happening, or being reported clean.
            if 'landed' not in out:
                fail(f'b\'s landing did not land: {out.strip()[:400]}')
            if 'conflicted' not in out:
                fail('the overlapping landing was reported clean, so this fixture no longer '
                     f'makes a conflict and (b) proves nothing: {out.strip()[:400]!r}')

            rc3, out3 = run(['conflicts', '--all', '--remote', url], client, check=False)
            if rc3 not in (0, 4):
                fail(f'conflicts after the landing did not answer (rc {rc3}): {out3.strip()[:300]}')
            if out3 == out2:
                fail('conflicts returned the PREVIOUS generation\'s answer after a landing '
                     'that made a conflict: the memo outlived its generation')
            if 'shared.txt' not in out3:
                fail('the new conflict on shared.txt is not in the reply after the landing:\n'
                     f'{out3.strip()[:600]!r}')

            journal = logpath.read_text()
            gens = sorted({int(l.split('gen=')[1].split(' ')[0])
                           for l in journal.splitlines()
                           if 'conflicts items: built gen=' in l})
            if len(gens) < 2:
                fail('the items were never rebuilt for a later generation, so (b) passed '
                     'without the memo ever being invalidated')
            for g in gens:
                if built_for(journal, g) != 1:
                    fail(f'generation {g} built its conflicts items {built_for(journal, g)} '
                         'times after the landings')
            print(f'--- generations that built items: {gens} ---')
            print('PASS: one build per generation, both replies byte-identical within a '
                  'generation, and a landing that makes a conflict shows it')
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
