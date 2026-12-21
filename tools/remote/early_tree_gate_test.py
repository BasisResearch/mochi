#!/usr/bin/env python3
"""A duplicate-path landing is refused BEFORE it is planned, and an ordinary one still lands.

C31-R-tree-gate-early. `TreeGate.guard` is defined on the plan's output batch, so a
landing it was always going to refuse for duplicate paths still paid the whole
reconciliation first. Measured on a copy of production, from a base 13 changes behind
head: 272 s and 8,066 MB of private memory in the planning child, to reach a refusal that
a path lookup gives. On the box the same landing from base 1893 against head 1924 ran 28.7
minutes and crossed a 14 GB cap.

The shape, which this builds from scratch:

  change 1   a base with some files
  workspace A at base 1 creates `dup.txt`, lands as change 2    -- main now has it
  workspace B at base 1 (which predates 2) creates `dup.txt` too

B's landing places a second inode at a path main already holds -- `treeConflicts`' third
case -- so it is refused either way. What this checks is that it is refused WITHOUT the
planner running, and that the refusal is reported as one.

THE NEGATIVE HALF MATTERS AS MUCH: a workspace at the same base that creates a path
nobody else took must still land. A check that refused that would be worse than the cost
it removes.

The hoist lives in the footprint route, so the daemon runs `--footprint`.
Usage: early_tree_gate_test.py --mochi PATH --mochid PATH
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
    if sys.platform != 'linux':
        print('skip: the bounded child the check runs in is Linux-only')
        return 0

    work = Path(tempfile.mkdtemp(prefix='early-tree-gate-'))
    env = dict(os.environ)
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_READS_LOG'):
        env.pop(key, None)
    env.update(MOCHI_DISK_FLOOR='0', MOCHI_RESOLVE_RETRY='0')
    store, client = work / 'store', work / 'client'
    store.mkdir()
    client.mkdir()
    M, D = args.mochi, args.mochid

    def run(cmd, cwd, check=True, timeout=900):
        r = subprocess.run([M, *cmd], cwd=cwd, env=env, capture_output=True, timeout=timeout)
        out = (r.stdout + r.stderr).decode('utf-8', 'replace')
        if check and r.returncode != 0:
            fail(f'{" ".join(cmd)} failed ({r.returncode}): {out.strip()}')
        return r.returncode, out

    try:
        subprocess.run([M, 'init'], cwd=store, env=env, check=True, capture_output=True)
        src = work / 'src'
        src.mkdir()
        for i in range(40):
            (src / f'f{i:02d}.txt').write_text(f'line {i}\n')
        subprocess.run([M, 'snapshot', '--agent', 'gate', '--intent', 'the base', str(src)],
                       cwd=store, env=env, check=True, capture_output=True)

        port = free_port()
        url = f'http://127.0.0.1:{port}'
        log = (work / 'daemon.log').open('w')
        daemon = subprocess.Popen([D, 'serve', '--hot', '--footprint', '--port', str(port),
                                   '--plan-pool', '1'],
                                  cwd=store, env=env, stdout=log, stderr=log,
                                  start_new_session=True)
        try:
            for _ in range(6000):
                if daemon.poll() is not None:
                    fail('the daemon exited during boot (setup, not the bug)')
                if 'ready on' in (work / 'daemon.log').read_text():
                    break
                time.sleep(0.1)
            else:
                fail('the daemon never became ready (setup, not the bug)')

            run(['workspace', 'new', 'a', '--base', 'head', '--remote', url], client)
            base = (client / 'ws/a/.mochi/base').read_text().strip()
            (client / 'ws/a/dup.txt').write_text('the first placement\n')
            run(['land', '--agent', 'gate', '--intent', 'creates dup.txt', 'a',
                 '--remote', url], client)

            # B is cut at the SAME base, which now predates the landing above.
            run(['workspace', 'new', 'b', '--base', base, '--remote', url], client)
            (client / 'ws/b/dup.txt').write_text('a second placement of the same path\n')
            before_attempts = (work / 'daemon.log').read_text().count('mochid: attempt')
            code, out = run(['land', '--agent', 'gate', '--intent', 'creates dup.txt again',
                             'b', '--remote', url], client, check=False)
            journal = (work / 'daemon.log').read_text()
            print('--- reply to the duplicate landing ---')
            print(out.strip()[:600])

            if code == 0:
                fail('the duplicate landing was accepted; main now has two inodes at one path')
            if 'directory-tree conflicts' not in out:
                fail(f'refused, but not as a tree conflict: {out.strip()!r}')
            if 'nothing was planned' not in out:
                fail('refused as a tree conflict, but not by the early check: the reply does '
                     f'not say nothing was planned. {out.strip()!r}')
            if 'early tree check REFUSED a landing before planning' not in journal:
                fail('no journal line from the early check; the late gate refused it after '
                     'planning, which is the cost this exists to remove')
            after_attempts = journal.count('mochid: attempt')
            if after_attempts != before_attempts:
                fail(f'the planner ran anyway: {after_attempts - before_attempts} new attempt '
                     'line(s) for a landing the early check refused')
            land_lines = [l for l in journal.splitlines()
                          if 'mochid: request' in l and 'kind=agent:land' in l and 'ws=b' in l]
            if not land_lines:
                fail('no request line for the refused landing')
            if 'outcome=refused' not in land_lines[-1]:
                fail(f'the refusal is not reported as one: {land_lines[-1]!r}')
            print('--- journal line ---')
            print(land_lines[-1])

            # THE NEGATIVE HALF: same base, a path nobody took, must still land.
            run(['workspace', 'new', 'c', '--base', base, '--remote', url], client)
            (client / 'ws/c/fresh.txt').write_text('a path no one else has\n')
            code, out = run(['land', '--agent', 'gate', '--intent', 'creates fresh.txt', 'c',
                             '--remote', url], client, check=False)
            if code != 0:
                fail('an ordinary landing from the same base was refused: ' + out.strip())
            if 'landed' not in out:
                fail(f'an ordinary landing from the same base did not land: {out.strip()!r}')
            print('PASS: the duplicate is refused before planning, and an ordinary landing '
                  'from the same base still lands')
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
    raise SystemExit(main())
