#!/usr/bin/env python3
"""The status basis for a new head is built off the request path, and only once.

C31-R-status-basis-warm. `f.bases` holds a basis per BASE CHANGE -- a basis for change n is
immutable, which is why that cache survives a landing -- so the FIRST `mochi workspace status`
at a new head produced it in a bounded child while an agent waited, and every one after was a
hash lookup. Measured on production with 2140: 12,456 ms, then 1,624 ms, then 1,624 ms. The
daemon now does that work at the end of each generation's warm instead.

WHAT THIS PINS:

(a) The boot generation's basis is warmed without a request: the journal says
    `status basis: warmed base=N`.

(b) A `workspace status` at that base produces NO SECOND basis. Exactly one
    `status basis: base=N child=true` line exists for that base -- the warm's. This is the
    property that makes the request fast, stated as "the agent did not pay for it" rather
    than as a time, so it does not become a speed assertion on a loaded machine.

(c) A LANDING moves it: the new head's basis is warmed too, and a status at the new head
    pays for nothing. Without this the warm would help only until someone landed.

(d) THE ORDERING THAT MAKES IT WORK. The basis warm is asked for at the END of the
    conflicts-items warm, not beside it. Run together, the basis warm's bounded child was
    still unfinished at its 30 s budget while the items were being built next to it, where
    the same warm on a quiet daemon takes about 3 s. So `conflicts items: built` must come
    before `status basis: warmed` for the same generation, and no warm may be recorded as
    having given up.

Usage: status_basis_warm_test.py --mochi PATH --mochid PATH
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

    work = Path(tempfile.mkdtemp(prefix='status-basis-warm-'))
    env = dict(os.environ)
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_READS_LOG', 'MOCHI_AUTO_UPGRADE',
                'MOCHI_AUTOMATION'):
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
        if check and r.returncode not in (0, 4):
            fail(f'{" ".join(cmd)} failed ({r.returncode}): {out.strip()}')
        return r.returncode, out

    # 60 s: this fixture is one change, so its items build and its basis warm are each a
    # second or two even on a loaded machine. A longer wait only makes a RED run slow.
    def wait_for(pattern, what, seconds=60):
        deadline = time.monotonic() + seconds
        while time.monotonic() < deadline:
            if re.search(pattern, logpath.read_text()):
                return logpath.read_text()
            time.sleep(0.2)
        fail(f'{what}: no {pattern!r} in the journal within {seconds}s;\n'
             + logpath.read_text()[-1500:])

    def produced(journal, n):
        return len(re.findall(rf'status basis: base={n} child=', journal))

    try:
        subprocess.run([M, 'init'], cwd=store, env=env, check=True, capture_output=True)
        src = work / 'src'
        src.mkdir()
        for i in range(40):
            (src / f'f{i:02d}.txt').write_text(f'line {i}\n' + 'x' * 2048)
        subprocess.run([M, 'snapshot', '--agent', 'warm', '--intent', 'the base', str(src)],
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

            # (a) and (d): the items first, then the basis, and neither gives up.
            journal = wait_for(r'status basis: warmed base=\d+', 'the boot generation')
            first = int(re.search(r'status basis: warmed base=(\d+)', journal).group(1))
            if 'gave up' in journal or 'produced none' in journal:
                fail('a warm gave up or produced nothing on an idle daemon:\n'
                     + '\n'.join(l for l in journal.splitlines() if 'status basis' in l))
            items = journal.find('conflicts items: built')
            basis = journal.find('status basis: warmed')
            if items == -1:
                fail('the conflicts items were never built, so the ordering (d) cannot hold')
            if not items < basis:
                fail('the basis warm was recorded BEFORE the conflicts items were built; run '
                     'together they starve each other, which is what the ordering exists to stop')
            print(f'  boot: items built, then basis for {first} warmed, in that order')

            # (b) a status at that base pays for nothing.
            before = produced(journal, first)
            run(['workspace', 'new', 'a', '--base', str(first), '--remote', url], client)
            run(['workspace', 'status', 'a', '--remote', url], client)
            after = produced(logpath.read_text(), first)
            if after != before:
                fail(f'a status at base {first} produced the basis again '
                     f'({before} -> {after} production line(s)); the warm bought nothing')
            print(f'  a status at {first} produced no second basis ({after} in all)')

            # (c) a landing moves it.
            (client / 'ws/a/f00.txt').write_text('line 0\nan edit\n')
            run(['land', '--agent', 'warm', '--intent', 'moves the head', 'a', '--remote', url],
                client)
            journal = wait_for(rf'status basis: warmed base=(?!{first}\b)\d+', 'the landed head')
            latest = int(re.findall(r'status basis: warmed base=(\d+)', journal)[-1])
            if latest == first:
                fail('no basis was warmed for the head the landing created')
            before = produced(journal, latest)
            run(['workspace', 'new', 'b', '--base', str(latest), '--remote', url], client)
            run(['workspace', 'status', 'b', '--remote', url], client)
            after = produced(logpath.read_text(), latest)
            if after != before:
                fail(f'a status at the landed head {latest} produced the basis again '
                     f'({before} -> {after}); the warm does not follow a landing')
            if 'gave up' in logpath.read_text():
                fail('a warm gave up after the landing:\n' + '\n'.join(
                    l for l in logpath.read_text().splitlines() if 'status basis' in l))
            print(f'  after a landing: basis for {latest} warmed, and a status at it paid nothing')
            print('PASS: the basis is warmed off the request path, once per head, after the '
                  'items build and never beside it')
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
