#!/usr/bin/env python3
"""A request refused for want of a joined-tree check is refused BEFORE it is planned.

C31-R-merge-gate-early. `RequiredMerge.guard need fr evidence p` takes the plan as an
argument, and a `let` in compiled Lean is strict, so the plan was paid in full before the
refusal replaced it. Measured against production on 2026-12-25 while main had two heads:
`mochi refresh` answered "refused: publishing this merge needs a clean joined-tree
statement check" after 2 min 50 s, twice, and `mochi resolve` after 2 min 59 s. An agent
that cannot refresh cannot resolve anything either, so that is three minutes to be told to
go away. On a clone of production the same refusal measured 40,472 ms before the gate moved
and 2,057 ms after it.

Build a legacy fork before enabling pins. Once protected, a stale edit
must stay private and the legacy join still requires evidence.

A `refresh` of either must now be refused, and refused WITHOUT planning: the journal must
show `merge gate REFUSED before planning` and the request must end `outcome=refused:merge`.

THE NEGATIVE HALF IS THE ONE THAT MATTERS: with a single head the same refresh must still
move the workspace. A gate that refused there would be far worse than the cost it removes.

Usage: merge_gate_early_test.py --mochi PATH --mochid PATH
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

    work = Path(tempfile.mkdtemp(prefix='merge-gate-early-'))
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

    try:
        subprocess.run([M, 'init'], cwd=store, env=env, check=True, capture_output=True)
        src = work / 'src'
        (src / 'spec').mkdir(parents=True)
        for i in range(12):
            (src / f'f{i:02d}.txt').write_text(f'line {i}\n')
        (src / 'spec/keep').touch()
        env['MOCHI_PROPOSALS'] = str(work / 'private')
        subprocess.run([M, 'snapshot', '--agent', 'gate', '--intent', 'the base', str(src)],
                       cwd=store, env=env, check=True, capture_output=True)

        port = free_port()
        url = f'http://127.0.0.1:{port}'
        log = logpath.open('w')
        daemon = subprocess.Popen([D, 'serve', '--hot', '--footprint', '--port', str(port),
                                   '--plan-pool', '2'],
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

            # --- the negative half FIRST, on a single head ----------------------
            run(['workspace', 'new', 'solo', '--base', 'head', '--remote', url], client)
            base = (client / 'ws/solo/.mochi/base').read_text().strip()
            (client / 'ws/solo/f00.txt').write_text('line 0\nsolo edit\n')
            code, out = run(['refresh', 'solo', '--remote', url], client, check=False)
            if code != 0 or 'moved' not in out and 'keeping its edits' not in out:
                fail('a refresh with a SINGLE head was not served: ' + out.strip()[:400])
            print('  single head: refresh served')

            # --- fork main -------------------------------------------------------
            run(['workspace', 'new', 'a', '--base', base, '--remote', url], client)
            run(['workspace', 'new', 'b', '--base', base, '--remote', url], client)
            (client / 'ws/a/f01.txt').write_text('line 1\nA\n')
            (client / 'ws/b/f02.txt').write_text('line 2\nB\n')
            run(['land', '--agent', 'gate', '--intent', 'fork A', 'a', '--remote', url], client)
            run(['land', '--agent', 'gate', '--intent', 'fork B', 'b', '--remote', url], client)

            run(['workspace', 'new', 'policy', '--base', '2', '--remote', url], client)
            (client / 'ws/policy/spec/pinned').write_text('Mochi.someStatement\n')
            run(['land', '--intent', 'activate pins', 'policy', '--remote', url], client)
            old = [(store / '.mochi' / n).read_bytes() for n in ('objects', 'log')]
            code, out = run(['land', '--intent', 'stale', 'solo', '--remote', url], client, check=False)
            assert code == 1 and 'private proposal ' in out, (code, out)
            assert old == [(store / '.mochi' / n).read_bytes() for n in ('objects', 'log')]

            before = logpath.read_text().count('mochid: attempt')
            started = time.monotonic()
            code, out = run(['refresh', 'a', '--remote', url], client, check=False)
            took = time.monotonic() - started
            journal = logpath.read_text()

            if 'joined-tree statement check' not in out:
                fail('with two heads and a pinned tree the refresh was NOT refused for the '
                     f'joined-tree check, so this fixture proves nothing: {out.strip()[:400]!r}')
            if 'merge gate REFUSED before planning' not in journal:
                fail('refused, but not by the early gate: the journal has no '
                     '"merge gate REFUSED before planning" line, so the plan was paid first')
            refused = [l for l in journal.splitlines()
                       if 'mochid: request' in l and 'kind=agent:refresh' in l and 'ws=a' in l]
            if not refused:
                fail('no request line for the refused refresh')
            if 'outcome=refused:merge' not in refused[-1]:
                fail(f'the refusal is not reported as the merge gate\'s: {refused[-1]!r}')
            if 'plan_ms=' in refused[-1]:
                fail('the request line carries plan_ms, so a plan was made for a request the '
                     f'gate refuses: {refused[-1]!r}')
            after = logpath.read_text().count('mochid: attempt')
            if after != before:
                fail(f'the planner ran anyway: {after - before} new attempt line(s) for a '
                     'request the early gate refused')
            print(f'  two heads: refused in {took:.2f}s, no planning attempt')
            print('--- journal line ---')
            print(refused[-1])
            print('PASS: the joined-tree refusal is given before the plan, and a single-head '
                  'refresh is still served')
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
