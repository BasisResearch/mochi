#!/usr/bin/env python3
"""A refused request must not log `outcome=answered`.

A refusal IS a reply, and the journal called every reply `answered`. Three production
refusals in two days were read as successes because of it: a Mochi land and a Kensa
resolve refused at the per-child memory cap, and a Kensa resolve refused for open
conflicts. The operator-facing consequence is that `grep outcome=` cannot separate a
refusal from a success, so the one field that says how a request ended says nothing.

(The companion defect -- `peak_mb` is the PARENT's, so a land whose child reached
7,880 MB logged `peak_mb=761` -- needs `mochid_fork.c` to return the peak it already
samples, which widens four `rfl` statements about the plan wrappers. That half is a
separate change.)

The cap is forced the way tools/remote/limits_test.sh forces it: a landing big enough to
still be planning when the cap bites -- 6,000 new files -- under `--land-mem-mb 16`. A
small landing is not enough on its own: mochid_fork.c samples the child's PRIVATE
resident memory every 100 ms, and a child that inherits everything and plans a two-file
change finishes before the second sample, so the cap is never reached. (A zero cap would
not work either: the C treats it as no cap and never samples at all.)

Usage: journal_child_peak_test.py --mochi PATH --mochid PATH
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


def request_lines(text, kind):
    out = []
    for line in text.splitlines():
        if 'mochid: request' in line and f'kind={kind} ' in line + ' ':
            out.append(line)
    return out


def field(line, name):
    m = re.search(rf'\b{name}=(\S+)', line)
    return m.group(1) if m else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    args = ap.parse_args()
    if sys.platform != 'linux':
        print('skip: the planning child and its private-resident sampling are Linux-only')
        return 0

    work = Path(tempfile.mkdtemp(prefix='journal-child-peak-'))
    env = dict(os.environ)
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_READS_LOG'):
        env.pop(key, None)
    env['MOCHI_DISK_FLOOR'] = '0'
    env['MOCHI_RESOLVE_RETRY'] = '0'
    store, client = work / 'store', work / 'client'
    store.mkdir()
    client.mkdir()
    try:
        subprocess.run([args.mochi, 'init'], cwd=store, env=env, check=True,
                       capture_output=True)
        src = work / 'src'
        src.mkdir()
        for i in range(200):
            (src / f'f{i:04d}.txt').write_text(f'one {i}\ntwo {i}\n')
        subprocess.run([args.mochi, 'snapshot', '--agent', 'gate', '--intent', 'fixture',
                        str(src)], cwd=store, env=env, check=True, capture_output=True)

        port = free_port()
        url = f'http://127.0.0.1:{port}'
        log = (work / 'daemon.log').open('w')
        daemon = subprocess.Popen([args.mochid, 'serve', '--hot', '--port', str(port),
                                   '--plan-pool', '1', '--land-mem-mb', '16'],
                                  cwd=store, env=env, stdout=log, stderr=log,
                                  start_new_session=True)
        try:
            for _ in range(3000):
                if daemon.poll() is not None:
                    fail('the daemon exited during boot (setup, not the bug)')
                if 'ready on' in (work / 'daemon.log').read_text():
                    break
                time.sleep(0.1)
            else:
                fail('the daemon never became ready (setup, not the bug)')

            subprocess.run([args.mochi, 'workspace', 'new', 'w', '--base', 'head',
                            '--remote', url], cwd=client, env=env, check=True,
                           capture_output=True)
            # Big enough to still be planning when the cap bites (limits_test.sh's recipe).
            for i in range(6000):
                (client / f'ws/w/big{i}.txt').write_text(f'def g():\n    return {i}\n')
            land = subprocess.run([args.mochi, 'land', '--agent', 'gate', '--intent',
                                   'a landing the per-child cap refuses', 'w',
                                   '--remote', url],
                                  cwd=client, env=env, capture_output=True, timeout=1800)
            reply = (land.stdout + land.stderr).decode('utf-8', 'replace')
            print('--- client reply ---')
            print(reply.strip())
            if 'cap' not in reply:
                fail('the landing was not refused at a cap, so this run drives nothing '
                     f'(setup, not the bug). Reply: {reply.strip()!r}')

            journal = (work / 'daemon.log').read_text()
            lines = request_lines(journal, 'agent:land')
            if not lines:
                fail('no `mochid: request ... kind=agent:land` line at all')
            line = lines[-1]
            print('--- journal line ---')
            print(line)

            outcome = field(line, 'outcome')
            if not (outcome or '').startswith('refused'):
                fail('a landing refused at the per-child memory cap logged '
                     f'outcome={outcome}, so an operator cannot tell it from a success. '
                     f'Line: {line!r}')

            # And a request that was answered must still say so.
            ok = subprocess.run([args.mochi, 'workspace', 'new', 'after', '--base',
                                 'head', '--remote', url], cwd=client, env=env,
                                capture_output=True)
            if ok.returncode != 0:
                fail('the daemon stopped serving after the capped landing: '
                     + ok.stderr.decode('utf-8', 'replace').strip())
            journal = (work / 'daemon.log').read_text()
            answered = [l for l in journal.splitlines()
                        if 'mochid: request' in l and 'outcome=answered' in l]
            if not answered:
                fail('no request logs outcome=answered any more, so the new outcome '
                     'replaced the old one instead of distinguishing it')
            print(f'PASS: the refused landing says outcome={outcome}; '
                  f'{len(answered)} answered request(s) still say answered')
            return 0
        finally:
            try:
                os.killpg(daemon.pid, signal.SIGTERM)
                daemon.wait(timeout=15)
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
