#!/usr/bin/env python3
"""A planning child that DIED must not be reported as the memory cap.

C27-R-childcap found this reading once already: `mochid_fork.c` returns status 2 for
a crash, a non-zero exit (the plan throwing is `_exit 4`) or a short write, and 5 for
the memory cap, but the daemon mapped both to `.error "memory"`. The operator's journal
line and the agent's reply then both said "memory cap", and two production incidents on
2026-12-13 were spent looking for 40 GB that was never used. The fix landed then was a
distinguishing LOG line only, so the same reading was still available to make -- and was
made again on 2026-12-18, when three refused lands were read as the per-child cap.

Nothing drove the status-2 branch, which is why the misreport survived two fixes.
This drives it: fire a landing, SIGKILL the planning child the moment it appears, and
check what the daemon says.

  1. the agent's reply does NOT claim a cap of any kind
  2. the reply says the planning child ended without a usable plan, and that a retry
     is worth making (a request that passed a cap will pass it again; a child that
     died will not necessarily die again -- opposite advice, so the wording matters)
  3. the journal says the same, and says NOT a cap
  4. nothing was written: objects and log are byte-identical to before
  5. the daemon is still serving afterwards

Only the kill is injected. The cap is left at its default, so nothing here can reach
one, and any mention of a cap in the reply is the bug.
Usage: plan_child_crash_test.py --mochi PATH --mochid PATH
"""
import argparse
import hashlib
import os
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def children_of(pid):
    out = set()
    try:
        for task in Path(f'/proc/{pid}/task').iterdir():
            out.update(int(x) for x in (task / 'children').read_text().split())
    except OSError:
        pass
    return out


def fail(msg):
    print(f'REPRODUCED: {msg}')
    sys.exit(1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    ap.add_argument('--files', type=int, default=400,
                    help='fixture size; the plan must outlive the poll that kills its child')
    args = ap.parse_args()
    if sys.platform != 'linux':
        print('skip: the planning child and /proc/PID/children are Linux-only')
        return 0

    work = Path(tempfile.mkdtemp(prefix='plan-child-crash-'))
    env = dict(os.environ)
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_READS_LOG'):
        env.pop(key, None)
    env['MOCHI_DISK_FLOOR'] = '0'
    store, client = work / 'store', work / 'client'
    store.mkdir()
    client.mkdir()
    try:
        subprocess.run([args.mochi, 'init'], cwd=store, env=env, check=True,
                       capture_output=True)
        src = work / 'src'
        src.mkdir()
        for i in range(args.files):
            (src / f'f{i:04d}.txt').write_text(f'line one of {i}\nline two of {i}\n')
        subprocess.run([args.mochi, 'snapshot', '--agent', 'gate', '--intent',
                        'the fixture', str(src)], cwd=store, env=env, check=True,
                       capture_output=True)
        before = {n: sha(store / '.mochi' / n) for n in ('objects', 'log')}

        port = free_port()
        url = f'http://127.0.0.1:{port}'
        log = (work / 'daemon.log').open('w')
        daemon = subprocess.Popen([args.mochid, 'serve', '--hot', '--port', str(port),
                                   '--plan-pool', '1'],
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
            ws = client / 'ws/w'
            (ws / 'f0000.txt').write_text('an edit the landing carries\n')

            land = subprocess.Popen([args.mochi, 'land', '--agent', 'gate', '--intent',
                                     'a landing whose planning child is killed', 'w',
                                     '--remote', url],
                                    cwd=client, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            killed = None
            deadline = time.monotonic() + 120
            while time.monotonic() < deadline and killed is None:
                for pid in children_of(daemon.pid):
                    try:
                        os.kill(pid, signal.SIGKILL)
                        killed = pid
                        break
                    except ProcessLookupError:
                        pass
                if killed is None:
                    time.sleep(0.005)
            if killed is None:
                fail('no planning child appeared within 120 s (setup, not the bug)')
            reply = land.communicate(timeout=600)[0].decode('utf-8', 'replace')
            print(f'killed planning child {killed}; client exit {land.returncode}')
            print('--- reply ---')
            print(reply.strip())

            journal = (work / 'daemon.log').read_text()
            if 'cap' in reply and ('exceeded' in reply or 'server\'s' in reply):
                fail('the agent is told a CAP was exceeded, but the planning child was '
                     f'killed and no cap was configured. Reply: {reply.strip()!r}')
            if 'ended without a usable plan' not in reply:
                fail('the reply does not say the planning child ended without a usable '
                     f'plan. Reply: {reply.strip()!r}')
            if 'worth one attempt' not in reply:
                fail('the reply does not say the retry is worth making, so an agent '
                     'reading it cannot tell this from a cap it should not retry. '
                     f'Reply: {reply.strip()!r}')
            if 'NOT a cap' not in journal:
                fail('the journal does not record that this was NOT a cap; an operator '
                     'reading it would look for memory that was never used '
                     '(C27-R-childcap)')
            after = {n: sha(store / '.mochi' / n) for n in ('objects', 'log')}
            if after != before:
                fail(f'the store changed although nothing was landed: {before} -> {after}')
            probe = subprocess.run([args.mochi, 'workspace', 'new', 'after', '--base',
                                    'head', '--remote', url], cwd=client, env=env,
                                   capture_output=True)
            if probe.returncode != 0:
                fail('the daemon stopped serving after its planning child was killed: '
                     + probe.stderr.decode('utf-8', 'replace').strip())
            print('PASS: a killed planning child is reported as what it is, nothing was '
                  'written, and the daemon kept serving')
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
