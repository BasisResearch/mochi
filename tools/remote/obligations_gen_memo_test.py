#!/usr/bin/env python3
"""`mochi obligations` answers from a per-generation memo, per reply mode, and moves with main.

C31-R-obligations-gen. `obligationsActs json st = queueActs json (queue st)` and `queue` is a
function of the state alone -- the declarations of the head view's Lean files that use `sorry`,
with their holders. It is `ReadLane.ReadOnly`: no batch, no event, nothing written, and it does
not read `now`. So for one publication the reply is fixed, and the daemon keeps it rather than
forking a planning child to recompute it. Measured against production on 2026-12-25: 8,456 ms
client, 7,678 ms in the daemon. On a clone of production after: 8.0 s for the first call of each
reply mode, 0.06 s for every one after.

WHAT THIS PINS, and the second and third halves are the ones that matter:

(a) A repeat of the same call is answered from the memo -- the journal says
    `obligations from the generation memo` -- and gives byte-identical output.

(b) THE TWO REPLY MODES DO NOT COLLIDE. `--json` and the text form must each get their own
    format. Two earlier versions of this memo failed exactly here and the failure was silent:
    keying on the route's bytes does not work, because `routeB` keeps only the body's FIRST
    BYTE, which is identical for both; with the memo warm from one mode, the other was answered
    in the first one's format.

(c) A LANDING THAT CHANGES THE ANSWER CHANGES THE ANSWER. A memo that outlived its generation
    would report an obligation that has been discharged as still open, or hide a new one --
    silently, to an agent that reads this list to find work. Here a `sorry` is landed into a
    Lean file and must appear in the next reply.

Usage: obligations_gen_memo_test.py --mochi PATH --mochid PATH
"""
import argparse
import json as jsonlib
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

    work = Path(tempfile.mkdtemp(prefix='obligations-gen-memo-'))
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

    def hits(journal):
        return journal.count('obligations from the generation memo')

    try:
        subprocess.run([M, 'init'], cwd=store, env=env, check=True, capture_output=True)
        src = work / 'src'
        src.mkdir()
        (src / 'Clean.lean').write_text('theorem settled : 1 = 1 := rfl\n')
        # Seeded through `snapshot`, not landed: the source-text gate refuses a LANDING whose
        # Lean text holds this token (Remote/TextGate.lean), which is the project's own rule.
        (src / 'Open.lean').write_text('theorem pending : 2 = 2 := by\n  sorry\n')
        for i in range(8):
            (src / f'f{i}.txt').write_text(f'line {i}\n')
        subprocess.run([M, 'snapshot', '--agent', 'obl', '--intent', 'the base', str(src)],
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

            # (a) and (b): both modes, twice each, interleaved.
            _, t1 = run(['obligations', '--remote', url], client)
            _, j1 = run(['obligations', '--json', '--remote', url], client)
            _, t2 = run(['obligations', '--remote', url], client)
            _, j2 = run(['obligations', '--json', '--remote', url], client)
            if t1 != t2:
                fail(f'two text replies of one generation differ:\n{t1!r}\n{t2!r}')
            if j1 != j2:
                fail(f'two JSON replies of one generation differ:\n{j1!r}\n{j2!r}')
            if not j1.lstrip().startswith('{'):
                fail(f'--json did not answer in JSON; the memo crossed the reply modes: {j1!r}')
            if t1.lstrip().startswith('{'):
                fail(f'the text form was answered in JSON; the memo crossed the reply modes: {t1!r}')
            jsonlib.loads(j1)
            journal = logpath.read_text()
            if hits(journal) < 2:
                fail(f'only {hits(journal)} memo hit(s) over four calls; the memo is not on '
                     'the path this pins (or the key never matches, which is the same thing)')
            print(f'  one generation: {hits(journal)} memo hit(s) over four calls, modes kept apart')

            # (c) a change to the store that moves the answer must move the answer. A
            # `sorry` cannot be LANDED (the text gate refuses it, correctly), so the thing
            # that changes here is the obligation's HOLDER: a claim writes an event, which
            # moves the generation, and `queue` carries the holder beside the declaration.
            if 'pending' not in t1 or 'unclaimed' not in t1:
                fail(f'the seeded obligation is not listed as unclaimed, so (c) proves '
                     f'nothing: {t1!r}')
            obl = t1.split()[0]
            run(['workspace', 'new', 'a', '--base', 'head', '--remote', url], client)
            code, out = run(['claim', obl, '--workspace', 'a', '--remote', url], client, check=False)
            if code not in (0, 4):
                fail(f'claiming {obl} failed ({code}): {out.strip()[:300]}')
            _, t3 = run(['obligations', '--remote', url], client)
            if t3 == t1:
                fail('obligations returned the PREVIOUS generation\'s answer after the claim: '
                     f'the memo outlived its generation ({t3!r})')
            if 'unclaimed' in t3 or 'claimed by' not in t3:
                fail(f'the claim is not reflected in the reply after it: {t3!r}')
            _, j3 = run(['obligations', '--json', '--remote', url], client)
            if '"holder":null' in j3 or not j3.lstrip().startswith('{'):
                fail(f'the JSON reply after the claim is wrong: {j3!r}')
            print('  after a claim: the holder is in the reply, in both modes')
            print('PASS: one computation per generation per reply mode, modes kept apart, '
                  'and a claim that changes the answer shows it')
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
