#!/usr/bin/env python3
"""Refusals and resolves in a tiny private repository. No production requests.

`blind`, `amended`: a workspace that never saw main cannot close the archived stale landing.
`overlap`, `retry`, `empty`, `binary`: an overlapping edit is refused every time it is sent,
refresh never replaces the author's bytes, and the reviewed choice lands exactly as written.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis

CASES = ('blind', 'amended', 'overlap', 'retry', 'empty', 'binary')


def main():
    repo = Path(__file__).resolve().parents[2]
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--mochi', type=Path, default=repo/'spec/.lake/build/bin/mochi')
    ap.add_argument('--mochid', type=Path, default=repo/'spec/.lake/build/bin/mochid')
    ap.add_argument('--mode', choices=['local', 'serve'], default='local')
    ap.add_argument('--case', choices=[*CASES, 'all'], default='all')
    args = ap.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G', MOCHI_AUTO_UPGRADE='0')
    for k in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_LEANFACTS'):
        env.pop(k, None)
    checks = 0
    seeds = {}
    rel = Path('sub/a.txt')
    with tempfile.TemporaryDirectory(prefix='mochi-resolve-atomic-') as temp:
        root = Path(temp)
        for case in CASES if args.case == 'all' else [args.case]:
            base = root/case
            source, store, client = [base/n for n in ('source', 'store', 'client')]
            client.mkdir(parents=True)
            carried = case in ('blind', 'amended')
            if carried not in seeds:
                (source/rel).parent.mkdir(parents=True)
                (source/rel).write_bytes(b'base\n')
                (source/'other').write_bytes(b'base\n')
                seeds[carried] = base/'seed', genesis(args.mochi, args.mochid, base/'seed', source, stale=(
                    {str(rel): b'alice\n'}, {'other': b'right\n'}, str(rel)) if carried else None)
            seed, checked = seeds[carried]
            shutil.copytree(seed, store)
            env.update(checked)
            url = daemon = None

            def cli(words, expected=0):
                nonlocal checks
                cmd = [str(args.mochi.resolve()), *words, *(['--remote', url] if url else [])]
                p = subprocess.run(cmd, cwd=client, env=env, capture_output=True, timeout=45)
                assert p.returncode == expected, (case, words, p.returncode, p.stdout, p.stderr)
                checks += 1
                return p

            def durable():
                return {n: (store/'.mochi'/n).read_bytes() for n in ('objects', 'log')}

            def tree(ws):
                """The workspace. Status may cache what it reads of an unchanged base."""
                return {p.relative_to(ws): p.read_bytes() for p in ws.rglob('*')
                        if p.is_file() and p.name != 'status-basis'}

            def refused(words, ws, expected=1):
                """Exit nonzero, claim nothing, and leave the store and workspace alone."""
                before = durable(), tree(ws)
                p = cli(words, expected)
                assert b'"committed":true' not in p.stdout and b'"ok":true' not in p.stdout, p
                assert before == (durable(), tree(ws)), (case, words, 'refusal changed something', p)
                return p

            try:
                if args.mode == 'local':
                    client = store
                else:
                    with socket.socket() as s:
                        s.bind(('127.0.0.1', 0))
                        port = s.getsockname()[1]
                    logpath = base/'daemon.log'
                    command = [str(args.mochid.resolve()), 'serve', '--plan-pool', '1', '--port', str(port)]
                    with logpath.open('wb') as log:
                        daemon = subprocess.Popen(command, cwd=store, env=env, stdout=log, stderr=log)
                    end = time.monotonic()+30
                    while 'ready' not in logpath.read_text():
                        assert daemon.poll() is None and time.monotonic() < end, logpath.read_text()
                        time.sleep(.02)
                    url = f'http://127.0.0.1:{port}'

                if carried:
                    cli(['workspace', 'new', 'bob', '--base', '1'])
                    bob = client/'ws/bob'
                    (bob/rel).write_bytes(b'' if case == 'blind' else b'bob amended before refresh\n')
                    listed = json.loads(cli(['conflicts', '--json']).stdout)
                    assert listed['open'] == ['L3'], listed
                    refused(['resolve', 'L3', '--workspace', 'bob'], bob, 5)
                    refused(['resolve', 'L3', '--workspace', 'bob', '--json'], bob, 5)
                    assert json.loads(cli(['conflicts', '--json']).stdout) == listed, 'the item changed'
                    chosen = b'alice, read by bob\n'
                else:
                    mine = b'bob\x00\xff\n' if case == 'binary' else b'bob\n'
                    for w in ('alice', 'bob', 'bob-retry'):
                        cli(['workspace', 'new', w, '--base', '1'])
                    bob = client/'ws/bob'
                    (client/'ws/alice'/rel).write_bytes(b'alice\n')
                    (bob/rel).write_bytes(mine)
                    cli(['land', '--intent', 'alice side', 'alice'])
                    out = refused(['land', '--intent', 'bob side', 'bob'], bob).stderr
                    key = out.split(b'private proposal ', 1)[1].split()[0].decode()
                    kept = subprocess.run([str(args.mochi.resolve()), 'proposal', 'file', key, str(rel)],
                                          cwd=client, env=env, capture_output=True, timeout=45)
                    assert kept.returncode == 0 and kept.stdout == mine, kept
                    for _ in range(2):      # refresh shows both sides and replaces neither
                        reply = json.loads(refused(['refresh', 'bob', '--json'], bob, 3).stdout)
                        assert reply['conflicts'] == [str(rel)] and reply['sides'], reply
                    if case == 'retry':     # the same edit again, from another workspace
                        again = client/'ws/bob-retry'
                        (again/rel).write_bytes(mine)
                        refused(['land', '--agent', 'bob', '--intent', 'bob side', 'bob-retry'], again)
                        refused(['land', '--intent', 'bob side', 'bob'], bob)
                    assert json.loads(cli(['conflicts', '--json']).stdout)['items'] == []
                    chosen = b'' if case == 'empty' else mine if case == 'binary' else b'alice and bob\n'

                # A deliberate choice, made on current main, commits exactly those bytes.
                cli(['workspace', 'new', 'review', '--base', 'head'])
                review = client/'ws/review'/rel
                assert review.read_bytes() == b'alice\n'
                review.write_bytes(chosen)
                cli(['resolve', 'L3', '--workspace', 'review'] if carried else ['land', 'review'])
                cli(['refresh', 'review'])
                assert review.read_bytes() == chosen, 'the landed choice changed on refresh'
                cli(['workspace', 'new', 'after', '--base', 'head'])
                assert (client/'ws/after'/rel).read_bytes() == chosen
                assert json.loads(cli(['conflicts', '--json']).stdout)['open'] == []
            finally:
                if daemon is not None:
                    daemon.terminate()
                    daemon.wait(timeout=10)
    print(f'resolve atomic {args.mode}: {checks} checks, mismatches 0')


if __name__ == '__main__':
    main()
