#!/usr/bin/env python3
"""Resolve regressions in a tiny private repository. No production requests."""
import argparse
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time


def main():
    repo = Path(__file__).resolve().parents[2]
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--mochi', type=Path, default=repo/'spec/.lake/build/bin/mochi')
    ap.add_argument('--mochid', type=Path, default=repo/'spec/.lake/build/bin/mochid')
    ap.add_argument('--mode', choices=['local', 'loaded', 'mapped', 'socket'], default='local')
    ap.add_argument('--nested', action='store_true')
    ap.add_argument('--binary', action='store_true')
    ap.add_argument('--case', choices=['failed', 'nonempty', 'sides', 'blind', 'blind-landing-only', 'fresh-empty', 'retry-sides', 'backup-error', 'all'], default='all')
    args = ap.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G')
    for k in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_AUTO_UPGRADE', 'MOCHID_FOOTPRINT',
              'MOCHI_TYPED_RESOLVE', 'MOCHI_LEANFACTS'):
        env.pop(k, None)
    checks = 0
    rel = Path('sub/a.txt' if args.nested else 'a.txt')
    mine = b'bob\x00\xff\n' if args.binary else b'bob\n'
    with tempfile.TemporaryDirectory(prefix='mochi-resolve-atomic-') as temp:
        root = Path(temp)
        for case in (['failed', 'nonempty', 'sides', 'blind', 'blind-landing-only', 'fresh-empty', 'retry-sides', 'backup-error'] if args.case == 'all' else [args.case]):
            base = root/case
            source, store, client = [base/n for n in ('source', 'store', 'client')]
            for p in (source, store, client):
                p.mkdir(parents=True)
            (source/rel).parent.mkdir(parents=True, exist_ok=True)
            (source/rel).write_bytes(b'base\n')
            url = None
            def cli(words, expected=0, where=None, remote=True):
                nonlocal checks
                cmd = [str(args.mochi.resolve()), *words]
                if remote and url:
                    cmd += ['--remote', url]
                p = subprocess.run(cmd, cwd=where or client, env=env,
                                   capture_output=True, timeout=45)
                assert p.returncode in (expected if isinstance(expected, tuple) else (expected,)), (words, p.returncode, p.stdout, p.stderr)
                checks += 1
                return p
            cli(['init'], where=store, remote=False)
            cli(['snapshot', '--agent', 'setup', str(source)], where=store, remote=False)
            daemon = None
            try:
                if args.mode != 'local':
                    with socket.socket() as s:
                        s.bind(('127.0.0.1', 0))
                        port = s.getsockname()[1]
                    url = f'http://127.0.0.1:{port}'
                    logpath = base/'daemon.log'
                    with logpath.open('wb') as log:
                        command = ([sys.executable, str(repo/'tools/remote/inetd.py'),
                                    str(args.mochid.resolve()), str(store), str(port)]
                                   if args.mode == 'socket' else
                                   [str(args.mochid.resolve()), 'serve',
                                    *(['--footprint'] if args.mode == 'mapped' else ['--hot', '--no-mapped']),
                                    '--plan-pool', '1', '--port', str(port)])
                        daemon = subprocess.Popen(command, cwd=store, env=env, stdout=log, stderr=log)
                    end = time.monotonic()+30
                    while 'ready' not in logpath.read_text():
                        assert daemon.poll() is None, logpath.read_text()
                        assert time.monotonic() < end, logpath.read_text()
                        time.sleep(.02)
                else:
                    client = store
                for w in (['alice', 'bob', 'bob-retry'] if case == 'retry-sides' else ['alice', 'bob']):
                    cli(['workspace', 'new', w, '--base', 'head' if case == 'nonempty' else '1'])
                a, b = client/'ws/alice'/rel, client/'ws/bob'/rel
                a.write_bytes(b'alice\n')
                b.write_bytes(mine)
                if case == 'retry-sides':
                    (client/'ws/bob-retry'/rel).write_bytes(mine)
                cli(['land', '--intent', 'alice side', 'alice'])
                landed = cli(['land', '--intent', 'bob side', 'bob'], expected=3)
                active = 'bob'
                if case == 'retry-sides':
                    before_retry = {n: (store/'.mochi'/n).read_bytes() for n in ('objects', 'log')}
                    landed = cli(['land', '--agent', 'bob', '--intent', 'bob side', 'bob-retry'], expected=3)
                    assert before_retry == {n: (store/'.mochi'/n).read_bytes() for n in before_retry}
                    active = 'bob-retry'
                    b = client/'ws'/active/rel
                conflicts = json.loads(cli(['conflicts', '--json'], expected=4).stdout)
                f = next(i['id'] for i in conflicts['items'] if i['id'].startswith('F'))
                ws = client/'ws'/active
                if case in ('failed', 'nonempty', 'blind', 'blind-landing-only'):
                    if case == 'nonempty':
                        # Gates's non-empty Bob sequence: do not amend or empty the file
                        # between the conflicted land, failed resolve, and refresh.
                        assert mine and b.read_bytes() == mine
                    else:
                        # This edit made the old unsuccessful resolve add a second flag.
                        b.write_bytes(b'' if case.startswith('blind') else b'bob amended before refresh\n')
                    before_store = {n: (store/'.mochi'/n).read_bytes()
                                    for n in ('objects', 'log', 'events.jsonl')}
                    before_ws = {p.relative_to(ws): p.read_bytes()
                                 for p in ws.rglob('*') if p.is_file()}
                    ids = ['L3'] if case == 'blind-landing-only' else [f, 'L3']
                    out = cli(['resolve', *ids, '--workspace', active], expected=(0, 5))
                    if out.returncode == 0:
                        chosen = b.read_bytes()
                        cli(['refresh', active])
                        raise AssertionError(('blind resolve accepted unseen writers', 'chosen', chosen,
                                              'after refresh', b.read_bytes(), out.stdout))
                    after_store = {n: (store/'.mochi'/n).read_bytes() for n in before_store}
                    after_ws = {p.relative_to(ws): p.read_bytes()
                                for p in ws.rglob('*') if p.is_file()}
                    assert before_store == after_store, ('failed resolve committed store bytes/events', {n: (len(before_store[n]), len(after_store[n]), after_store[n][len(before_store[n]):]) for n in before_store if before_store[n] != after_store[n]}, out.stdout, out.stderr)
                    assert before_ws == after_ws, 'failed resolve changed workspace or base'
                    assert b'no change landed' in out.stderr+out.stdout
                    rejected_json = cli(['resolve', *ids, '--workspace', active, '--json'], expected=5)
                    assert json.loads(rejected_json.stdout)['committed'] is False
                    assert before_store == {n: (store/'.mochi'/n).read_bytes() for n in before_store}
                    assert before_ws == {p.relative_to(ws): p.read_bytes() for p in ws.rglob('*') if p.is_file()}
                    again = json.loads(cli(['conflicts', '--json'], expected=4).stdout)
                    assert conflicts == again, 'failed resolve added another flag'
                    checks += 4
                if case not in ('failed', 'blind', 'blind-landing-only'):
                    # Refresh must retain the exact input before replacing the working file.
                    saved = ws/'.mochi/conflicts'/rel.parent/(rel.name+'.workspace-3')
                    if case == 'backup-error':
                        saved.parent.mkdir(parents=True, exist_ok=True)
                        saved.mkdir()
                        base_before = (ws/'.mochi/base').read_bytes()
                        cli(['refresh', active], expected=1)
                        assert b.read_bytes() == mine, 'backup failure overwrote the working file'
                        assert (ws/'.mochi/base').read_bytes() == base_before
                        saved.rmdir()
                    cli(['refresh', active])
                    assert saved.is_file() and saved.read_bytes() == mine, \
                        'refresh did not preserve the resolver input'
                    if case == 'nonempty':
                        first_working = b.read_bytes()
                        side_dir = ws/'.mochi/conflicts'/rel.parent
                        first_sides = {p.name: p.read_bytes()
                                       for p in side_dir.glob(rel.name+'.*')}
                        assert first_sides[rel.name+'.2'] == b'alice\n', first_sides
                        assert first_sides[rel.name+'.3'] == mine, first_sides
                        checks += 3
                    assert f'mochi refresh {active} before resolving'.encode() in landed.stdout
                    hint = cli(['conflicts'], expected=4)
                    assert b'mochi refresh NAME' in hint.stdout
                    cli(['refresh', active])
                    sides = [p.read_bytes() for p in (ws/'.mochi/conflicts'/rel.parent).glob(rel.name+'.*')]
                    assert mine in sides and b'alice\n' in sides, sides
                    assert saved.read_bytes() == mine
                    # A deliberate resolution still commits and closes both original IDs.
                    chosen = (mine if case == 'nonempty' else
                              b'' if case == 'fresh-empty' else b'alice and bob\n')
                    b.write_bytes(chosen)
                    cli(['resolve', f, 'L3', '--workspace', active])
                    cli(['conflicts', '--json'])
                    cli(['refresh', active])
                    assert b.read_bytes() == chosen, 'resolved choice changed on refresh'
                    assert saved.read_bytes() == mine
                    checks += 4
                    if case == 'nonempty':
                        print(json.dumps({'case': case, 'mode': args.mode, 'file_id': f,
                                          'path': str(rel), 'bob_hex': mine.hex(),
                                          'working_after_first_refresh_hex': first_working.hex(),
                                          'sides_after_first_refresh': {
                                              name: data.hex() for name, data in first_sides.items()},
                                          'after_resolve_and_refresh_hex': b.read_bytes().hex()}))
            finally:
                if daemon is not None:
                    daemon.terminate()
                    daemon.wait(timeout=10)
    print(f'resolve atomic {args.mode}: {checks} checks, mismatches 0')


if __name__ == '__main__':
    main()
