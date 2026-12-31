#!/usr/bin/env python3
"""CLI routes and kept-table conflicts, on private stores only.

The local client and the daemon must agree.
An overlapping edit is refused and lists nothing; `stale` and `resolved` read the archived
stale landing a migration can carry over."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis


def main():
    repo = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mochi', type=Path, default=repo/'spec/.lake/build/bin/mochi')
    parser.add_argument('--mochid', type=Path, default=repo/'spec/.lake/build/bin/mochid')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    mochi, mochid = str(args.mochi.resolve()), str(args.mochid.resolve())
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_AUTO_UPGRADE', 'MOCHID_FOOTPRINT',
                'MOCHI_MAPPED', 'MOCHI_LEANFACTS'):
        env.pop(key, None)
    checks, mismatches, regressions, batches, seeds = 0, [], [], [], {}
    temporary = tempfile.TemporaryDirectory(prefix='mochi-mapped-cli-') if args.out is None else None
    root = Path(temporary.name) if temporary else args.out.resolve()
    if not temporary:
        root.mkdir(parents=True, exist_ok=False)

    def run(cwd, words, expected=(0,), binary=mochi):
        p = subprocess.run([binary, *words], cwd=cwd, env=env, capture_output=True, timeout=40)
        assert p.returncode in expected, (words, p.returncode, p.stdout, p.stderr)
        return p.returncode, p.stdout, p.stderr

    def same(label, a, b):
        nonlocal checks
        checks += 1
        if a != b:
            mismatches.append(label)

    def raw(port, path):
        with socket.create_connection(('127.0.0.1', port), timeout=10) as s:
            s.settimeout(40)
            s.sendall(f'GET {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n'.encode())
            chunks = []
            while data := s.recv(65536):
                chunks.append(data)
        return b''.join(chunks)

    try:
        for case in ('empty', 'clean', 'file', 'tree', 'dropped', 'stale', 'resolved'):
            base = root/case
            store, source = base/'store', base/'source'
            store.mkdir(parents=True)
            source.mkdir()
            if case != 'empty':
                (source/'a.txt').write_bytes(b'base\n')
                (source/'binary.dat').write_bytes(b'\x00\xffraw\r\nbytes\x80')
                (source/'empty.txt').write_bytes(b'')
                (source/'space λ.txt').write_bytes('unicode λ\n'.encode())
            carried = ({'a.txt': b'left\n'}, {'empty.txt': b'right\n'}, 'a.txt')
            kind = (case == 'empty', case in ('stale', 'resolved'))
            if kind not in seeds:
                seeds[kind] = base/'seed', genesis(mochi, mochid, base/'seed', source,
                                                   stale=carried if kind[1] else None)
            shutil.copytree(seeds[kind][0], store, dirs_exist_ok=True)
            env.update(seeds[kind][1])
            if case == 'resolved':
                run(store, ['workspace', 'new', 'bob', '--base', 'head'])
                run(store, ['resolve', 'L3', '--workspace', 'bob', '--intent', 'read both'])
            if case in ('file', 'tree', 'dropped'):
                for who in ('alice', 'bob'):
                    run(store, ['workspace', 'new', who, '--base', '1'])
                alice, bob = store/'ws/alice', store/'ws/bob'
                if case == 'tree':
                    (alice/'new.txt').write_bytes(b'alice\n')
                    (bob/'new.txt').write_bytes(b'bob\n')
                else:
                    (alice/'a.txt').write_bytes(b'alice\n')
                    if case == 'dropped':
                        (bob/'a.txt').unlink()
                    else:
                        (bob/'a.txt').write_bytes(b'bob\n')
                run(store, ['land', '--agent', 'alice', '--intent', 'alice side', 'alice'])
                kept = [(store/'.mochi'/n).read_bytes() for n in ('objects', 'log')]
                refused = run(store, ['land', '--agent', 'bob', '--intent', 'bob side', 'bob'], (1,))
                assert b'private proposal ' in refused[2], refused
                assert kept == [(store/'.mochi'/n).read_bytes() for n in ('objects', 'log')]
            # Save the original reference, including the cold replay, before the
            # table exists. The fixture is tiny; production is never replayed.
            expected_local = {}
            for words in (['conflicts'], ['conflicts', '--json'], ['conflicts', '--all']):
                expected_local[tuple(words)] = run(store, words, (0, 4))
            rows = json.loads(expected_local[('conflicts', '--json')][1])
            assert rows['open'] == (['L3'] if case == 'stale' else []), (case, rows)
            assert [i['id'] for i in rows['items']] == (
                ['L3'] if case in ('stale', 'resolved') else []), (case, rows)
            run(store, ['flags-table'], binary=mochid)
            # A table for a different main prefix is never interpreted as a
            # clean answer. The small reference fallback remains observable.
            flags = store/'.mochi-flags'
            valid_flags = flags.read_text()
            header, rest = valid_flags.split('\n', 1)
            fields = header.split(' ')
            fields[-1] = str(int(fields[-1])+1)
            flags.write_text(' '.join(fields)+'\n'+rest)
            same(f'{case}/stale-table', run(store, ['conflicts', '--json'], (0, 4)),
                 expected_local[('conflicts', '--json')])
            flags.write_text(valid_flags)
            immutable = {name: hashlib.sha256((store/'.mochi'/name).read_bytes()).hexdigest()
                         for name in ('objects', 'log')}
            replies, outputs = {}, {}
            for words, reference in expected_local.items():
                same(f'{case}/local/{words}', run(store, list(words), (0, 4)), reference)
            for mode in ('serve',):
                with socket.socket() as s:
                    s.bind(('127.0.0.1', 0))
                    port = s.getsockname()[1]
                logpath = base/f'{mode}.log'
                with logpath.open('wb') as log:
                    daemon = subprocess.Popen(
                        [mochid, 'serve', '--plan-pool', '1', '--port', str(port)],
                        cwd=store, env=env, stdout=log, stderr=log)
                try:
                    end = time.monotonic()+30
                    while 'ready' not in logpath.read_text():
                        assert daemon.poll() is None and time.monotonic() < end, logpath.read_text()
                        time.sleep(.02)
                    paths = ['/api/cli/raw/a.txt', '/api/cli/raw/binary.dat',
                             '/api/cli/raw/empty.txt', '/api/cli/raw/space%20%CE%BB.txt',
                             '/api/cli/raw/missing', '/api/cli/log/0',
                             '/api/cli/log/1', '/api/cli/log/999']
                    started = time.monotonic()
                    replies[mode] = {path: raw(port, path) for path in paths}
                    seconds = time.monotonic()-started
                    batches.append(dict(case=case, mode=mode, seconds=seconds))
                    # Eight completed replies exhaust six workers with the old
                    # sleeping timer, reproducibly delaying one by 30 seconds.
                    if seconds >= 10:
                        regressions.append(f'{case}/{mode}/timer-workers/{seconds:.3f}s')
                    for path in paths[-3:]:
                        assert replies[mode][path].startswith(b'HTTP/1.1 200 '), (mode, path, replies[mode][path])
                    if case != 'empty':
                        same(f'{case}/{mode}/exact-binary',
                             replies[mode]['/api/cli/raw/binary.dat'].split(b'\r\n\r\n', 1)[1],
                             (source/'binary.dat').read_bytes())
                    # Exercise the real client's fast endpoint selection as well
                    # as complete HTTP replies; no forge fallback can hide 404s.
                    url = f'http://127.0.0.1:{port}'
                    commands = [['log', '-n', '0'], ['log', '-n', '1'], ['log', '-n', '999'],
                                ['show', 'binary.dat'], ['conflicts'],
                                ['conflicts', '--all'], ['conflicts', '--json']]
                    outputs[mode] = {tuple(w): run(base, [*w, '--remote', url], (0, 1, 4))
                                     for w in commands}
                    for path, response in replies[mode].items():
                        if b'unknown route' in response or response.startswith(b'HTTP/1.1 503'):
                            regressions.append(f'{case}/{mode}/{path}')
                finally:
                    daemon.terminate()
                    try:
                        daemon.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        daemon.kill()
                        daemon.wait()
            for words, reference in expected_local.items():
                same(f'{case}/remote/{words}', outputs['serve'][words], reference)
            for name, digest in immutable.items():
                same(f'{case}/immutable/{name}',
                     hashlib.sha256((store/'.mochi'/name).read_bytes()).hexdigest(), digest)
        result = dict(checks=checks, mismatches=len(mismatches), failures=mismatches,
                      route_refusals=regressions, read_batches=batches)
        print(json.dumps(result, indent=2))
        assert not mismatches and not regressions, result
    finally:
        if temporary:
            temporary.cleanup()


if __name__ == '__main__':
    main()
