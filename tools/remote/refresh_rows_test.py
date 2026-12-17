#!/usr/bin/env python3
"""Compare loaded/mapped refresh with absent and historical workspace agents.

A different workspace has an open stale landing: the request-local empty
projection is not an assertion that the historical flag table is empty.
"""
from pathlib import Path
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time


def main():
    repo = Path(__file__).resolve().parents[2]
    mochi, mochid = [repo / 'spec/.lake/build/bin' / n for n in ('mochi', 'mochid')]
    env = dict(os.environ, MOCHI_TYPED_RESOLVE='0', MOCHI_DISK_FLOOR='1G')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT'):
        env.pop(key, None)
    checks = 0
    daemons = []
    with tempfile.TemporaryDirectory(prefix='mochi-refresh-rows-') as temporary:
        root = Path(temporary)
        source, seed = root / 'source', root / 'seed'
        source.mkdir()
        seed.mkdir()
        (source / 'f.py').write_text('def f():\n    return 1\n')
        (source / 'r.txt').write_text('read fixture\n')
        for words in (['init'], ['snapshot', '--agent', 'setup', str(source)]):
            result = subprocess.run([str(mochi), *words], cwd=seed, env=env,
                                    capture_output=True, timeout=30)
            assert result.returncode == 0, result.stderr
        # Preserve a genuine older-prefix flags table across two offline snapshots.
        result = subprocess.run([str(mochid), 'flags-table'], cwd=seed, env=env,
                                capture_output=True, timeout=30)
        assert result.returncode == 0, result.stderr
        for content in ('first seed change\n', 'second seed change\n'):
            (source / 'seed-marker.txt').write_text(content)
            result = subprocess.run([str(mochi), 'snapshot', '--agent', 'setup', str(source)],
                                    cwd=seed, env=env, capture_output=True, timeout=30)
            assert result.returncode == 0, result.stderr
        arms = []
        try:
            for mode, flags in (('loaded', []), ('mapped', ['--footprint'])):
                arm = root / mode
                arm.mkdir()
                store, client = arm / 'store', arm / 'client'
                shutil.copytree(seed, store)
                client.mkdir()
                with socket.socket() as reserve:
                    reserve.bind(('127.0.0.1', 0))
                    port = reserve.getsockname()[1]
                url = f'http://127.0.0.1:{port}'
                logpath = arm / 'daemon.log'
                with logpath.open('wb') as log:
                    daemon = subprocess.Popen(
                        [str(mochid), 'serve', '--hot', '--plan-pool', '1',
                         '--port', str(port), *flags], cwd=store, env=env,
                        stdout=log, stderr=subprocess.STDOUT)
                daemons.append(daemon)
                for _ in range(400):
                    if 'ready on' in logpath.read_text():
                        break
                    assert daemon.poll() is None, logpath.read_text()
                    time.sleep(.05)
                else:
                    raise AssertionError(logpath.read_text())
                arms.append((store, client, url))

            def pair(words, allowed=(0,)):
                nonlocal checks
                replies = [subprocess.run([str(mochi), *words, '--remote', url],
                                          cwd=client, env=env, capture_output=True,
                                          timeout=60) for _, client, url in arms]
                a, b = replies
                assert (a.returncode, a.stdout, a.stderr) == (b.returncode, b.stdout, b.stderr), (words, a, b)
                assert a.returncode in allowed, (words, a)
                checks += 1
                return a

            for workspace in ('a', 'b', 'fresh'):
                pair(['workspace', 'new', workspace, '--base', 'head'])
            for _, client, _ in arms:
                (client / 'ws/a/f.py').write_text('def f():\n    return 2\n')
                (client / 'ws/b/r.txt').write_text('different workspace edit\n')
            pair(['land', '--agent', 'a', '--intent', 'advance main', 'a'])
            pair(['workspace', 'new', 'adjacent', '--base', 'head'])
            pair(['workspace', 'new', 'follow', '--base', 'head'])
            for _, client, _ in arms:
                (client / 'ws/follow/f.py').write_text('def f():\n    return 3\n')
            pair(['land', '--agent', 'follow', '--intent', 'linear parent fixture', 'follow'])
            pair(['refresh', 'adjacent'])
            pair(['land', '--agent', 'b', '--intent', 'stale read', '--read', 'f.py', 'b'], (0, 3))
            conflicts = pair(['conflicts', '--json'], (0, 4))
            items = json.loads(conflicts.stdout)['items']
            assert any(it.get('kind') == 'landing' and it.get('workspace') == 'b' and it.get('open') for it in items), items
            cached = (arms[1][0] / '.mochi-flags').read_text().splitlines()
            history = json.loads(pair(['log', '--json']).stdout)['changes']
            landed = [change for change in history if change['landed']]
            assert int(cached[0].split()[4]) == len(landed), cached[0]
            stale_ids = {it['id'][1:] for it in items
                         if it.get('kind') == 'landing' and it.get('workspace') == 'b'
                         and it.get('open')}
            assert stale_ids & {row.split()[0] for row in cached[1:]}, cached
            checks += 2
            pair(['refresh', 'fresh'])
            pair(['refresh', 'b'])
            pair(['workspace', 'status', 'b'])
            left, right = [client / 'ws' for _, client, _ in arms]
            for workspace in ('a', 'b', 'fresh', 'adjacent', 'follow'):
                def files(base):
                    return {str(p.relative_to(base)): p.read_bytes() for p in base.rglob('*')
                            if p.is_file() and '.mochi' not in p.relative_to(base).parts}
                a, b = files(left / workspace), files(right / workspace)
                assert a == b, workspace
                checks += len(a)
                for name in ('base', 'reads'):
                    assert (left / workspace / '.mochi' / name).read_bytes() == (right / workspace / '.mochi' / name).read_bytes()
                    checks += 1
            for name in ('objects', 'log'):
                assert (arms[0][0] / '.mochi' / name).read_bytes() == (arms[1][0] / '.mochi' / name).read_bytes()
                checks += 1
        finally:
            for daemon in daemons:
                daemon.terminate()
            for daemon in daemons:
                try:
                    daemon.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    daemon.kill()
                    daemon.wait()
    print('checks', checks, 'mismatches 0')


if __name__ == '__main__':
    main()
