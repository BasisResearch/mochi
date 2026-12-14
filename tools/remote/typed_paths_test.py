#!/usr/bin/env python3
"""Compare full typed-path coverage and deletion fallback in both daemon modes."""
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
    with tempfile.TemporaryDirectory(prefix='mochi-typed-paths-') as temporary:
        root = Path(temporary)
        source, seed = root / 'source', root / 'seed'
        source.mkdir()
        seed.mkdir()
        (source / 'a.txt').write_text('initial\n')
        (source / 'lean-toolchain').write_text('leanprover/lean4:v4.34.1\n')
        (source / 'coord/tasks').mkdir(parents=True)
        board = Path('coord/tasks/fixture.json')
        (source / board).write_text('[{"id":"fixture","state":"open","detail":"initial"}]\n')
        for words in (['init'], ['snapshot', '--agent', 'setup', str(source)]):
            r = subprocess.run([str(mochi), *words], cwd=seed, env=env, capture_output=True, timeout=30)
            assert r.returncode == 0, r.stderr
        arms = []
        for mode, flags in (('loaded', ['--no-mapped']), ('mapped', ['--footprint'])):
            arm = root / mode
            arm.mkdir()
            store, client = arm / 'store', arm / 'client'
            shutil.copytree(seed, store)
            client.mkdir()
            with socket.socket() as reserve:
                reserve.bind(('127.0.0.1', 0))
                port = reserve.getsockname()[1]
            url = f'http://127.0.0.1:{port}'
            with (arm / 'daemon.log').open('w') as log:
                daemon = subprocess.Popen([str(mochid), 'serve', '--hot', '--plan-pool', '1',
                                           '--port', str(port), *flags], cwd=store, env=env,
                                          stdout=log, stderr=log)
                try:
                    for _ in range(300):
                        assert daemon.poll() is None, (arm / 'daemon.log').read_text()
                        if 'ready on' in (arm / 'daemon.log').read_text():
                            break
                        time.sleep(.1)
                    else:
                        raise AssertionError('daemon boot timeout')
                    transcript = []

                    def cli(*words, success=False):
                        r = subprocess.run([str(mochi), *words, '--remote', url], cwd=client,
                                           env=env, capture_output=True, timeout=60)
                        transcript.append((r.returncode, r.stdout, r.stderr))
                        if success:
                            assert r.returncode == 0, (words, r.stdout, r.stderr)

                    cli('workspace', 'new', 'full', '--base', 'head', success=True)
                    full = client / 'ws/full'
                    (full / 'a.txt').write_text('complete workspace\n')
                    (full / board).write_text('[{"id":"fixture","state":"active","detail":"updated"}]\n')
                    cli('land', '--agent', 'typed-full', '--intent', 'complete typed paths', 'full', success=True)
                    cli('workspace', 'status', 'full', success=True)
                    cli('workspace', 'new', 'deleted', '--base', 'head', success=True)
                    deleted = client / 'ws/deleted'
                    (deleted / 'lean-toolchain').unlink()
                    (deleted / 'a.txt').write_text('typed path removed\n')
                    cli('land', '--agent', 'typed-deleted', '--intent', 'delete typed path', 'deleted', success=True)
                    cli('workspace', 'status', 'deleted', success=True)
                    cli('workspace', 'new', 'historical', '--base', '1', success=True)
                    (client / 'ws/historical/a.txt').write_text('historical base\n')
                    cli('land', '--agent', 'typed-history', '--intent', 'historical typed paths', 'historical')
                    arms.append((store, client, transcript))
                finally:
                    daemon.terminate()
                    daemon.wait(timeout=10)
        checks = 0
        a, b = arms
        for x, y in zip(a[2], b[2], strict=True):
            checks += 1
            assert x == y, (x, y)
        for name in ('objects', 'log'):
            checks += 1
            assert (a[0] / '.mochi' / name).read_bytes() == (b[0] / '.mochi' / name).read_bytes(), name
        for ws in ('full', 'deleted', 'historical'):
            x, y = [arm[1] / 'ws' / ws for arm in arms]
            names = {p.relative_to(x) for p in x.rglob('*') if p.is_file()}
            names |= {p.relative_to(y) for p in y.rglob('*') if p.is_file()}
            for name in sorted(names):
                if '.mochi' in name.parts and name not in (Path('.mochi/base'), Path('.mochi/reads')):
                    continue
                checks += 1
                assert (x / name).read_bytes() == (y / name).read_bytes(), (ws, name)
        print(json.dumps({'checks': checks, 'mismatches': 0, 'cases':
                          ['complete typed workspace', 'typed path deletion', 'historical base']}))


if __name__ == '__main__':
    main()
