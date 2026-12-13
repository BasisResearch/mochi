#!/usr/bin/env python3
"""Check real daemon startup selection, automatic tables and loaded-equivalent writes."""
import json
import os
from pathlib import Path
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
    cases = [
        ('default', None, [], False),
        ('environment-on', '1', [], True),
        ('environment-off', '0', [], False),
        ('legacy-flag', None, ['--footprint'], True),
        ('flag-over-environment', '0', ['--footprint'], True),
        ('escape', None, ['--no-mapped'], False),
        ('escape-over-environment', '1', ['--no-mapped'], False),
        ('escape-first', '1', ['--no-mapped', '--footprint'], False),
        ('escape-last', '1', ['--footprint', '--no-mapped'], False),
        ('other-environment', 'other', [], False),
    ]
    results = []
    with tempfile.TemporaryDirectory(prefix='mochid-default-') as temporary:
        root = Path(temporary)
        source, seed = root / 'source', root / 'seed'
        source.mkdir()
        seed.mkdir()
        (source / 'README').write_text('mapped default fixture\n')

        def cli(cwd, words, run_env=env):
            return subprocess.run([str(mochi), *words], cwd=cwd, env=run_env,
                                  capture_output=True, timeout=60)

        for words in (['init'], ['snapshot', '--agent', 'setup', str(source)]):
            result = cli(seed, words)
            assert result.returncode == 0, result.stderr
        for name, value, flags, mapped in cases:
            case = root / name
            case.mkdir()
            store, local, client = [case / n for n in ('store', 'local', 'client')]
            shutil.copytree(seed, store)
            shutil.copytree(seed, local)
            client.mkdir()
            run_env = dict(env)
            if value is not None:
                run_env['MOCHID_FOOTPRINT'] = value
            with socket.socket() as reserve:
                reserve.bind(('127.0.0.1', 0))
                port = reserve.getsockname()[1]
            url = f'http://127.0.0.1:{port}'
            logpath = case / 'daemon.log'
            with logpath.open('wb') as log:
                daemon = subprocess.Popen(
                    [str(mochid), 'serve', '--hot', '--plan-pool', '1',
                     '--port', str(port), *flags], cwd=store, env=run_env,
                    stdout=log, stderr=subprocess.STDOUT)
                try:
                    for _ in range(400):
                        ready = logpath.read_text()
                        if 'ready on' in ready:
                            break
                        assert daemon.poll() is None, ready
                        time.sleep(.05)
                    else:
                        raise AssertionError('daemon not ready: ' + ready)
                    assert ('(footprint;' in ready) == mapped, (name, ready)
                    tables = store / '.mochi/footprint'
                    for table in ('index', 'kc', 'kb', 'wi', 'wc', 'text-index'):
                        assert (tables / table).exists() == mapped, (name, table)
                    checks = 0
                    for words in (['workspace', 'new', 'w', '--base', 'head'],
                                  ['workspace', 'status', 'w'],
                                  ['land', '--agent', 'default-test', '--intent', 'same write', 'w'],
                                  ['workspace', 'status', 'w']):
                        if words[0] == 'land':
                            for base in (local, client):
                                with (base / 'ws/w/README').open('a') as f:
                                    f.write('same edit\n')
                        a = cli(local, words)
                        b = cli(client, [*words, '--remote', url], run_env)
                        assert a.returncode == b.returncode == 0, (name, words, a, b)
                        assert (a.stdout, a.stderr) == (b.stdout, b.stderr), (name, words, a, b)
                        checks += 1
                    for table in ('objects', 'log'):
                        assert (local / '.mochi' / table).read_bytes() == (store / '.mochi' / table).read_bytes(), (name, table)
                        checks += 1
                    assert (local / 'ws/w/README').read_bytes() == (client / 'ws/w/README').read_bytes()
                    results.append(dict(case=name, mapped=mapped, checks=checks + 1, mismatches=0))
                finally:
                    daemon.terminate()
                    try:
                        daemon.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        daemon.kill()
                        daemon.wait()
    print(json.dumps(results, indent=2))
    print('checks', sum(r['checks'] for r in results), 'mismatches 0')


if __name__ == '__main__':
    main()
