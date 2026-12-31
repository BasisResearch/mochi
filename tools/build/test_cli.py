"""Exercise the compiled CLI and all four workspace callbacks on a private store."""
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import sys
import tempfile
import threading
from store import Layer, server

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis


def check(binary, pin):
    with tempfile.TemporaryDirectory() as d:
        home = Path(d).resolve()
        tools = Path(__file__).resolve().parent
        token = secrets.token_hex(32)
        layer = Layer(home/'shared', 1 << 27)
        log = []
        request = layer.request

        def record(op, arg, body=b''):
            log.append(op)
            return request(op, arg, body)

        layer.request = record
        srv = server(layer, token, 0)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        profile = home/'profile.json'
        for name in ('driver', 'store'):
            shutil.copyfile(tools/(name+'.py'), home/(name+'.py'))
        shutil.copyfile(tools/'fixture.py', home/'scheduler.py')
        (home/'token').write_text(token)
        profile.write_text(json.dumps(dict(url=f'http://127.0.0.1:{srv.server_port}',
                                           token=str(home/'token'), cache=str(home/'cache'),
                                           budget=1 << 27)))
        env = dict(os.environ, MOCHI_BUILD_PROFILE=str(profile),
                   MOCHI_CACHE=str(home/'cas'))
        root = home/'test'
        src = home/'src'
        src.mkdir()
        (src/'lean-toolchain').write_text(pin+'\n')
        (src/'lakefile.toml').write_text('name = "trial"\ndefaultTargets = ["Trial"]\n'
                                        '[[lean_lib]]\nname = "Trial"\n')
        (src/'Trial.lean').write_text('def value := 1\n')
        (src/'lake-manifest.json').write_text(json.dumps(dict(
            version='1.2.0', packagesDir='.lake/packages', packages=[], name='trial',
            lakeDir='.lake', fixedToolchain=False)))

        def run(*args, where=root, expected=None):
            log.clear()
            result = subprocess.run([binary, *args], env=env, cwd=where, text=True,
                                    capture_output=True, timeout=180)
            assert result.returncode == 0, (args, result.stdout, result.stderr)
            if expected:
                assert expected in log, (args, log, result.stderr)
            print(args, log)
            return result

        try:
            env.update(genesis(binary, Path(binary).with_name('mochid'), root, src))
            run('workspace', 'new', 'one', '--base', '1', expected='index')
            one = root/'ws/one'
            run('build', where=one, expected='publish')
            run('workspace', 'new', 'two', '--base', '1', expected='pin')
            two = root/'ws/two'
            warm = run('build', where=two, expected='pin')
            assert '1 restored' in warm.stderr
            (one/'Note.txt').write_text('edit\n')
            run('land', '--agent', 'test', '--intent', 'test', 'one', expected='pin')
            run('refresh', 'two', expected='pin')
            run('workspace', 'rm', 'two', expected='release')
            old = subprocess.run([binary, 'build-cache', 'get'], env=env, cwd=one,
                                 capture_output=True, text=True)
            assert old.returncode and 'mochi build' in old.stderr
        finally:
            srv.shutdown()
            srv.server_close()


if __name__ == '__main__':
    check(str(Path(sys.argv[1]).resolve()), sys.argv[2])
