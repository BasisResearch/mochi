"""Compare checked mapped boot checkouts with the loaded local reference."""
import os
import sys
from pathlib import Path
import shutil
import signal
import socket
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / 'spec/.lake/build/bin'


sys.path.insert(0, str(ROOT / "tools"))
from fuzz.checked_genesis import genesis, commit_file


def command(store, *args, allowed=(0,)):
    p = subprocess.run([str(BIN / 'mochi'), *args], cwd=store, env=env,
                       capture_output=True, text=True)
    assert p.returncode in allowed, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout


def contents(workspace):
    return {str(p.relative_to(workspace)): p.read_bytes()
            for p in workspace.rglob('*')
            if p.is_file() and '.mochi' not in p.relative_to(workspace).parts}


with tempfile.TemporaryDirectory(prefix='mochi-flat-boot-') as tmp:
    top = Path(tmp)
    local, mapped, client, src = [top / n for n in ['local', 'mapped', 'client', 'src']]
    for p in [local, mapped, client, src]:
        p.mkdir()
    (src / 'a.txt').write_text('original a\n')
    (src / 'b.txt').write_text('original b\n')
    env = dict(os.environ, **genesis(BIN/'mochi', BIN/'mochid', local, src))
    for name in ['left', 'right']:
        command(local, 'workspace', 'new', name, '--base', '1')
    (local / 'ws/left/a.txt').write_text('left branch\n')
    (local / 'ws/right/b.txt').write_text('right branch\n')
    command(local, 'land', 'left')
    command(local, 'land', 'right', allowed=(1,))
    command(local, 'refresh', 'right')
    command(local, 'land', 'right')
    shutil.copytree(local / '.mochi', mapped / '.mochi')
    checked = 0
    for label in ['cold', 'warm', 'delta']:
        bases = ['1', '2', '3', 'head']
        if label == 'delta':
            (src / 'a.txt').write_text('after restart\n')
            commit_file(BIN/'mochi', local, env, 'a.txt', (src/'a.txt').read_bytes())
            for name in ['objects', 'log']:
                shutil.copyfile(local / '.mochi' / name, mapped / '.mochi' / name)
            bases.insert(3, '4')
        expected = {}
        for base in bases:
            name = f'reference-{label}-{base}'
            command(local, 'workspace', 'new', name, '--base', base)
            expected[base] = contents(local / 'ws' / name)
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            port = s.getsockname()[1]
        url = f'http://127.0.0.1:{port}'
        log = top / f'{label}.log'
        with log.open('wb') as stream:
            daemon = subprocess.Popen(
                [str(BIN / 'mochid'), 'serve', 
                 '--plan-pool', '2', '--port', str(port)],
                cwd=mapped, env=env, stdout=stream, stderr=stream, start_new_session=True)
            try:
                deadline = time.monotonic() + 60
                while 'ready on' not in log.read_text():
                    assert daemon.poll() is None and time.monotonic() < deadline, log.read_text()
                    time.sleep(.03)
                assert 'ready on' in log.read_text()
                for base in bases:
                    name = f'actual-{label}-{base}'
                    command(client, 'workspace', 'new', name, '--base', base, '--remote', url)
                    assert contents(client / 'ws' / name) == expected[base], (label, base)
                    checked += 1
            finally:
                os.killpg(daemon.pid, signal.SIGTERM)
                try:
                    daemon.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(daemon.pid, signal.SIGKILL)
                    daemon.wait()
    print(f'checked cold/warm/delta checkouts {checked}; mismatches 0')
