"""Historical flat rows survive publication, restart, offline append and damage."""
from contextlib import contextmanager
import os
from pathlib import Path
import socket
import shutil
import subprocess
import tempfile
import time
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis, commit_file

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / 'spec/.lake/build/bin'
ENV = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G')
for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHID_FOOTPRINT', 'MOCHI_AUTO_UPGRADE'):
    ENV.pop(key, None)


def cli(cwd, *words):
    p = subprocess.run([str(BIN / 'mochi'), *words], cwd=cwd, env=ENV,
                       capture_output=True, timeout=90)
    assert p.returncode == 0, (words, p.returncode, p.stdout, p.stderr)
    return p.stdout


@contextmanager
def serving(store, log):
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        port = s.getsockname()[1]
    with log.open('wb') as stream:
        p = subprocess.Popen([str(BIN / 'mochid'), 'serve', 
                              '--plan-pool', '1', '--port', str(port)],
                             cwd=store, env=ENV, stdout=stream, stderr=stream)
        try:
            deadline = time.monotonic() + 90
            while 'ready on' not in log.read_text():
                assert p.poll() is None and time.monotonic() < deadline, log.read_text()
                time.sleep(.02)
            yield f'http://127.0.0.1:{port}'
        finally:
            p.terminate()
            try:
                p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()


def check_batch(top, older=False):
    """Compare a folded content and mode publication with an independent cold reconstruction."""
    store, src, client, cold = [top / s for s in ('batch', 'seed', 'wsroot', 'cold')]
    for p in (store, src, client, cold):
        p.mkdir()
    for name in ('edit', 'kept', 'old', 'gone'):
        (src / name).write_text(name + '\n')
    ENV.update(genesis(BIN / 'mochi', BIN / 'mochid', store, src))
    table = Path('.mochi/footprint/flat-parent')
    with serving(store, top / 'batch.log') as url:
        cli(client, 'workspace', 'new', 'both', '--base', 'head', '--remote', url)
        w = client / 'ws/both'
        if older:
            # The first workspace must refresh after another edit.
            cli(client, 'workspace', 'new', 'other', '--base', 'head', '--remote', url)
            other = client / 'ws/other'
            (other / 'unrelated').write_text('on main only\n')
            (other / 'unrelated').chmod(0o755)
            cli(client, 'land', 'other', '--remote', url)
            (other / 'unrelated').write_text('changed on main\n')
            cli(client, 'land', '--intent', 'advance', 'other', '--remote', url)
            cli(client, 'refresh', 'both', '--remote', url)
        metadata = top / 'before-reply'
        shutil.copytree(w / '.mochi', metadata)
        (w / 'edit').write_text('replacement\n')
        (w / 'edit').chmod(0o755)
        (w / 'new').write_text('new file\n')
        (w / 'old').rename(w / 'renamed')
        (w / 'gone').unlink()
        response = cli(client, 'land', '--json', 'both', '--remote', url)
        base = int((w / '.mochi/base').read_text())
        assert len(response.splitlines()) == 1 and base == (4 if older else 2), response
        assert f'flat prefix publication: base=some {base} saved=true' in (top / 'batch.log').read_text()
        submitted_modes = (w / '.mochi/modes').read_bytes()
        assert submitted_modes != (metadata / 'modes').read_bytes()
        published = (store / table).read_bytes()
        durable = [store / '.mochi' / name for name in ('objects', 'log')]
        contents = [p.read_bytes() for p in durable]
    (cold / '.mochi').mkdir()
    for name in ('objects', 'log'):
        shutil.copyfile(store / '.mochi' / name, cold / '.mochi' / name)
    with serving(cold, top / 'rebuilt.log'):
        assert 'boot cache flat prefix: rebuilt:' in (top / 'rebuilt.log').read_text()
        assert (cold / table).read_bytes() == published
    with serving(store, top / 'warm.log') as url:
        assert 'boot cache flat prefix: reused;' in (top / 'warm.log').read_text()
        # Model loss of the entire client reply, including the saved mode basis.
        shutil.rmtree(w / '.mochi')
        shutil.copytree(metadata, w / '.mochi')
        retry = cli(client, 'land', '--json', 'both', '--remote', url)
        assert retry.splitlines()[0] == response.splitlines()[0], (response, retry)
        assert int((w / '.mochi/base').read_text()) == base
        assert (w / '.mochi/modes').read_bytes() == submitted_modes
        assert [p.read_bytes() for p in durable] == contents
        cli(client, 'workspace', 'new', 'check', '--base', 'head', '--remote', url)
        view = client / 'ws/check'
        assert int((view / '.mochi/base').read_text()) == base
        expected = {'edit', 'kept', 'new', 'renamed', 'spec'}
        if older:
            expected.add('unrelated')
            assert (view / 'unrelated').read_bytes() == b'changed on main\n'
            assert (view / 'unrelated').stat().st_mode & 0o111
        assert {f.name for f in view.iterdir() if f.name != '.mochi'} == expected
        for name in ('edit', 'new', 'kept', 'renamed'):
            assert (view / name).read_bytes() == (w / name).read_bytes()
            assert (view / name).stat().st_mode & 0o111 == (w / name).stat().st_mode & 0o111


def main():
    checks = 0
    with tempfile.TemporaryDirectory(prefix='mochi-flat-publication-') as tmp:
        top = Path(tmp)
        for older in (False, True):
            case = top / ('fork' if older else 'chain')
            case.mkdir()
            check_batch(case, older)
            checks += 1
        store, src, client = [top / s for s in ('store', 'src', 'client')]
        for p in (store, src, client):
            p.mkdir()
        (src / 'f').write_text('initial\n')
        ENV.update(genesis(BIN / 'mochi', BIN / 'mochid', store, src))
        fp = store / '.mochi/footprint'
        stamp, payload = [fp / s for s in ('flat-parent-stamp-v2', 'flat-parent')]
        log = top / 'cold.log'
        with serving(store, log) as url:
            assert 'boot cache flat prefix: rebuilt:' in log.read_text()
            old = stamp.read_bytes()
            cli(client, 'workspace', 'new', 'edit', '--base', 'head', '--remote', url)
            (client / 'ws/edit/f').write_text('acknowledged edit\n')
            cli(client, 'land', 'edit', '--remote', url)
            assert stamp.read_bytes() != old, 'landing did not advance persisted prefix'
            assert 'flat prefix publication:' in log.read_text()
            checks += 1
        inodes = [p.stat().st_ino for p in (stamp, payload)]
        with serving(store, top / 'restart.log') as url:
            assert 'boot cache flat prefix: reused;' in (top / 'restart.log').read_text()
            assert [p.stat().st_ino for p in (stamp, payload)] == inodes
            assert cli(client, 'show', 'f', '--remote', url) == b'acknowledged edit\n'
            checks += 1
        # A genuine append while the daemon is stopped. Its older historical
        # rows remain valid, and only the child's changed file needs advancing.
        (src / 'f').write_text('offline tail\n')
        prefix = [p.read_bytes() for p in (stamp, payload)]
        commit_file(BIN / 'mochi', store, ENV, 'f', (src / 'f').read_bytes())
        for p, data in zip((stamp, payload), prefix):
            p.write_bytes(data)
        with serving(store, top / 'append.log') as url:
            assert 'boot cache flat prefix: advanced;' in (top / 'append.log').read_text()
            assert cli(client, 'show', 'f', '--remote', url) == b'offline tail\n'
            checks += 1
        good = {p.name: p.read_bytes() for p in (stamp, payload)}
        # Every damaged proposal falls back; a stale old pair is also rejected
        # or advanced rather than passed off as the current base.
        cases = ('payload-bit', 'payload-missing', 'stamp-short', 'stamp-tail', 'stamp-missing')
        for case in cases:
            for name, data in good.items():
                (fp / name).write_bytes(data)
            if case == 'payload-bit':
                data = bytearray(payload.read_bytes())
                data[len(data)//2] ^= 1
                payload.write_bytes(data)
            elif case == 'payload-missing':
                payload.unlink()
            elif case == 'stamp-short':
                stamp.write_bytes(stamp.read_bytes()[:-1])
            elif case == 'stamp-tail':
                stamp.write_bytes(stamp.read_bytes() + b'bad tail')
            else:
                stamp.unlink()
            log = top / (case + '.log')
            with serving(store, log) as url:
                assert 'boot cache flat prefix: rebuilt:' in log.read_text(), log.read_text()
                assert cli(client, 'show', 'f', '--remote', url) == b'offline tail\n'
                checks += 1
    print(f'flat publication/restart/append/damage cases {checks}; mismatches 0')


if __name__ == '__main__':
    main()
