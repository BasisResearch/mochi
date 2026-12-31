#!/usr/bin/env python3
"""Two workspaces make the same edits on one base (C31-R-identical-sides-conflict).

The first lands. The second is refused and kept as a private proposal: main keeps the agreed
bytes and the executable bit, holds one copy of the new file, and lists nothing open. From a
base older than main, deleting an agreed line or a settled file is refused too, never lost in
silence, while an edit made on current main lands and really removes the line.
Checked on a local store and through the server.
Usage: identical_sides_test.py --mochi PATH --mochid PATH
"""
import argparse, json, os, signal, socket, subprocess, sys, tempfile, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis

SAME = 'one\nagreed\nthree\n'
TOOL = '#!/bin/sh\necho agreed\n'


def check(name, mochi, env, store, cwd, where):
    def run(*args, code=0):
        r = subprocess.run([mochi, *args, *where], cwd=cwd, env=env, text=True, timeout=60,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert r.returncode == code, (name, args, r.returncode, r.stdout[-600:])
        return r.stdout

    def new(ws, base):
        run('workspace', 'new', ws, '--base', str(base))
        return cwd / 'ws' / ws

    def durable():
        return [(store / '.mochi' / f).read_bytes() for f in ('objects', 'log')]

    def refused(ws):
        before = durable()
        out = run('land', '--agent', ws, '--intent', ws, ws, code=1)
        assert 'private proposal ' in out and before == durable(), (name, ws, out)
        return out.split('private proposal ', 1)[1].split()[0]

    def main_holds(files):
        see = new(f'see{len(list((cwd / "ws").iterdir()))}', 'head')
        for path, (data, mode) in files.items():
            assert (see / path).read_text() == data, (name, path)
            assert bool((see / path).stat().st_mode & 0o111) == mode, (name, path)
        assert not (see / '.mochi/conflicts').exists() and not list(see.glob('new.txt~*')), name
        assert json.loads(run('conflicts', '--json'))['items'] == [], name
        return see

    agreed = {'same.txt': (SAME, False), 'run.sh': (TOOL, True), 'new.txt': (SAME, False)}
    left, right, late, removed = (new(ws, 1) for ws in ('left', 'right', 'late', 'removed'))
    for d in (left, right):
        (d / 'same.txt').write_text(SAME)
        (d / 'new.txt').write_text(SAME)
        (d / 'run.sh').write_text(TOOL)
        (d / 'run.sh').chmod(0o755)
    run('land', '--agent', 'left', '--intent', 'left', 'left')
    key = refused('right')
    for path, (data, _) in agreed.items():
        r = subprocess.run([mochi, 'proposal', 'file', key, path], cwd=cwd, env=env, capture_output=True, text=True)
        assert r.returncode == 0 and r.stdout == data, (name, path, r)
        assert (right / path).read_text() == data, (name, 'the refused edit changed locally', path)
    main_holds(agreed)
    (late / 'same.txt').write_text('one\nthree\n')
    (removed / 'run.sh').unlink()
    refused('late')
    refused('removed')
    assert (late / 'same.txt').read_text() == 'one\nthree\n' and not (removed / 'run.sh').exists()
    now = main_holds(agreed)
    (now / 'same.txt').write_text('one\nthree\n')
    (now / 'run.sh').unlink()
    run('land', '--agent', 'now', '--intent', 'delete both', now.name)
    after = main_holds({'same.txt': ('one\nthree\n', False), 'new.txt': (SAME, False)})
    assert not (after / 'run.sh').exists(), name
    print('ok', name, flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    a = ap.parse_args()
    env = {k: v for k, v in os.environ.items() if not k.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(MOCHI_DISK_FLOOR='0', MOCHI_TELEMETRY='0', MOCHI_AUTO_UPGRADE='0')
    for served in (False, True):
        with tempfile.TemporaryDirectory(prefix='identical-sides-') as tmp:
            root = Path(tmp)
            src, store, client, log = (root / n for n in ('src', 'store', 'client', 'log'))
            src.mkdir()
            client.mkdir()
            (src / 'same.txt').write_text('one\ntwo\nthree\n')
            (src / 'run.sh').write_text('#!/bin/sh\necho two\n')
            (src / 'run.sh').chmod(0o755)
            env.update(genesis(a.mochi, a.mochid, store, src))
            if not served:
                check('local', a.mochi, env, store, store, [])
                continue
            with socket.socket() as s:
                s.bind(('127.0.0.1', 0))
                port = s.getsockname()[1]
            with log.open('w') as out:
                daemon = subprocess.Popen([a.mochid, 'serve', '--port', str(port)], cwd=store,
                                          env=env, stdout=out, stderr=out, start_new_session=True)
            try:
                deadline = time.monotonic() + 60
                while 'ready on' not in log.read_text():
                    assert daemon.poll() is None and time.monotonic() < deadline, log.read_text()[-500:]
                    time.sleep(0.05)
                check('served', a.mochi, env, store, client, ['--remote', f'http://127.0.0.1:{port}'])
            finally:
                os.killpg(daemon.pid, signal.SIGKILL)
                daemon.wait()
    print('PASS: identical edits land once, and a later deletion lands or is refused, never lost')


main()
