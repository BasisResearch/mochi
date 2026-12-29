#!/usr/bin/env python3
"""A landing never joins main's heads.

2233 was one landing's `+x` bits on two new scripts, recorded as a second change whose parents
were all four of main's heads, one of them red. That published a join nobody had checked.
Here main has two heads of a pinned tree (so a join needs a checked receipt, and
`workspace new --base head` is refused), and each landing comes from `--base N`:
  1. a new executable file;
  2. `chmod +x` on a file the base has;
  3. a new executable file from a base that is not a head any more.
After each, every change the landing made has exactly one parent, the other head is still a
head, and the executable bit is on the landing's own head.
Then the same workspace lands again, a plain edit and another mode: each landing continues
the last change of the one before it, so a landing's own mode change never forks main. That is
checked on both serving paths and on a local store.
Usage: land_one_parent_test.py --mochi PATH --mochid PATH
"""
import argparse, json, os, signal, socket, subprocess, sys, tempfile, time, urllib.request
from pathlib import Path


def twice(name, run, bad, ws, changes, where=()):
    """Two more landings from the workspace that just landed: each starts at the newest change."""
    for step, edit in (('plain', lambda: (ws / 'd.txt').write_text(f'{name} again\n')),
                       ('mode', lambda: ((ws / 'd.txt').write_text(f'{name} more\n'), (ws / 'd.txt').chmod(0o755)))):
        before = changes()
        base = (ws / '.mochi/base').read_text().strip()
        if base != str(max(before)):
            bad.append(f'{name}: the workspace is on {base}, its landing ended at {max(before)}')
        edit()
        run('land', '--agent', name, '--intent', f'{name} {step}', ws.name, *where, ok=(0, 3))
        after = changes()
        new = {i: after[i] for i in after if i not in before}
        if not new or after[min(new)] != [max(before)]:
            bad.append(f'{name}: the next landing ({step}) made {new}, not on {max(before)}')
        print(f'{name} again, {step}: made {new}')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    a = ap.parse_args()
    env = {k: v for k, v in os.environ.items() if k not in ('MOCHI_REMOTE', 'MOCHI_TOKEN')}
    env.update(MOCHI_DISK_FLOOR='0', MOCHI_TELEMETRY='0')
    bad = []
    for flags in (['--footprint'], ['--no-mapped']):
        served(a, env, bad, flags)
    local(a, env, bad)
    if bad:
        for b in bad:
            print('REPRODUCED:', b)
        sys.exit(1)
    print('PASS: a landing never joins heads or forks main, and its file modes land with it')


def local(a, env, bad):
    with tempfile.TemporaryDirectory(prefix='land-one-parent-local-') as tmp:
        store, src = Path(tmp) / 'store', Path(tmp) / 'src'
        store.mkdir(); src.mkdir()
        for n in 'ad':
            (src / f'{n}.txt').write_text(f'{n} one\n')

        def run(*args, ok=(0,)):
            r = subprocess.run([a.mochi, *args], cwd=store, env=env, text=True, timeout=60,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if r.returncode not in ok:
                print(f'setup: mochi {" ".join(args)} exits {r.returncode}: {r.stdout.strip()[-500:]}')
                sys.exit(2)
            return r.stdout

        def changes():
            return {c['id']: c['deps'] for c in json.loads(run('log', '--json'))['changes']}

        run('init')
        run('snapshot', '--agent', 'seed', str(src))
        run('workspace', 'new', 'local', '--base', '1')
        ws = store / 'ws/local'
        (ws / 'a.txt').chmod(0o755)
        run('land', '--agent', 'local', '--intent', 'first', 'local', ok=(0, 3))
        twice('local', run, bad, ws, changes)


def served(a, env, bad, flags):
    with tempfile.TemporaryDirectory(prefix='land-one-parent-') as tmp:
        root = Path(tmp)
        store, client, src = root / 'store', root / 'client', root / 'src'
        for d in (store, client, src / 'spec'):
            d.mkdir(parents=True)
        (src / 'spec/pinned').write_text('# pinned\n')
        for n in 'abcd':
            (src / f'{n}.txt').write_text(f'{n} one\n{n} two\n')

        def run(*args, cwd=client, ok=(0,)):
            r = subprocess.run([a.mochi, *args], cwd=cwd, env=env, text=True, timeout=60,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if ok is not None and r.returncode not in ok:
                print(f'setup: mochi {" ".join(args)} exits {r.returncode}: {r.stdout.strip()[-500:]}')
                sys.exit(2)
            return r

        run('init', cwd=store)
        run('snapshot', '--agent', 'seed', str(src), cwd=store)
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            port = s.getsockname()[1]
        url = f'http://127.0.0.1:{port}'
        log = (root / 'log').open('w')
        daemon = subprocess.Popen([a.mochid, 'serve', '--hot', *flags, '--port', str(port)],
                                  cwd=store, env=env, stdout=log, stderr=log, start_new_session=True)
        try:
            for _ in range(600):
                if 'ready on' in (root / 'log').read_text():
                    break
                time.sleep(0.1)
            else:
                print('setup: the daemon never became ready:', (root / 'log').read_text()[-500:])
                sys.exit(2)

            def changes():
                with urllib.request.urlopen(f'{url}/api/forge/changes?limit=100', timeout=30) as r:
                    return {c['id']: c['deps'] for c in json.load(r)['changes']}

            def heads(cs):
                used = {d for ds in cs.values() for d in ds}
                return sorted(i for i in cs if i not in used)

            def land(ws, edit, base='1'):
                run('workspace', 'new', ws, '--base', base, '--remote', url)
                edit(client / 'ws' / ws)
                before = changes()
                run('land', '--agent', ws, '--intent', ws, ws, '--remote', url, ok=(0, 3))
                after = changes()
                return before, {i: after[i] for i in after if i not in before}, after

            def script(d):
                (d / 'run.sh').write_text('#!/bin/sh\necho hi\n')
                (d / 'run.sh').chmod(0o755)

            land('left', lambda d: (d / 'a.txt').write_text('left\n'))
            land('right', lambda d: (d / 'b.txt').write_text('right\n'))
            if len(heads(changes())) != 2:
                print('setup: main does not have two heads', changes())
                sys.exit(2)
            r = run('workspace', 'new', 'joined', '--base', 'head', '--remote', url, ok=None)
            if r.returncode == 0:
                print('setup: an unchecked join was not refused, so this tree is not gated')
                sys.exit(2)

            def check(name, path, before, new, after):
                many = {i: ds for i, ds in new.items() if len(ds) != 1}
                if not new:
                    bad.append(f'{name}: the landing made no change')
                    return
                if many:
                    bad.append(f'{name}: the landing published a join: {many}')
                gone = [h for h in heads(before) if h not in heads(after)]
                parents = {d for ds in new.values() for d in ds}
                if len(gone) > 1:
                    bad.append(f'{name}: the landing closed heads {gone}')
                tip = max(new)
                run('workspace', 'new', f'see-{name}', '--base', str(tip), '--remote', url)
                if not os.access(client / 'ws' / f'see-{name}' / path, os.X_OK):
                    bad.append(f'{name}: {path} is not executable at change {tip}')
                print(f'{name}: made {new}; heads {heads(before)} -> {heads(after)}')

            check('newfile', 'run.sh', *land('newfile', script))
            check('chmod', 'c.txt', *land('chmod', lambda d: (d / 'c.txt').chmod(0o755), '2'))
            def other(d):
                (d / 'tool.sh').write_text('#!/bin/sh\necho tool\n')
                (d / 'tool.sh').chmod(0o755)
            check('oldbase', 'tool.sh', *land('oldbase', other, '2'))
            twice('oldbase', run, bad, client / 'ws/oldbase', changes, ('--remote', url))
        finally:
            os.killpg(daemon.pid, signal.SIGKILL)
            daemon.wait()


main()
