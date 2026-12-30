#!/usr/bin/env python3
"""Only the current parent can publish. Each mode travels with its content."""
import argparse, json, os, signal, socket, subprocess, sys, tempfile, time, urllib.request
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]


def project(src):
    spec = src/'spec'
    (spec/'Mochi').mkdir()
    (spec/'Mochi/Basic.lean').write_text('theorem first : True := by trivial\n')
    (spec/'Mochi.lean').write_text('import Mochi.Basic\n')
    (spec/'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage fixture\nlean_lib Mochi\n')
    (spec/'lean-toolchain').write_bytes((ROOT/'spec/lean-toolchain').read_bytes())
    (spec/'lake-manifest.json').write_text((ROOT/'spec/lake-manifest.json').read_text().replace('"mochi"', '"fixture"'))


def migrate(store, src, env):
    stage = store.parent/'stage'
    checker = ROOT/'tools/publication_check.py'
    subprocess.run([sys.executable, '-B', ROOT/'tools/migrate_publication.py', store, stage,
                    '--baseline', src/'spec', '--baseline-change', '1', '--checker', checker],
                   env=env, check=True)
    env.update(MOCHI_CHECKER_ROOT=str(ROOT), MOCHI_PUBLICATION_SEED=str(stage/'seed'),
               MOCHI_PUBLICATION_CHECKER=str(checker))
    return stage/'active'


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
        if new != {max(before) + 1: [max(before)]}:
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
        (src / 'spec').mkdir()
        (src / 'spec/pinned').touch()
        project(src)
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
        store = migrate(store, src, env)
        run('workspace', 'new', 'local', '--base', '1')
        ws = store / 'ws/local'
        (ws / 'a.txt').chmod(0o755)
        run('land', '--agent', 'local', '--intent', 'first', 'local', ok=(0, 3))
        twice('local', run, bad, ws, changes)


def served(a, env, bad, flags):
    with tempfile.TemporaryDirectory(prefix='land-one-parent-') as tmp:
        root = Path(tmp)
        env = dict(env, MOCHI_PROPOSALS=str(root / 'private'))
        store, client, src = root / 'store', root / 'client', root / 'src'
        for d in (store, client, src / 'spec'):
            d.mkdir(parents=True)
        (src / 'spec/pinned').write_text('# pinned\n')
        project(src)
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
        store = migrate(store, src, env)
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

            def land(ws, edit):
                base = str(max(changes()))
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
            before = changes()
            run('workspace', 'new', 'right', '--base', '1', '--remote', url)
            right = client / 'ws/right/b.txt'
            right.write_text('right\n')
            right.chmod(0o755)
            r = run('land', '--agent', 'right', '--intent', 'stale', 'right', '--remote', url, ok=(1,))
            proposal = r.stdout.split('private proposal ', 1)[1].split()[0]
            info = json.loads(run('proposal', 'show', proposal).stdout)
            assert info['agent'] == 'right' and info['base'] == '1' and 'refused' in info['evidence'], info
            assert 'b.txt' in info['executable'], info
            right.write_text('later edit\n')
            assert run('proposal', 'file', proposal, 'b.txt').stdout == 'right\n'
            assert run('workspace', 'new', 'hidden', '--base', proposal, '--remote', url, ok=None).returncode
            assert changes() == before and heads(before) == [2]
            run('workspace', 'new', 'joined', '--base', 'head', '--remote', url)
            assert (client / 'ws/joined/a.txt').read_text() == 'left\n'
            assert (client / 'ws/joined/b.txt').read_text() == 'b one\nb two\n'

            def check(name, path, before, new, after):
                assert new == {max(before) + 1: [max(before)]}, new
                tip = max(new)
                run('workspace', 'new', f'see-{name}', '--base', str(tip), '--remote', url)
                if not os.access(client / 'ws' / f'see-{name}' / path, os.X_OK):
                    bad.append(f'{name}: {path} is not executable at change {tip}')
                print(f'{name}: made {new}; heads {heads(before)} -> {heads(after)}')

            check('newfile', 'run.sh', *land('newfile', script))
            check('chmod', 'c.txt', *land('chmod', lambda d: (d / 'c.txt').chmod(0o755)))
            def other(d):
                (d / 'tool.sh').write_text('#!/bin/sh\necho tool\n')
                (d / 'tool.sh').chmod(0o755)
            check('tool', 'tool.sh', *land('tool', other))
            twice('tool', run, bad, client / 'ws/tool', changes, ('--remote', url))
        finally:
            os.killpg(daemon.pid, signal.SIGKILL)
            daemon.wait()


main()
