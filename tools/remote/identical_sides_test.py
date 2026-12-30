#!/usr/bin/env python3
"""A merge of heads settles a file whose sides are the same bytes (C31-R-identical-sides-conflict).

Two heads make the same edit to a file and to an executable, and on a local store both create
the same new file (a server refuses the second one). Joining them must leave every file clean,
with the agreed bytes, and the executable still executable. Two controls stay as they were: a
file the heads edited differently is still conflicted. A landing on one side's numbered base,
made after the merge, that deletes an agreed line or a settled file which then stays on main is
recorded stale, naming the file, and a resolve that reads it again closes it; one that edits
only a file the merge left alone is clean.
Checked with `merge-heads` on a local store and with `refresh` on both serving paths.
Usage: identical_sides_test.py --mochi PATH --mochid PATH
"""
import argparse, json, os, signal, socket, subprocess, sys, tempfile, time
from pathlib import Path

SAME = 'one\nagreed\nthree\n'
TOOL = '#!/bin/sh\necho agreed\n'


class Store:
    def __init__(self, mochi, env, cwd, where=()):
        self.mochi, self.env, self.cwd, self.where = mochi, env, cwd, list(where)

    def run(self, *args, ok=(0,)):
        r = subprocess.run([self.mochi, *args, *self.where], cwd=self.cwd, env=self.env, text=True,
                           timeout=60, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode not in ok:
            print(f'setup: mochi {" ".join(args)} exits {r.returncode}: {r.stdout.strip()[-600:]}')
            sys.exit(2)
        return r

    def changes(self):
        return json.loads(self.run('log', '--json').stdout)['changes']

    def ws(self, name, base):
        self.run('workspace', 'new', name, '--base', str(base), ok=(0, 3))
        return self.cwd / 'ws' / name

    def land(self, name, base, edit):
        edit(self.ws(name, base))
        self.said = self.run('land', '--agent', name, '--intent', name, name, ok=(0, 3)).stdout
        return max(c['id'] for c in self.changes())


def sides(d, differ, new=False):
    (d / 'same.txt').write_text(SAME)
    (d / 'run.sh').write_text(TOOL)
    (d / 'run.sh').chmod(0o755)
    if new:
        (d / 'new.txt').write_text(SAME)
    if differ:
        (d / 'differ.txt').write_text(f'one\n{d.name}\nthree\n')


def check(name, st, join, bad):
    # A server refuses a second new file at a path main has, so only a local store gets that far.
    new = not st.where
    base = max(c['id'] for c in st.changes())
    left = st.land('left', base, lambda d: sides(d, False, new))
    right = st.land('right', base, lambda d: sides(d, False, new))
    join()
    tip = st.changes()
    merge = max(tip, key=lambda c: c['id'])
    if sorted(merge['deps']) != sorted([left, right]):
        print(f'setup: {name}: change {merge["id"]} joins {merge["deps"]}, not {[left, right]}')
        sys.exit(2)
    see = st.ws('see', merge['id'])
    sidefiles = sorted(str(p.relative_to(see)) for p in (see / '.mochi/conflicts').rglob('*') if p.is_file()) \
        if (see / '.mochi/conflicts').exists() else []
    if sidefiles:
        bad.append(f'{name}: identical sides are conflicted: {sidefiles}')
    for path, want in (('same.txt', SAME), ('run.sh', TOOL), ('new.txt', SAME))[:2 + new]:
        p = see / path
        if not p.exists() or p.read_text() != want:
            bad.append(f'{name}: {path} does not hold the agreed bytes after the merge')
    if not os.access(see / 'run.sh', os.X_OK):
        bad.append(f'{name}: run.sh lost its executable bit')
    # A landing on one side's own base, after the merge, deletes the agreed line. Either the line
    # goes, or the landing says its edit is dropped, or the file is conflicted.
    other = st.land('other', left, lambda d: (d / 'differ.txt').write_text('one\nthree\n'))
    if 'flags: clean' not in st.said:
        bad.append(f'{name}: change {other} edits a file the merge left alone, and is not clean: {st.said}')
    removed = st.land('removed', left, lambda d: (d / 'run.sh').unlink())
    if 'flags: stale' not in st.said or 'run.sh' not in st.said:
        bad.append(f'{name}: change {removed} deleted a file that is still on main, and is not stale: {st.said}')
    late = st.land('late', left, lambda d: (d / 'same.txt').write_text('one\nthree\n'))
    told = any(l.startswith('dropped:') and 'same.txt' in l for l in st.said.splitlines())
    if 'flags: stale' not in st.said or not any(
            l.startswith('stale') and 'same.txt' in l for l in st.said.splitlines()):
        bad.append(f'{name}: change {late} deleted an agreed line that stays, and is not stale: {st.said}')
    join()
    top = max(st.changes(), key=lambda c: c['id'])
    if late not in top['deps']:
        print(f'setup: {name}: change {top["id"]} joins {top["deps"]}, without {late}')
        sys.exit(2)
    after = st.ws('after', top['id'])
    marked = (after / '.mochi/conflicts').exists() and any(
        'same.txt' in str(p) for p in (after / '.mochi/conflicts').rglob('*'))
    gone = 'agreed' not in (after / 'same.txt').read_text()
    if not gone and not marked and not told:
        bad.append(f'{name}: change {late} deleted a line, and it is still on main, and nothing said so')
    def is_open():
        return any(i['id'] == f'L{late}' and i['open'] for i in
                   json.loads(st.run('conflicts', '--json', ok=(0, 3, 4)).stdout)['items'])
    if not is_open():
        bad.append(f'{name}: the stale change {late} is not listed as open')
    (after / 'same.txt').write_text('one\nthree\n')
    st.run('resolve', f'L{late}', '--workspace', 'after', ok=(0, 3))
    if is_open():
        bad.append(f'{name}: change {late} is still open after a resolve that read same.txt again')
    print(f'{name}: merge {merge["id"]} of {merge["deps"]}; after late landing {late}: gone={gone} marked={marked} told={told}')


def differing(name, st, join, bad):
    new = not st.where
    base = max(c['id'] for c in st.changes())
    st.land('left', base, lambda d: sides(d, True, new))
    st.land('right', base, lambda d: sides(d, True, new))
    join()
    see = st.ws('see', max(c['id'] for c in st.changes()))
    d = see / '.mochi/conflicts'
    files = [str(p) for p in d.rglob('*') if p.is_file()] if d.exists() else []
    if not any('differ' in f for f in files):
        bad.append(f'{name}: sides that differ are not reported as a conflict: {files}')
    if any(n in f for f in files for n in ('same.txt', 'run.sh', 'new.txt')):
        bad.append(f'{name}: identical sides are conflicted beside a real conflict: {files}')
    # A base where differ.txt is in conflict, and main has made that file again since: a landing
    # that leaves it alone did not edit it.
    conflicted = max(c['id'] for c in st.changes())
    (see / 'differ.txt').write_text('one\ndecided\nthree\n')
    flagged = [i['id'] for i in json.loads(st.run('conflicts', '--json', ok=(0, 3, 4)).stdout)['items'] if i['open']]
    st.run('resolve', *flagged, '--workspace', 'see', ok=(0, 3))
    alone = st.land('alone', conflicted, lambda d: (d / 'same.txt').write_text('one\nmore\nthree\n'))
    if 'differ.txt' in ''.join(l for l in st.said.splitlines() if l.startswith('stale')):
        bad.append(f'{name}: change {alone} left differ.txt alone, and is stale on it: {st.said}')


def seed(st, root):
    src = root / 'src'
    src.mkdir()
    for f in ('same.txt', 'differ.txt'):
        (src / f).write_text('one\ntwo\nthree\n')
    (src / 'run.sh').write_text('#!/bin/sh\necho two\n')
    (src / 'run.sh').chmod(0o755)
    st.run('init')
    st.run('snapshot', '--agent', 'seed', str(src))


def local(a, env, bad, scenario):
    with tempfile.TemporaryDirectory(prefix='identical-sides-') as tmp:
        root = Path(tmp)
        (root / 'store').mkdir()
        st = Store(a.mochi, env, root / 'store')
        seed(st, root)
        scenario(f'local {scenario.__name__}', st, lambda: st.run('merge-heads', '--agent', 'lead'), bad)


def served(a, env, bad, flag, scenario):
    with tempfile.TemporaryDirectory(prefix='identical-sides-') as tmp:
        root = Path(tmp)
        for d in ('store', 'client'):
            (root / d).mkdir()
        seed(Store(a.mochi, env, root / 'store'), root)
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            port = s.getsockname()[1]
        log = root / 'log'
        with log.open('w') as out:
            daemon = subprocess.Popen([a.mochid, 'serve', '--hot', flag, '--port', str(port)], cwd=root / 'store',
                                      env=env, stdout=out, stderr=out, start_new_session=True)
        try:
            for _ in range(300):
                if 'ready on' in log.read_text():
                    break
                time.sleep(0.1)
            else:
                print('setup: the daemon never became ready:', log.read_text()[-500:])
                sys.exit(2)
            st = Store(a.mochi, env, root / 'client', ('--remote', f'http://127.0.0.1:{port}'))

            def join():
                name = f'joiner{len(st.changes())}'
                st.ws(name, 1)
                st.run('refresh', name, ok=(0, 3))
            scenario(f'served {flag} {scenario.__name__}', st, join, bad)
        finally:
            os.killpg(daemon.pid, signal.SIGKILL)
            daemon.wait()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    a = ap.parse_args()
    env = {k: v for k, v in os.environ.items() if k not in ('MOCHI_REMOTE', 'MOCHI_TOKEN')}
    env.update(MOCHI_DISK_FLOOR='0', MOCHI_TELEMETRY='0')
    bad = []
    for scenario in (check, differing):
        local(a, env, bad, scenario)
        for flag in ('--footprint', '--no-mapped'):
            served(a, env, bad, flag, scenario)
    for b in bad:
        print('REPRODUCED:', b)
    if bad:
        sys.exit(1)
    print('PASS: a merge settles identical sides, keeps real conflicts, and flags a later deletion it loses')


main()
