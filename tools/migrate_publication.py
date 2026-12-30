#!/usr/bin/env python3
"""Stage a protected store from an offline, trusted legacy store. Never switch a live service."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from publication_check import binding_frame, hashfile, manifest, open_store, prime, verify
from checked_merge import clean

TOOLS = Path(__file__).resolve().parent
BIN = TOOLS.parent / 'spec/.lake/build/bin'


def sync(path):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def install(wal, tree, head, seed, checker):
    """Only the offline stage is mutated. Never activate by writing a flag."""
    facts = BIN / 'leanfacts'
    source = manifest(tree)
    prime(tree, seed, facts)
    if verify(seed, facts) != source:
        raise ValueError('priming changed checked inputs')
    seal = seed/'seal.json'
    meta = json.loads(seal.read_bytes())
    meta['publication'] = dict(head=head, checker=hashfile(checker),
        adapter=hashfile(TOOLS/'publication_check.py'),
        **{name: [(wal/name).stat().st_size, hashfile(wal/name)] for name in ('objects', 'log')})
    seal.write_text(json.dumps(meta, sort_keys=True))
    obj = wal/'objects'
    with obj.open('rb') as old, (wal/'installed').open('xb') as new:
        new.write(binding_frame(head, hashfile(seal)))
        shutil.copyfileobj(old, new)
    (wal/'installed').replace(obj)
    return open_store(wal, seed, checker, facts)[1]


def migrate(source, dest, baseline, number, checker):
    if dest.exists() or dest.is_relative_to(source) or dest.is_relative_to(baseline):
        raise ValueError('choose a fresh destination outside the inputs')
    if number < 1 or not (baseline / 'Mochi').is_dir():
        raise ValueError('need an independently trusted numbered Lean baseline')
    if (source / '.mochi').is_symlink() or (source / '.mochi/lock').is_symlink():
        raise ValueError('linked store')
    env = {k: v for k, v in os.environ.items() if not k.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(MOCHI_AUTO_UPGRADE='0', MOCHI_NO_MIRROR='1')
    with (source / '.mochi/lock').open('rb') as lock, tempfile.TemporaryDirectory(dir=dest.parent) as td:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        tmp = Path(td)
        stage = tmp / 'staged'
        stage.mkdir(mode=0o700)
        archive, active = stage / 'archive', tmp / 'candidate'
        # Preserve even unlanded history, local metadata and pending flags.
        original = manifest(source)
        shutil.copytree(source, archive)
        if manifest(archive) != original:
            raise ValueError('inconsistent archive')
        (stage / 'archive.json').write_text(json.dumps(original, sort_keys=True))
        (active / '.mochi').mkdir(parents=True)
        for f in ('objects', 'log'):
            shutil.copy2(archive / '.mochi' / f, active / '.mochi' / f)
        env['MOCHI_PROPOSALS'] = str(tmp / 'private')

        def run(*args):
            return subprocess.check_output([BIN / 'mochi', *args], cwd=active, env=env)

        def history():
            rows = json.loads(run('log', '--json'))['changes']
            graph = {c['id']: c['deps'] for c in rows}
            main = {c['id'] for c in rows if c['landed']}
            seen = set()
            todo = [p for n in main for p in graph[n]]
            while todo:
                p = todo.pop()
                if p not in seen:
                    seen.add(p)
                    todo.extend(graph[p])
            if number not in main:
                raise ValueError('baseline is not landed')
            return sorted(main - seen), graph

        def checkout(n):
            name = f'tip-{n}'
            tree = active / 'ws' / name
            if not tree.exists():
                # Load once offline. Mapped numbered reads can replay the log per file.
                run('workspace', 'new', name, '--base', str(n), '--no-mapped')
            return tree / 'spec'

        def strict_roots(expected):
            seen = subprocess.check_output([BIN / 'mochid', 'publication-roots'], cwd=active, env=env)
            if sorted(map(int, seen.split())) != expected:
                raise ValueError('inconsistent migration frontier')

        tips, _ = history()
        strict_roots(tips)
        ref = manifest(baseline, True)
        if not tips or ref != manifest(checkout(number)):
            raise ValueError('baseline does not match its numbered checkout')
        old = tmp / 'reference'
        shutil.copytree(baseline, old, ignore=shutil.ignore_patterns('.mochi', '.lake'))
        if manifest(old) != ref:
            raise ValueError('baseline changed')
        # Every branch must independently retain the trusted statements.
        def check(n):
            # Lake may create a manifest. It must never change the input
            # subsequently recorded as the checked numbered image.
            tree = tmp / f'build-{n}'
            checked = manifest(checkout(n))
            shutil.copytree(checkout(n), tree)
            result = subprocess.check_output(['bash', TOOLS / 'spec_statements.sh', old, tree,
                                              BIN / 'leanfacts'], cwd=active, env=env)
            if manifest(tree, True) != checked:
                raise ValueError(f'build changed checked inputs at {n}')
            if not clean(json.loads(result)):
                raise ValueError(f'unclean comparison at {n}')
            (stage / f'check-{n}.json').write_bytes(result)

        for n in tips:
            check(n)
        if len(tips) > 1:
            subprocess.run([sys.executable, TOOLS / 'checked_merge.py', old, 'migration',
                            '--baseline-change', str(number), '--local', '--command', 'merge-heads',
                            '--expected-heads', ','.join(map(str, tips)), '--out', stage / 'join.json'],
                           env=env, cwd=active, check=True)
        final, graph = history()
        if len(final) != 1 or (len(tips) > 1 and sorted(graph[final[0]]) != tips):
            raise ValueError('no unique checked successor')
        if len(tips) > 1:
            strict_roots(final)
        head = final[0]
        if head not in tips:
            check(head)
        if not (checkout(head) / 'pinned').is_file():
            raise ValueError('unprotected destination')
        # Publish only the checked WAL, never workspace, checker or release caches.
        wal = stage / 'active/.mochi'
        wal.mkdir(parents=True)
        for f in ('objects', 'log'):
            shutil.copy2(active / '.mochi' / f, wal / f)
        if manifest(source) != original or not os.path.samestat(os.fstat(lock.fileno()), (source / '.mochi/lock').stat()):
            raise ValueError('source changed')
        digest = install(wal, checkout(head), head, stage/'seed', checker)
        record = dict(baseline=number, tips=tips, head=head, binding=digest, wal=manifest(wal),
                      archive=hashfile(stage / 'archive.json'), source=manifest(checkout(head),True))
        (stage / 'trusted.json').write_text(json.dumps(record, sort_keys=True))
        for d, _, files in os.walk(stage, topdown=False):
            for name in files:
                sync(Path(d) / name)
            sync(d)
        if dest.exists():
            raise FileExistsError(dest)
        stage.rename(dest)
        sync(dest.parent)
        print(f'Checked root {head} staged at {dest}. Original store unchanged.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('store', type=Path)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--baseline', required=True, type=Path)
    parser.add_argument('--baseline-change', required=True, type=int)
    parser.add_argument('--checker', required=True, type=Path, help='trusted isolated launcher to bind')
    args = parser.parse_args()
    migrate(args.store.resolve(strict=True), args.destination.resolve(),
            args.baseline.resolve(strict=True), args.baseline_change, args.checker.resolve(strict=True))
