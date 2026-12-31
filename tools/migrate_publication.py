#!/usr/bin/env python3
"""Stage a checked store from an offline, trusted legacy store. Never switch a live service.

Main's own tree decides the policy. With `spec/pinned`, its statements are compared with a
trusted numbered baseline. Without, the binding records that the store has no policy.

The stage has one root: the head that holds every edit on main. Landed changes outside its
history edit nothing and are recorded as superseded. If no head holds every edit, refuse."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from checked_history import comparison
from publication_check import binding_frame, hashfile, manifest, open_store, prime, prime_unpoliced, require_clean, unpack, verify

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
    if tree is None:
        prime_unpoliced(seed, facts)
    else:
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
    if dest.exists() or dest.is_relative_to(source) or (baseline and dest.is_relative_to(baseline)):
        raise ValueError('choose a fresh destination outside the inputs')
    if (baseline is None) != (number is None):
        raise ValueError('give the baseline tree and its change together')
    if baseline and (number < 1 or not (baseline / 'Mochi').is_dir()):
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

        # Consume exactly the two strict source images the checker would receive.
        tip = tmp / 'tip'
        prior = tmp / 'prior'
        with tempfile.TemporaryFile(dir=tmp) as stream:
            subprocess.run([BIN / 'mochid', 'publication-roots', *([str(number)] if number else [])],
                           cwd=active, env=env, stdout=stream, check=True)
            stream.seek(0)
            settled = json.loads(stream.readline())
            head = settled['root']
            unpack(stream, prior)
            unpack(stream, tip)
            if stream.read(1):
                raise ValueError('trailing migration data')
        rows = json.loads(subprocess.check_output(
            [BIN / 'mochi', 'log', '--json'], cwd=active, env=env))['changes']
        observed, _ = comparison(rows, number or head)
        if observed['at'] != head:
            raise ValueError('migration root and statement target differ')

        checked = manifest(tip)
        policed = (tip / 'pinned').is_file()
        if policed != (baseline is not None):
            raise ValueError('main has a policy: give its trusted baseline' if policed
                             else 'main has no policy to compare with a baseline')
        if policed:
            ref = manifest(baseline, True)
            if ref != manifest(prior):
                raise ValueError('baseline does not match its numbered checkout')
            old = tmp / 'reference'
            shutil.copytree(baseline, old, ignore=shutil.ignore_patterns('.mochi', '.lake'))
            if manifest(old) != ref:
                raise ValueError('baseline changed')
            # Lake may generate a manifest. Check a copy and never seal changed inputs.
            tree = tmp / 'build'
            shutil.copytree(tip, tree)
            result = subprocess.check_output(['bash', TOOLS / 'spec_statements.sh', old, tree,
                                              BIN / 'leanfacts'], cwd=active, env=env)
            if manifest(tree, True) != checked or manifest(old, True) != ref:
                raise ValueError('build changed checked inputs')
            require_clean(json.loads(result))
            (stage / f'check-{head}.json').write_bytes(result)
        # Publish only the checked WAL, never workspace, checker or release caches.
        wal = stage / 'active/.mochi'
        wal.mkdir(parents=True)
        for f in ('objects', 'log'):
            shutil.copy2(active / '.mochi' / f, wal / f)
        if manifest(source) != original or not os.path.samestat(os.fstat(lock.fileno()), (source / '.mochi/lock').stat()):
            raise ValueError('source changed')
        digest = install(wal, tip if policed else None, head, stage/'seed', checker)
        # The worker rotates its own pair. Never let it mutate the sealed seed.
        checks = stage / 'checks'
        checks.mkdir(mode=0o700)
        if policed:
            nodes = checks / f'green-{head}.nodes'
            decls = checks / (nodes.name + '.decls')
            shutil.copyfile(stage / 'seed/baseline', nodes)
            shutil.copyfile(stage / 'seed/baseline.decls', decls)
            green = dict(observed, schema=2, nodes=nodes.name, nodes_sha256=hashfile(nodes),
                         decls_sha256=hashfile(decls))
            (checks / 'green.json').write_text(json.dumps(green, sort_keys=True))
        record = dict(baseline=number, policy='pinned' if policed else 'none', tips=[head], head=head, superseded=settled['superseded'], binding=digest, wal=manifest(wal), checks=manifest(checks),
                      archive=hashfile(stage / 'archive.json'), source=checked)
        (stage / 'trusted.json').write_text(json.dumps(record, sort_keys=True))
        for d, _, files in os.walk(stage, topdown=False):
            for name in files:
                sync(Path(d) / name)
            sync(d)
        if dest.exists():
            raise FileExistsError(dest)
        stage.rename(dest)
        sync(dest.parent)
        print(f'{"Checked root" if policed else "Root with no policy"} {head} staged at {dest}. Original store unchanged.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('store', type=Path)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--baseline', type=Path, help='trusted Lean tree, when main has `spec/pinned`')
    parser.add_argument('--baseline-change', type=int)
    parser.add_argument('--checker', required=True, type=Path, help='trusted isolated launcher to bind')
    args = parser.parse_args()
    migrate(args.store.resolve(strict=True), args.destination.resolve(),
            args.baseline and args.baseline.resolve(strict=True), args.baseline_change, args.checker.resolve(strict=True))
