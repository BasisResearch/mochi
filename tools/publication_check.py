#!/usr/bin/env python3
"""LeanFacts adapter for a trusted, isolated build environment.

Run only on trusted sources or inside a separately provisioned worker sandbox.
Lake evaluates code from the submitted tree. This process is not a sandbox.
"""
from collections import Counter
import hashlib
import shutil
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def unpack(stream, dst):
    dst.mkdir()
    count = int(stream.readline())
    if count < 0:
        raise ValueError("invalid file count")
    for _ in range(count):
        parts, kind, size = json.loads(stream.readline())
        if (not isinstance(parts, list) or len(parts) < 2 or parts[0] != "spec"
            or any(not isinstance(x, str) or x in ("", ".", "..", ".lake", ".mochi")
                   or "/" in x or "\x00" in x for x in parts)
            or kind not in ("file", "exe") or type(size) is not int or size < 0):
            raise ValueError("invalid build input")
        path = dst.joinpath(*parts[1:])
        path.parent.mkdir(parents=True, exist_ok=True)
        data = stream.read(size)
        if len(data) != size:
            raise ValueError("short build input")
        with path.open("xb") as f:
            f.write(data)
        path.chmod(0o700 if kind == "exe" else 0o600)


def hashfile(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def manifest(path, skip_build=False):
    entries = {}
    def failed(error):
        raise error
    for base, dirs, files in os.walk(path, onerror=failed):
        if skip_build and Path(base) == path:
            dirs[:] = [n for n in dirs if n not in ('.lake', '.mochi')]
        for n in dirs + files:
            if (Path(base)/n).is_symlink():
                raise ValueError("linked checker input")
        for n in files:
            p = Path(base)/n
            if not p.is_file():
                raise ValueError("non-regular checker input")
            entries[str(p.relative_to(path))] = [hashfile(p), bool(p.stat().st_mode & 0o111)]
    return entries


def build(path):
    mods = ['Mochi'] + sorted('.'.join(p.relative_to(path).with_suffix('').parts)
                              for p in (path/'Mochi').rglob('*.lean'))
    subprocess.run(['lake','build',*mods], cwd=path, check=True, stdout=sys.stderr)


def prime(src, dest, facts):
    """Offline, operator-only. Never promote candidate inputs after a check."""
    if dest.exists() or dest.is_relative_to(src):
        raise ValueError('prime into a fresh directory outside the source')
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
        stage = Path(temp)/'cache'
        stage.mkdir(mode=0o700)
        pkg = stage/'spec'
        shutil.copytree(src, pkg, ignore=shutil.ignore_patterns('.mochi','.lake'))
        if manifest(src, True) != manifest(pkg):
            raise ValueError('source changed during prime')
        # An old build directory can contain imports absent from the trusted tree.
        build(pkg)
        subprocess.run([facts,'tree-parts',pkg,'Mochi',stage/'baseline','-'],check=True)
        metadata = dict(tool=hashfile(facts), source=manifest(pkg,True), files=manifest(stage))
        (stage/'seal.json').write_text(json.dumps(metadata,sort_keys=True))
        stage.rename(dest)


def prime_unpoliced(dest, facts):
    """The seed of a store whose main has no `pinned`: it records that, and holds no build."""
    dest.mkdir(mode=0o700)
    (dest/'seal.json').write_text(json.dumps(dict(tool=hashfile(facts), policy='none'), sort_keys=True))


def verify(seed, facts):
    """The checked source, or None for a store bound with no policy."""
    if not seed.is_absolute() or seed.is_symlink() or seed.stat().st_mode & 0o077 or seed.stat().st_uid != os.getuid():
        raise ValueError('private operator seed required')
    meta = json.loads((seed/'seal.json').read_text())
    files = manifest(seed)
    del files['seal.json']
    if meta.get('policy') == 'none':
        if meta['tool'] != hashfile(facts) or files or 'source' in meta:
            raise ValueError('invalid checker seed')
        return None
    if meta['tool'] != hashfile(facts) or meta['files'] != files or meta['source'] != manifest(seed/'spec',True):
        raise ValueError('invalid checker seed')
    return meta['source']


def incremental(pkg, seed, reference, facts):
    source = manifest(pkg)
    if source == reference:
        return seed/'baseline'
    # Reuse only from the operator snapshot. Deletions cannot leave stale
    # artifacts. A package or toolchain change requires an independent build.
    config = ('lakefile.lean','lakefile.toml','lean-toolchain','lake-manifest.json')
    if (all(source.get(k)==reference.get(k) for k in config)
        and all(k in source for k in reference if k.endswith('.lean'))):
        shutil.copytree(seed/'spec/.lake/build',pkg/'.lake/build')
    build(pkg)
    out = pkg.parent/(pkg.name+'.nodes')
    subprocess.run([facts,'tree-parts',pkg,'Mochi',out,seed],check=True)
    return out


# The first object of a migrated store is an unreferenced record. The log
# continues to address the original objects by hash. It never numbers this one.
def binding_frame(head, digest):
    if not 0 < head < 10**20:
        raise ValueError('invalid publication root')
    body = b'\x00Mochi publication 1 ' + f'{head:020d} {digest}'.encode('ascii')
    if len(digest) != 64 or len(body) >= 128:
        raise ValueError('bad publication record')
    checksum = 0xcbf29ce484222325
    for byte in body:
        checksum = ((checksum ^ byte) * 0x100000001b3) % (1 << 64)
    return bytes([len(body)]) + body + checksum.to_bytes(8, 'little')


def open_store(wal, seed, checker, facts):
    """Authenticate the original prefixes once at open. New frames may follow."""
    verify(seed, facts)
    binding = read_binding(seed, checker)
    digest = hashfile(seed/'seal.json')
    header = binding_frame(binding['head'], digest)
    for name in ('objects', 'log'):
        remaining, expected = binding[name]
        if not isinstance(remaining, int) or remaining <= 0:
            raise ValueError('empty checked prefix')
        h = hashlib.sha256()
        with (wal/name).open('rb') as stream:
            if name == 'objects' and stream.read(len(header)) != header:
                raise ValueError('wrong publication record')
            while remaining:
                block = stream.read(min(remaining, 1024*1024))
                if not block:
                    raise ValueError('short checked prefix')
                h.update(block)
                remaining -= len(block)
        if h.hexdigest() != expected:
            raise ValueError('changed checked prefix')
    return binding['head'], digest


def read_binding(seed, checker):
    binding = json.loads((seed/'seal.json').read_bytes())['publication']
    if (not checker.is_absolute() or not os.access(checker, os.X_OK)
            or hashfile(checker) != binding['checker']
            or hashfile(Path(__file__)) != binding['adapter']):
        raise ValueError('wrong publication checker')
    return binding


def approvals(old, new):
    """The approval lines NEW adds to OLD, two `pinned` files. Only these count for a change
    from OLD to NEW: an approval is for the landing that adds it, so a line main already has
    is spent. Approving the same name again takes another line."""
    def lines(path):
        rows = (line.split() for line in path.read_text().splitlines()) if path.is_file() else ()
        return Counter(" ".join(r) for r in rows if r and r[0] in ("approve", "approve-meaning"))
    return "".join(line + "\n" for line in sorted((lines(new) - lines(old)).elements()))


def require_clean(result):
    """Nothing changed but what `approvals` allowed, which tree-check lists apart."""
    if (result.get("ok") is not True or result.get("meaning_exact") is not True
            or any(result.get(k) != [] for k in ("statements_changed", "spec_defs_changed", "meaning_changed"))
            or any(type(result.get(k)) is not list for k in ("approved_changed", "meaning_approved"))):
        raise ValueError("a statement or meaning changed with no approval in this landing")


def main():
    if sys.argv[1:2] == ['--approvals'] and len(sys.argv) == 4:
        print(approvals(Path(sys.argv[2]), Path(sys.argv[3])), end='')
        return
    root = Path(os.environ["MOCHI_CHECKER_ROOT"]).resolve()
    facts = root / "spec/.lake/build/bin/leanfacts"
    if sys.argv[1:] == ['--open-store']:
        print(*open_store(Path('.mochi'), Path(os.environ['MOCHI_PUBLICATION_SEED']),
                          Path(os.environ['MOCHI_PUBLICATION_CHECKER']), facts))
        return
    with tempfile.TemporaryDirectory(prefix="mochi-check-") as tmp:
        old, new = (Path(tmp) / s for s in ("old", "new"))
        with Path(sys.argv[1]).open("rb") as stream:
            unpack(stream, old)
            unpack(stream, new)
            if stream.read(1):
                raise ValueError("unexpected trailing bytes")
        if not (new / "pinned").is_file():
            raise ValueError("missing policy")
        seed = Path(os.environ["MOCHI_PUBLICATION_SEED"])
        reference = verify(seed, facts)
        if reference is None:
            raise ValueError("store bound with no policy; migrate it again to check statements")
        a, b = [incremental(x, seed, reference, facts) for x in (old, new)]
        granted = Path(tmp) / 'approvals'
        granted.write_text(approvals(old/'pinned', new/'pinned'))
        verdict = subprocess.check_output([facts, 'tree-check', a, b, granted], cwd=root)
        require_clean(json.loads(verdict))
    print("mochi publication checked 1")


if __name__ == "__main__":
    main()
