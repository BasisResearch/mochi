#!/usr/bin/env python3
"""A published Linux client must be able to start on a Linux that is not this one.

The 2157 publish on 2026-12-26 shipped a client whose ELF interpreter was
/nix/store/<hash>-glibc-2.42-84/lib/ld-linux-x86-64.so.2 -- a path that exists on vibux and
on no other machine. aws-dev could not start it and Legion stayed on 2146 until the lead
repointed the published file by hand. Vibux is the host now, so every release from here has
that defect unless `publish-clients.sh` undoes it, and nothing noticed for a day because the
script's last line read like a finished publish.

WHAT THIS PINS:
 (a) a client whose interpreter is in /nix/store is repointed to the generic loader, and its
     rpath removed, before it is published;
 (b) a client that already has a generic interpreter is left byte-for-byte alone;
 (c) with no patchelf and a store interpreter the script REFUSES rather than publishing a
     client that cannot start -- the failure that actually happened must become loud;
 (d) dropping another platform's client says the release is incomplete, on stderr, naming
     the platform and how to add it. That is the second half of the same day's damage: the
     darwin-arm64 client was dropped here and `mochi upgrade` on a Mac got a 404.

Usage: publish_clients_test.py [--script PATH]
"""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

FAILED = []


def check(name, got, want):
    if got == want:
        print(f'  ok   {name}')
    else:
        print(f'  FAIL {name}: got {got!r}, want {want!r}')
        FAILED.append(name)


def interp_of(path):
    r = subprocess.run(['readelf', '-l', str(path)], capture_output=True, text=True)
    for line in r.stdout.splitlines():
        if 'Requesting program interpreter' in line:
            return line.split(':', 1)[1].strip().rstrip(']')
    return None


def tiny_elf(dst, interpreter):
    """A real ELF with `interpreter` as its PT_INTERP, built with the host cc."""
    src = dst.parent / 'tiny.c'
    src.write_text('int main(void){return 0;}\n')
    cc = shutil.which('cc') or shutil.which('gcc')
    if cc is None:
        return False
    r = subprocess.run([cc, '-o', str(dst), str(src)], capture_output=True, text=True)
    if r.returncode != 0:
        return False
    pe = patchelf()
    if pe is None:
        return False
    subprocess.run([pe, '--set-interpreter', interpreter, str(dst)],
                   capture_output=True, text=True, check=True)
    return True


def patchelf():
    p = shutil.which('patchelf')
    if p:
        return p
    found = sorted(Path('/nix/store').glob('*-patchelf-*/bin/patchelf'))
    return str(found[0]) if found else None


def run_helper(script, target, path_extra=None, env_extra=None):
    """Run the script's own generic_elf on `target`, pulled out of the script itself."""
    body = script.read_text()
    start = body.index('generic_elf() {')
    end = body.index('\n}\n', start) + 3
    fn = body[start:end]
    sh = target.parent / 'ge.sh'
    sh.write_text(fn)
    env = dict(os.environ)
    if path_extra is not None:
        env['PATH'] = path_extra
    if env_extra:
        env.update(env_extra)
    return subprocess.run(['sh', '-c', f'. {sh}; generic_elf {target}'],
                          capture_output=True, text=True, env=env)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--script', default=str(Path(__file__).with_name('publish-clients.sh')))
    args = ap.parse_args()
    script = Path(args.script)
    if not script.is_file():
        print(f'REPRODUCED: no {script}')
        return 1
    body = script.read_text()

    if 'generic_elf' not in body:
        check('the publish repoints a NixOS interpreter (generic_elf is gone)',
              'absent', 'present')
        return 1
    check('the linux client goes through it before being published',
          'generic_elf "$D/mochi-linux-$(uname -m).tmp"' in body, True)
    check('a dropped platform is reported as an incomplete release',
          'THIS RELEASE IS INCOMPLETE' in body, True)
    check('and says how to add the missing one', '--add $p $v' in body, True)

    work = Path(tempfile.mkdtemp(prefix='publish-clients-test-'))
    try:
        if patchelf() is None:
            print('  --   no patchelf anywhere; the behavioural half cannot run here')
            return 1 if FAILED else 0

        # (a) a store interpreter is repointed, and the rpath goes with it.
        storey = work / 'storey'
        fake = '/nix/store/0000000000000000000000000000000-glibc-9.9-9/lib/ld-linux-x86-64.so.2'
        if not tiny_elf(storey, fake):
            print('  --   no working cc; the behavioural half cannot run here')
            return 1 if FAILED else 0
        check('the fixture really has a store interpreter', interp_of(storey), fake)
        r = run_helper(script, storey)
        check('repointing a store interpreter succeeds', r.returncode, 0)
        check('and the interpreter is the generic loader',
              interp_of(storey), '/lib64/ld-linux-x86-64.so.2')
        rp = subprocess.run(['readelf', '-d', str(storey)], capture_output=True, text=True)
        check('and no rpath or runpath is left',
              any(k in rp.stdout for k in ('RPATH', 'RUNPATH')), False)
        check('and it says what it did', 'repointed the interpreter' in r.stdout, True)

        # (b) an already-generic client is left exactly as it was.
        before = storey.read_bytes()
        r = run_helper(script, storey)
        check('a client that is already generic is left alone', r.returncode, 0)
        check('and byte-for-byte unchanged', storey.read_bytes() == before, True)
        check('and says nothing', r.stdout.strip(), '')

        # (c) no patchelf and a store interpreter must REFUSE, not publish.
        storey2 = work / 'storey2'
        if tiny_elf(storey2, fake):
            empty = work / 'emptybin'
            empty.mkdir()
            # a PATH with no patchelf, and a /nix/store glob that finds none either
            r = run_helper(script, storey2,
                           path_extra=f'{empty}:/usr/bin:/bin',
                           env_extra={'PATH': f'{empty}:/usr/bin:/bin'})
            if patchelf() is not None and r.returncode == 0:
                # the store glob still found one, which is the host's real behaviour;
                # the refusal path cannot be exercised here without hiding /nix/store
                print('  --   patchelf is in /nix/store, so the no-patchelf refusal is not '
                      'reachable on this host; (c) left unproven here')
            else:
                check('with no patchelf it refuses', r.returncode != 0, True)
                check('and says the client could not start anywhere else',
                      'cannot start' in r.stderr, True)
    finally:
        shutil.rmtree(work, ignore_errors=True)

    print('publish_clients_test: ' + ('FAILED' if FAILED else 'ok'))
    return 1 if FAILED else 0


if __name__ == '__main__':
    sys.exit(main())
