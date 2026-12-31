#!/usr/bin/env python3
"""Exercise the macOS deploy path with private commands and no network/builds."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--script', type=Path, default=Path(__file__).with_name('deploy.sh'))
    args = ap.parse_args()
    shell = shutil.which('sh')
    with tempfile.TemporaryDirectory(prefix='mochi-deploy-test-') as temporary:
        root = Path(temporary)
        for case in ('absent', 'failed', 'no-output', 'wrong-build', 'wrong-protocol', 'advanced', 'good'):
            work = root / case
            commands, source, seed = [work / p for p in ('bin', 'source', 'seed')]
            for p in (commands, source / 'spec', seed / 'build/bin'):
                p.mkdir(parents=True)
            (work / 'head').write_text('1300\n')
            archive = work / 'src.tar.gz'
            with tarfile.open(archive, 'w:gz') as tar:
                tar.add(source / 'spec', arcname='spec')
            digest = hashlib.sha256(archive.read_bytes()).hexdigest()

            def executable(path, text):
                path.write_text(text)
                path.chmod(0o755)

            executable(seed / 'build/bin/mochi', '#!' + sys.executable + '\n'
                       'from pathlib import Path\nimport os,sys\n'
                       'Path(os.environ["CASE_ROOT"],"stale-executed").touch()\n'
                       'print("1299" if sys.argv[1:]==["version","--build"] else "mochi protocol 4")\n')
            stub = '#!' + sys.executable + '\n' + '''import hashlib,os,shutil,sys
from pathlib import Path
root=Path(os.environ['CASE_ROOT']); name=Path(sys.argv[0]).name; args=sys.argv[1:]
if name=='uname': print('Darwin' if args==['-s'] else 'arm64')
elif name=='ssh':
    if '--add' in args:
        (root/'published').write_bytes(sys.stdin.buffer.read())
elif name=='curl':
    url=next(x for x in args if x.startswith('https://'))
    if '-o' in args: shutil.copyfile(root/'src.tar.gz',args[args.index('-o')+1])
    elif url.endswith('/version'): print('4')
    elif url.endswith('/head'): print((root/'head').read_text().strip())
    elif url.endswith('.sha256'): print(os.environ['ARCHIVE_SHA']+'  src.tar.gz')
    else: raise SystemExit('unexpected URL')
elif name=='shasum': print(hashlib.sha256(Path(args[-1]).read_bytes()).hexdigest()+'  '+args[-1])
elif name=='cp':
    assert args[:2]==['-c','-R'], args
    shutil.copytree(args[2],args[3])
elif name=='lake':
    case=os.environ['TEST_CASE']; path=Path('.lake/build/bin/mochi')
    assert not path.exists(), 'seed executable survived'
    if case=='no-output': raise SystemExit(0)
    protocol='3' if case=='wrong-protocol' else '4'
    build='1299' if case=='wrong-build' else '1300'
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text('#!'+sys.executable+'\\nimport sys\\nprint('+repr(build)+
                    ' if sys.argv[1:]==["version","--build"] else '+repr('mochi protocol '+protocol)+')\\n')
    path.chmod(0o755)
    if case=='advanced': (root/'head').write_text('1301\\n')
    if case=='failed': raise SystemExit(23)
else: raise SystemExit('unexpected command '+name)
'''
            for name in ('ssh', 'curl', 'uname', 'shasum', 'cp'):
                executable(commands / name, stub)
            if case != 'absent':
                executable(commands / 'lake', stub)
            for name in ('tr', 'mktemp', 'mkdir', 'tar', 'gzip', 'cut', 'rm', 'tail'):
                (commands / name).symlink_to(shutil.which(name))
            env = dict(os.environ, PATH=str(commands), CASE_ROOT=str(work), TEST_CASE=case,
                       ARCHIVE_SHA=digest, MOCHI_HOST='private-test', URL='https://private.test',
                       MOCHI_LAKE_SEED=str(seed), TMPDIR=str(work))
            # PATH deliberately contains no lake in this case, including no fallback PATH.
            if case == 'absent':
                assert shutil.which('lake', path=env['PATH']) is None
            result = subprocess.run([shell, str(args.script.resolve())], env=env,
                                    capture_output=True, timeout=20)
            success = case == 'good'
            assert (result.returncode == 0) == success, (case, result.returncode, result.stderr)
            assert (work / 'published').exists() == success, case
            assert not (work / 'stale-executed').exists(), case
            if success:
                assert (work / 'published').read_bytes() != (seed / 'build/bin/mochi').read_bytes()
            print(f'{case}: PASS')
    print('deploy checks 7; mismatches 0')


if __name__ == '__main__':
    main()
