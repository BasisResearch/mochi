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
    here = Path(__file__).parent
    install_guards(here / 'install-statements.sh')
    install_matches(shell, here / 'install_statements_test.sh')
    print('deploy checks 7; mismatches 0')


def install_matches(shell, test):
    """Run the install end to end and check what landed is what head builds.

    `install_guards` below asserts the four lines are still in the script; this
    runs them. The sandbox, the fake `lake` and the stale-artefact cases live in
    install_statements_test.sh, so there is one implementation of the check and
    deploy_test is the one command that covers it: a deploy change runs
    deploy_test, and this is the property a deploy must not break.
    """
    if not test.exists():
        print(f'install_matches: {test.name} is gone; the install check is not run any more')
        raise SystemExit(1)
    result = subprocess.run([shell, str(test.resolve())], capture_output=True, timeout=300)
    tail = (result.stdout or result.stderr).decode(errors='replace').strip().splitlines()
    if result.returncode != 0:
        print(f'install_matches: {test.name} failed:')
        for line in tail[-5:]:
            print('  ' + line)
        raise SystemExit(1)
    print(f'install_matches: PASS ({tail[-1] if tail else "no output"})')


def install_guards(script):
    """install-statements.sh must still refuse to install something stale.

    A deploy that installs a binary or a script older than its own checkout is
    silent unless something looks: deploy-from-mochi.sh copies the previous
    deploy's .lake into the new checkout, so `[ -x $LF ]` was true for a COPIED
    leanfacts and the stale one went out for two deploys while the statement
    check was OOM-killed. The runtime behaviour is covered by
    install_statements_test.sh; these are the four lines that must not quietly
    go away, checked here because deploy_test is what a deploy change runs.
    """
    text = script.read_text()
    wanted = [
        # built every run, not only when the checkout has none
        ('lake build leanfacts', 'leanfacts is built on every run'),
        # Lake's own verdict that the binary matches these sources
        ('lake build --no-build leanfacts', "Lake's freshness verdict is asked for"),
        # what landed in $BIN is what was just built
        ('cmp -s $LF $BIN/leanfacts', 'the installed leanfacts is compared'),
        ('cmp -s $D/mochi-statement-check $BIN/mochi-statement-check',
         'the installed mochi-statement-check is compared'),
    ]
    missing = [why for needle, why in wanted if needle not in text]
    if missing:
        for why in missing:
            print(f'install-statements.sh: NOT checked any more -- {why}')
        raise SystemExit(1)
    # and the guard the bug came from: never make the build conditional again
    if '[ -x $LF ] || (cd' in text:
        print('install-statements.sh: leanfacts is built only when absent again; that is the '
              'bug that installed a stale binary for two deploys')
        raise SystemExit(1)
    print('install-statements.sh guards: PASS (4 present, build is unconditional)')


if __name__ == '__main__':
    main()
