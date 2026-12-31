#!/usr/bin/env python3
"""Real CLI/daemon/LeanFacts check on a tiny private repository, never production.
Usage: python3 tools/site/mochid/statement_check_integration.py [SPEC_BUILD_BIN]
"""
import json
import hashlib
import os
from pathlib import Path
import socket
import shlex
import subprocess
import sys
import tempfile
import time
import urllib.request

D = Path(__file__).resolve().parent
B = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else D.parents[2] / 'spec/.lake/build/bin'
TOOLCHAIN = (D.parents[2] / 'spec/lean-toolchain').read_text().strip()
LEAN = Path(os.environ.get('ELAN_HOME', str(Path.home() / '.elan'))) / 'toolchains'
# The service uses a private HOME and a pinned toolchain.
if 'MOCHI_LEAN' in os.environ:
    LEAN = Path(os.environ['MOCHI_LEAN'])
elif not (LEAN / TOOLCHAIN.replace('/', '--').replace(':', '---') / 'bin/lake').is_file():
    LEAN = Path('/opt/mochi-lean')
LEAN = LEAN.resolve()
with tempfile.TemporaryDirectory(prefix='statement-check-real-') as temp:
    root = Path(temp).resolve()
    source = root / 'source'
    spec = source / 'spec'
    (spec / 'Mochi').mkdir(parents=True)
    (spec / 'lean-toolchain').write_text(TOOLCHAIN + '\n')
    (spec / 'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage statement_fixture\nlean_lib Mochi\n')
    (spec / 'Mochi.lean').write_text('import Mochi.Left\nimport Mochi.Right\n')
    original = 'theorem keep : (1 : Nat) = 1 := rfl\n'
    (spec / 'Mochi/Left.lean').write_text(original)
    (spec / 'Mochi/Right.lean').write_text('-- right\n')
    (spec / 'pinned').write_text('')
    (spec / 'lake-manifest.json').write_text((D.parents[2]/'spec/lake-manifest.json').read_text().replace('"mochi"', '"statement_fixture"'))
    store, client = root / 'store', root / 'client'
    store.mkdir(); client.mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(MOCHI_AUTO_UPGRADE='0', MOCHI_CAS='0', MOCHI_DISK_FLOOR='1G', LEAN_NUM_THREADS='6')
    sys.path.insert(0, str(D.parents[1] / 'fuzz'))
    from checked_genesis import genesis
    env.update(genesis(B / 'mochi', B / 'mochid', store, source))
    def run(args, cwd=store, remote=False):
        p = subprocess.run([str(B / 'mochi'), *args, *(['--remote', url, '--json'] if remote else [])],
                           cwd=cwd, env=env, capture_output=True, text=True, timeout=120)
        assert p.returncode == 0, (args, p.returncode, p.stdout, p.stderr)
        return json.loads(p.stdout) if remote else p.stdout
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0)); port = sock.getsockname()[1]
    url = 'http://127.0.0.1:' + str(port)
    token = root / 'token'; token.write_text('private-statement-fixture\n')
    env['MOCHI_TOKEN'] = 'private-statement-fixture'
    helper = root / 'bin'; helper.mkdir()
    for n in ('mochi', 'mochid', 'leanfacts'):
        (helper / n).symlink_to(B / n)
    (helper / 'checked_history.py').symlink_to(D.parents[1] / 'checked_history.py')
    (helper / 'mochi-project-env').write_text((D / 'mochi-project-env').read_text())
    registry = root / 'projects'
    registry.write_text(f'mochi {port} fixture/private main\n')
    # Nix's lake wrapper needs coreutils; the deployed checker deliberately pins
    # PATH to its toolchain. Supply a private toolchain facade for this host test.
    leanroot = root / 'lean'
    tc = TOOLCHAIN.replace('/', '--').replace(':', '---')
    facade = leanroot / tc
    (facade / 'bin').mkdir(parents=True)
    actual = LEAN / tc
    for item in actual.iterdir():
        if item.name != 'bin':
            (facade / item.name).symlink_to(item)
    for item in (actual / 'bin').iterdir():
        if item.name != 'lake':
            (facade / 'bin' / item.name).symlink_to(item)
    lake = facade / 'bin/lake'
    lake.write_text('#!/bin/sh\nexport PATH=' + shlex.quote(str(actual / 'bin') + ':' + env['PATH']) +
                    '\nexec ' + shlex.quote(str(actual / 'bin/lake')) + ' \"$@\"\n')
    lake.chmod(0o755)
    checker_env = dict(env, MOCHI_BIN_DIR=str(helper), MOCHI_PROJECTS=str(registry),
                       MOCHI_WWW=str(root / 'www'), MOCHI_STATEMENTS_STORE=str(store),
                       MOCHI_BUILD_CACHE=str(root / 'cache'), MOCHI_LEAN=str(leanroot),
                       MOCHI_TOKEN_FILE=str(token), MOCHI_TOKENS_DIR=str(root / 'no-tokens'))
    public = root / 'www/statements/mochi.json'
    checker_env['MOCHI_STATEMENTS_SETTLE_WAIT_S'] = '0'
    checks = Path(env['MOCHI_STATEMENTS_DIR'])
    green = checks / 'green.json'

    def check(ok):
        before = {n: hashlib.sha256((store / '.mochi' / n).read_bytes()).hexdigest()
                  for n in ('objects', 'log')}
        p = subprocess.run(['sh', str(D / 'mochi-statement-check')], env=checker_env,
                           capture_output=True, text=True, timeout=180)
        assert p.returncode == (0 if ok else 1), (p.returncode, p.stdout, p.stderr,
            public.read_text() if public.exists() else 'no verdict',
            (checks / 'check.err').read_text() if (checks / 'check.err').exists() else '',
            (checks / 'build.log').read_text()[-2000:] if (checks / 'build.log').exists() else '')
        assert before == {n: hashlib.sha256((store / '.mochi' / n).read_bytes()).hexdigest()
                          for n in before}, 'audit changed live store objects/log'
        v = json.loads(public.read_text())[-1]
        assert v['ok'] is ok, v
        return v
    def workspace(n):
        run(['workspace', 'new', n, '--base', 'head'], client, True)
        return client / 'ws' / n
    def land(n):
        return run(['land', '--agent', n, '--intent', 'statement fixture', n], client, True)
    def refused(n, path):
        def state():
            return [(store / '.mochi' / f).read_bytes() for f in ('objects', 'log')]
        before = state()
        p = subprocess.run([B / 'mochi', 'land', '--agent', n, '--intent', 'refusal', n,
                            '--remote', url, '--json'], cwd=client, env=env, capture_output=True,
                           text=True, timeout=100)
        assert p.returncode == 1 and state() == before, (p.returncode, p.stdout, p.stderr)
        key = p.stderr.split('private proposal ', 1)[1].split()[0]
        info = json.loads(run(['proposal', 'show', key], client))
        assert info['agent'] == n and 'refused' in info['evidence'], info
        body = run(['proposal', 'file', key, path], client)
        assert body == (client / 'ws' / n / path).read_text()
        return body
    with (root / 'daemon.log').open('w') as log:
        daemon = subprocess.Popen([str(B / 'mochid'), 'serve', '--port', str(port),
                                   '--token-file', str(token)], cwd=store, env=env,
                                  stdout=log, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 30
            while True:
                assert daemon.poll() is None, (root / 'daemon.log').read_text()
                try:
                    with urllib.request.urlopen(url + '/api', timeout=1) as response:
                        response.read()
                    break
                except Exception:
                    assert time.monotonic() < deadline, 'private daemon did not start'
                    time.sleep(.05)
            initial = json.loads(green.read_text())
            assert initial['at'] == 1
            green.unlink()
            missing = check(False)
            assert 'missing migrated statement receipt' in missing['error'] and not green.exists()
            green.write_text(json.dumps(dict(initial, context='0' * 64)))
            assert 'different history' in check(False)['error']
            green.write_text(json.dumps(initial))
            left, right = workspace('left'), workspace('right')
            (left / 'spec/Mochi/Left.lean').write_text(original + 'theorem addedLeft : True := True.intro\n')
            (right / 'spec/Mochi/Right.lean').write_text('theorem addedRight : True := True.intro\n')
            land('left')
            saved = refused('right', 'spec/Mochi/Right.lean')
            first = check(True)
            assert first['theorems_added'] == ['addedLeft'] and first['from'] == initial['at'], first
            fresh = workspace('fresh')
            (fresh / 'spec/Mochi/Right.lean').write_text(saved)
            land('fresh')
            second = check(True)
            assert second['heads'] == [second['at']] and second['theorems_added'] == ['addedRight'], second
            bad = workspace('bad')
            path = 'spec/Mochi/Left.lean'
            good_text = (bad / path).read_text()
            altered = good_text.replace('(1 : Nat) = 1', '(2 : Nat) = 2')
            (bad / path).write_text(altered)
            refused('bad', path)
            approval = workspace('approval')
            assert (approval / path).read_text() == good_text
            (approval / path).write_text(altered)
            (approval / 'spec/pinned').write_text('approve keep\n')
            refused('approval', path)
            assert json.loads((checks / 'green.json').read_text())['at'] == second['at']
            restore = workspace('restore')
            assert (restore / path).read_text() == good_text
            (restore / path).write_text(good_text + 'theorem recovered : True := True.intro\n')
            land('restore')
            fixed = check(True)
            assert fixed['from'] == second['at'] and fixed['at'] == second['at'] + 1, fixed
            assert fixed['theorems_added'] == ['recovered'], fixed
            docs = workspace('docs')
            (docs / 'README').write_text('documentation only')
            land('docs')
            cached = check(True)
            assert cached['unchanged_lean'] and cached['from'] == fixed['at'], cached
            assert cached['statements_changed'] == [] and cached['meaning_changed'] == []
            print('PASS: private stale, red and self-approved edits. Clean retry advances green.')
        finally:
            daemon.terminate()
            try:
                daemon.wait(timeout=10)
            except subprocess.TimeoutExpired:
                daemon.kill(); daemon.wait()
