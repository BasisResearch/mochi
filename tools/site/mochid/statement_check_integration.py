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
# The auto-merge service has a private HOME and uses the installed /opt copy.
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
    store, client = root / 'store', root / 'client'
    store.mkdir(); client.mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(MOCHI_AUTO_UPGRADE='0', MOCHI_CAS='0', MOCHI_DISK_FLOOR='1G', LEAN_NUM_THREADS='6')
    def run(args, cwd=store, remote=False):
        p = subprocess.run([str(B / 'mochi'), *args, *(['--remote', url, '--json'] if remote else [])],
                           cwd=cwd, env=env, capture_output=True, text=True, timeout=120)
        assert p.returncode == 0, (args, p.returncode, p.stdout, p.stderr)
        return json.loads(p.stdout) if remote else p.stdout
    run(['init']); run(['snapshot', '--agent', 'fixture', str(source)])
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0)); port = sock.getsockname()[1]
    url = 'http://127.0.0.1:' + str(port)
    token = root / 'token'; token.write_text('private-statement-fixture\n')
    env['MOCHI_TOKEN'] = 'private-statement-fixture'
    helper = root / 'bin'; helper.mkdir()
    for n in ('mochi', 'mochid', 'leanfacts'):
        (helper / n).symlink_to(B / n)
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
                       MOCHI_WWW=str(root / 'www'), MOCHI_STATEMENTS_STORE=str(store), MOCHI_STATEMENTS_DIR=str(root / 'checks'),
                       MOCHI_BUILD_CACHE=str(root / 'cache'), MOCHI_LEAN=str(leanroot),
                       MOCHI_TOKEN_FILE=str(token), MOCHI_TOKENS_DIR=str(root / 'no-tokens'))
    public = root / 'www/statements/mochi.json'
    def check(ok):
        before = {n: hashlib.sha256((store / '.mochi' / n).read_bytes()).hexdigest()
                  for n in ('objects', 'log')}
        p = subprocess.run(['sh', str(D / 'mochi-statement-check')], env=checker_env,
                           capture_output=True, text=True, timeout=180)
        assert p.returncode == (0 if ok else 1), (p.returncode, p.stdout, p.stderr,
            public.read_text() if public.exists() else 'no verdict',
            (root / 'checks/check.err').read_text() if (root / 'checks/check.err').exists() else '',
            (root / 'checks/build.log').read_text()[-2000:] if (root / 'checks/build.log').exists() else '')
        assert before == {n: hashlib.sha256((store / '.mochi' / n).read_bytes()).hexdigest()
                          for n in before}, 'audit changed live store objects/log'
        v = json.loads(public.read_text())[-1]
        assert v['ok'] is ok, v
        return v
    def workspace(n):
        changes = run(['log'], client, True)['changes']
        graph = {c['id']: c['deps'] for c in changes}
        main = {c['id'] for c in changes if c['landed']}
        covered, todo = set(), [d for i in main for d in graph[i]]
        while todo:
            i = todo.pop()
            if i not in covered:
                covered.add(i); todo.extend(graph.get(i, []))
        heads = sorted(main - covered)
        if len(heads) == 1:
            run(['workspace', 'new', n, '--base', str(heads[0])], client, True)
        else:
            # P5's mandatory raw-merge admission also applies to this fixture.
            # The immutable initial source is the independently checked baseline;
            # the driver additionally checks every current parent before merging.
            p = subprocess.run([sys.executable, str(D.parents[1] / 'checked_merge.py'),
                                str(spec), n, '--remote', url, '--command', 'new',
                                '--baseline-change', str(initial['at']),
                                '--mochi', str(B / 'mochi'), '--leanfacts', str(B / 'leanfacts'),
                                '--out', str(root / ('checked-' + n + '.json'))],
                               cwd=client, env=env, capture_output=True, text=True, timeout=180)
            assert p.returncode == 0, (p.returncode, p.stdout, p.stderr)
        return client / 'ws' / n
    def land(n):
        return run(['land', '--agent', n, '--intent', 'statement fixture', n], client, True)
    with (root / 'daemon.log').open('w') as log:
        daemon = subprocess.Popen([str(B / 'mochid'), 'serve', '--hot', '--port', str(port),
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
            initial = check(True)
            left, right = workspace('left'), workspace('right')
            (left / 'spec/Mochi/Left.lean').write_text(original + 'theorem addedLeft : True := True.intro\n')
            (right / 'spec/Mochi/Right.lean').write_text('theorem addedRight : True := True.intro\n')
            land('left'); land('right')
            fork = check(True)
            completed = [r for r in json.loads(public.read_text()) if not r.get('checking')][-2:]
            assert all(r['ok'] and r['numbered_only'] and r['heads'] == [r['at']]
                       and r['checked_at'] == r['at'] and r['from'] == initial['at'] for r in completed), completed
            assert {tuple(r['theorems_added']) for r in completed} == {('addedLeft',), ('addedRight',)}, completed
            assert json.loads((root / 'checks/green.json').read_text())['at'] == initial['at']
            bad = workspace('bad')  # The actual joined-tree driver publishes this merge.
            merged = check(True)
            assert merged['heads'] == [merged['at']] and not merged['numbered_only'], merged
            assert set(merged['theorems_added']) == {'addedLeft', 'addedRight'}, merged
            good_text = (bad / 'spec/Mochi/Left.lean').read_text()
            (bad / 'spec/Mochi/Left.lean').write_text(good_text.replace('(1 : Nat) = 1', '(2 : Nat) = 2'))
            land('bad')
            for _ in range(2):
                red = check(False)
                assert red['from'] == merged['at'] and red.get('statements_changed') == ['keep'], red
            restore = workspace('restore')
            (restore / 'spec/Mochi/Left.lean').write_text(good_text)
            land('restore')
            fixed = check(True)
            assert fixed['from'] == merged['at'] and fixed['at'] > red['at'], fixed
            approval = workspace('approval')
            (approval / 'spec/Mochi/Left.lean').write_text(good_text.replace('(1 : Nat) = 1', '(2 : Nat) = 2'))
            (approval / 'spec/pinned').write_text('approve keep\n')
            land('approval')
            approved = check(True)
            assert approved['from'] == fixed['at'] and approved['approved_changed'] == ['keep'], approved
            print(json.dumps(dict(private_only=True, real_cli_daemon_leanfacts=True,
                                  initial=initial['at'], concurrent=merged['at'],
                                  red=red['at'], restored=fixed['at'], approved=approved['at'], mismatches=0)))
        finally:
            daemon.terminate()
            try:
                daemon.wait(timeout=10)
            except subprocess.TimeoutExpired:
                daemon.kill(); daemon.wait()
