#!/usr/bin/env python3
"""Exercise the server guard on a prepared private pre-699 store; no remote access."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import socket
import subprocess
import threading
import time
import urllib.request


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def files(root):
    return {str(p.relative_to(root)): digest(p) for p in root.rglob('*') if p.is_file()}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('fixture', type=Path)
    ap.add_argument('--mochi', type=Path, required=True)
    ap.add_argument('--mochid', type=Path, required=True)
    ap.add_argument('--normal-only', action='store_true', help='only a fresh-main landing on a private store copy')
    args = ap.parse_args()
    root = args.fixture.resolve()
    env = dict(os.environ, MOCHI_TYPED_RESOLVE='0', LEAN_NUM_THREADS='6')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN'):
        env.pop(key, None)
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        port = s.getsockname()[1]
    url = f'http://127.0.0.1:{port}'
    checks, commands = {}, []
    peak = [0]
    stop = threading.Event()
    log = (root / 'daemon.log').open('wb')
    daemon = subprocess.Popen([str(args.mochid.resolve()), 'serve', '--port', str(port),
                               '--plan-pool', '2', '--hot', '--land-mem-mb', '4096'], cwd=root/'store', env=env,
                              stdout=log, stderr=subprocess.STDOUT)

    def sample():
        # Only the daemon we started and its descendants, using /proc child lists.
        while not stop.wait(.05):
            pending, seen, rss = [daemon.pid], set(), 0
            while pending:
                pid = pending.pop()
                if pid in seen:
                    continue
                seen.add(pid)
                try:
                    rss += int(Path(f'/proc/{pid}/statm').read_text().split()[1]) * os.sysconf('SC_PAGE_SIZE')
                    # A fork belongs to the thread that called it. Lean plans
                    # on worker threads, so inspect every task's child list.
                    for task in Path(f'/proc/{pid}/task').iterdir():
                        try:
                            pending += [int(p) for p in (task/'children').read_text().split()]
                        except (FileNotFoundError, ProcessLookupError):
                            pass
                except (FileNotFoundError, ProcessLookupError, ValueError):
                    pass
            peak[0] = max(peak[0], rss)

    monitor = threading.Thread(target=sample)
    monitor.start()

    def run(*words):
        start = time.monotonic()
        p = subprocess.run([str(args.mochi.resolve()), *words, '--remote', url],
                           cwd=root/'clients', env=env, capture_output=True,
                           text=True, timeout=1200)
        row = dict(args=list(words), exit=p.returncode, stdout=p.stdout,
                   stderr=p.stderr, seconds=time.monotonic()-start)
        commands.append(row)
        (root/'commands.json').write_text(json.dumps(commands, indent=2)+'\n')
        return p

    try:
        start = time.monotonic()
        while True:
            if daemon.poll() is not None:
                raise RuntimeError('daemon stopped during boot: '+(root/'daemon.log').read_text()[-3000:])
            try:
                with urllib.request.urlopen(url+'/api', timeout=1):
                    break
            except (OSError, TimeoutError):
                if time.monotonic()-start > 600:
                    raise TimeoutError('private daemon boot')
                time.sleep(.1)
        boot = time.monotonic()-start
        store = root/'store/.mochi'
        before = {name:digest(store/name) for name in ('objects','log','wal','events.jsonl')}
        workspace = root/'clients/ws/replay'
        before_workspace = files(workspace)
        clashes = [] if args.normal_only else (root/'expected-clashes.txt').read_text().splitlines()
        paths = {line.split(' ', 1)[1] for line in clashes}
        for label, words in (() if args.normal_only else (
                ('resolve699', ('resolve','L694','--workspace','replay','--intent','guard replay699')),
                ('land699', ('land','--intent','guard replay699 land','replay')))):
            result = run(*words)
            output = result.stdout+result.stderr
            checks[label+'_refused'] = result.returncode == 1 and 'refused:' in output
            checks[label+'_refresh_hint'] = 'refresh' in output.lower() and 'nothing was changed' in output
            checks[label+'_all_clashing_paths'] = all(path in output for path in paths)
            checks[label+'_store_unchanged'] = before == {name:digest(store/name) for name in before}
            checks[label+'_workspace_unchanged'] = before_workspace == files(workspace)
        result = run('workspace','new','normal','--base','head')
        checks['normal_workspace'] = result.returncode == 0
        normal = root/'clients/ws/normal/coord/C27-R-tree-guard-normal.txt'
        normal_base = (root/'clients/ws/normal/.mochi/base').read_text()
        normal.write_text('normal landing on a valid main\n')
        result = run('land','--intent','normal guarded landing','normal')
        checks['normal_landing'] = result.returncode == 0 and 'landed' in result.stdout
        checks['normal_log_advanced'] = digest(store/'log') != before['log']
        checks['normal_workspace_advanced'] = (root/'clients/ws/normal/.mochi/base').read_text() != normal_base
        result = dict(checks=checks, mismatches=sum(not v for v in checks.values()),
                      clashing_paths=len(paths), boot_seconds=boot,
                      peak_daemon_descendant_rss_bytes=peak[0], commands=commands)
        (root/'result.json').write_text(json.dumps(result, indent=2)+'\n')
        print(json.dumps({k:v for k,v in result.items() if k!='commands'}, indent=2))
        print('mismatches', result['mismatches'])
        return bool(result['mismatches'])
    finally:
        stop.set()
        monitor.join()
        daemon.terminate()
        try:
            daemon.wait(timeout=10)
        except subprocess.TimeoutExpired:
            daemon.kill()
            daemon.wait()
        log.close()
        result_file = root/'result.json'
        if result_file.exists():
            result = json.loads(result_file.read_text())
            # Linux wait4 high-water mark: largest process among our waited
            # children and their waited descendants, independently of sampling.
            result['peak_process_wait4_rss_KiB'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            result_file.write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    raise SystemExit(main())
