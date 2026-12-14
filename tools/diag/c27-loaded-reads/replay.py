#!/usr/bin/env python3
"""Run only everyday reads on a private loaded daemon. Never contacts production."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import sys
import shutil
import socket
import subprocess
import time


def digest(path: Path) -> str:
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mochi', type=Path)
    p.add_argument('mochid', type=Path)
    p.add_argument('seed', type=Path)
    p.add_argument('out', type=Path)
    p.add_argument('--time', required=True, type=Path)
    p.add_argument('--expect-control', action='store_true',
                   help='also force curl Expect: 100-continue on an otherwise identical status')
    p.add_argument('--status-samples', type=int, default=1)
    p.add_argument('--status-only', action='store_true')
    p.add_argument('--status-lifecycle', action='store_true')
    p.add_argument('--clone', action='store_true', help='force default full-history clone, verify both store files')
    a = p.parse_args()
    cli, daemon, seed, out = (x.resolve() for x in (a.mochi, a.mochid, a.seed, a.out))
    if out.exists() or seed == out or seed in out.parents:
        p.error('output must be a new directory outside the input store')
    (out/'store/.mochi').mkdir(parents=True)
    (out/'client').mkdir()
    (out/'bin').mkdir()
    curl = shutil.which('curl')
    if not curl:
        p.error('curl is required')
    wrapper = out/'bin/curl'
    # Filter the disabling header before the control adds an explicit Expect.
    # Appending both headers is ineffective: curl keeps the first empty value.
    wrapper.write_text(f"#!{sys.executable}\n" + r'''import os
import sys

args = sys.argv[1:]
if os.environ.get("C27_EXPECT_CONTROL") == "1":
    filtered = []
    i = 0
    while i < len(args):
        if args[i:i + 2] == ["-H", "Expect:"]:
            i += 2
        else:
            filtered.append(args[i])
            i += 1
    args = filtered + ["-H", "Expect: 100-continue"]
metrics = "%output{>>" + os.environ["C27_READ_TIMING"] + "}" + \
    "%{http_code} %{time_total} %{time_starttransfer} %{time_pretransfer} %{size_upload} %{size_download}\n"
os.execv(''' + repr(curl) + r''', [''' + repr(curl) + r''', "--write-out", metrics, *args])
''')
    wrapper.chmod(0o755)
    for name in ('objects', 'log'):
        subprocess.run(['cp', '--reflink=auto', str(seed/'.mochi'/name),
                        str(out/'store/.mochi'/name)], check=True)
    (out/'token').write_text('private-loaded-reads\n')
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0)); port = s.getsockname()[1]
    url = f'http://127.0.0.1:{port}'
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_TOKEN='private-loaded-reads')
    env['PATH'] = str(out/'bin')+os.pathsep+env['PATH']
    for key in ('MOCHI_REMOTE', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT', 'MOCHI_AUTO_UPGRADE', 'C27_EXPECT_CONTROL'):
        env.pop(key, None)
    result = {'binary_sha256': {'mochi': digest(cli), 'mochid': digest(daemon)},
              'seed_sha256': {n: digest(seed/'.mochi'/n) for n in ('objects', 'log')},
              'mode': 'loaded --no-mapped --hot --plan-pool 1', 'reads': []}
    log = out/'daemon.log'
    begin = time.perf_counter()
    with log.open('wb') as stream:
        proc = subprocess.Popen(['nice', '-n', '10', str(daemon), 'serve', '--no-mapped', '--hot',
                                 '--plan-pool', '1', '--port', str(port), '--token-file', str(out/'token')],
                                cwd=out/'store', env=env, stdout=stream, stderr=stream,
                                start_new_session=True)
        try:
            while 'ready on' not in log.read_text():
                if proc.poll() is not None or time.perf_counter()-begin > 600:
                    raise RuntimeError('private daemon did not boot')
                time.sleep(.1)
            result['boot_seconds'] = time.perf_counter()-begin
            def run(label: str, args: list[str]) -> Path:
                stdout, stderr, rss = (out/(label+suffix) for suffix in ('.out', '.err', '.rss'))
                timing = out/(label+'.http')
                env['C27_READ_TIMING'] = str(timing)
                tick = time.perf_counter_ns()
                with stdout.open('wb') as so, stderr.open('wb') as se:
                    command = [str(cli), *args] + ([] if args[0] == 'clone' else ['--remote', url])
                    r = subprocess.run([str(a.time), '-f', '%M\n%U\n%S', '-o', str(rss), *command], cwd=out/'client', env=env,
                                       stdout=so, stderr=se, timeout=180)
                usage = rss.read_text().splitlines()[-3:]
                row = {'name': label, 'command': args, 'seconds': (time.perf_counter_ns()-tick)/1e9,
                       'exit': r.returncode, 'client_peak_kib': int(usage[0]),
                       'client_user_seconds': float(usage[1]), 'client_sys_seconds': float(usage[2]),
                       'http_timings': timing.read_text() if timing.exists() else None,
                       'bytes': stdout.stat().st_size, 'sha256': digest(stdout)}
                print(json.dumps(row), flush=True)
                result['reads'].append(row)
                if r.returncode:
                    raise RuntimeError(f'{label} failed; inspect its stderr')
                return stdout
            run('setup', ['workspace', 'new', 'baseline', '--base', 'head', '--json'])
            if not a.status_only:
                run('show', ['show', 'spec/Mochi/Impl/Agent/Cli.lean'])
                run('log', ['log', '-n', '20'])
                run('diff', ['show', '795'])
            s = run('status', ['workspace', 'status', 'baseline', '--json'])
            if not json.loads(s.read_text())['clean']:
                raise RuntimeError('clean status did not say clean')
            for sample in range(1, a.status_samples):
                r = run(f'status-{sample}', ['workspace', 'status', 'baseline', '--json'])
                if r.read_bytes() != s.read_bytes():
                    raise RuntimeError('repeated status changed the answer')
            if a.expect_control:
                env['C27_EXPECT_CONTROL'] = '1'
                control = run('status-expect-control', ['workspace', 'status', 'baseline', '--json'])
                env.pop('C27_EXPECT_CONTROL')
                if control.read_bytes() != s.read_bytes():
                    raise RuntimeError('Expect control changed the status output')
            ws = out/'client/ws/baseline'
            with (ws/'README.md').open('ab') as f:
                f.write(b'\nprivate loaded status edit\n')
            (ws/'loaded-status-added.txt').write_bytes(b'\x00\xff\n')
            (ws/'TCB-STATUS-UNUSED.txt').write_text('ignored helper')
            # Remove an existing tracked file, chosen independently of ordering.
            (ws/'docs/agent-skill.md').unlink()
            s = run('status-dirty', ['workspace', 'status', 'baseline', '--json'])
            parsed = json.loads(s.read_text())
            if parsed['clean'] or 'README.md' not in parsed['changed'] or 'docs/agent-skill.md' not in parsed['removed']:
                raise RuntimeError('dirty status lost an edit or removal')
            for sample in range(1, a.status_samples):
                r = run(f'status-dirty-{sample}', ['workspace', 'status', 'baseline', '--json'])
                if r.read_bytes() != s.read_bytes():
                    raise RuntimeError('repeated dirty status changed the answer')
            if a.status_lifecycle:
                run('land', ['land', '--agent', 'status-check', '--intent', 'private status lifecycle', 'baseline', '--json'])
                for sample in range(a.status_samples):
                    r = run(f'status-after-land-{sample}', ['workspace', 'status', 'baseline', '--json'])
                    if not json.loads(r.read_text())['clean']:
                        raise RuntimeError('post-land status was not clean')
                run('peer-setup', ['workspace', 'new', 'peer', '--base', 'head', '--json'])
                (out/'client/ws/peer/status-peer.txt').write_text('private peer edit\n')
                run('peer-land', ['land', '--agent', 'peer', '--intent', 'private peer edit', 'peer', '--json'])
                run('refresh', ['refresh', 'baseline', '--json'])
                for sample in range(a.status_samples):
                    r = run(f'status-after-refresh-{sample}', ['workspace', 'status', 'baseline', '--json'])
                    if not json.loads(r.read_text())['clean']:
                        raise RuntimeError('post-refresh status was not clean')
            if a.clone:
                run('clone', ['clone', url, 'full-clone'])
                copied = {n: digest(out/'client/full-clone/.mochi'/n) for n in ('objects', 'log')}
                if copied != result['seed_sha256']:
                    raise RuntimeError('full clone changed canonical store bytes')
                result['clone_store_sha256'] = copied
            result['final_sha256'] = {n: digest(out/'store/.mochi'/n) for n in ('objects', 'log')}
            if not a.status_lifecycle and result['final_sha256'] != result['seed_sha256']:
                raise RuntimeError('read altered the store')
            if {n: digest(seed/'.mochi'/n) for n in ('objects', 'log')} != result['seed_sha256']:
                raise RuntimeError('modified the read-only seed')
            result['ok'] = True
        finally:
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL); proc.wait()
            result['journal'] = [line for line in log.read_text().splitlines()
                                 if 'request id=' in line or 'attempt kind=' in line]
            (out/'results.json').write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()
