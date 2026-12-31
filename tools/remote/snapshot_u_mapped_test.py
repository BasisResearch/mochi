#!/usr/bin/env python3
"""A disjoint landing beside a refused overlap, through the daemon.

No production requests. Keeps the tiny stores and transcripts in a new --out
directory, including failures. Serializes native store loads with Cove tests.
"""
import argparse
import fcntl
import json
import os
import re
from pathlib import Path
import signal
import socket
import subprocess
import time
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    bins = args.bin.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ)
    for key in ['MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT']:
        env.pop(key, None)
    env.update(MOCHI_TYPED_RESOLVE='0', MOCHI_DISK_FLOOR='1G')
    results = []
    with open('/tmp/mochi-footcheck.lock', 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        root = out / 'serve'
        store = root / 'store'
        client = root / 'client'
        (root / 'src').mkdir(parents=True)
        client.mkdir()
        (root / 'src/main.py').write_text('print("base")\n')
        # A file no landing touches must survive every one of them.
        (root / 'src/stable.txt').write_text('stable through every landing\n')
        result = dict(requests=[], checks=[], passed=False)

        def cmd(argv, expected=0, remote=True):
            argv = [str(bins / 'mochi'), *argv]
            if remote:
                argv += ['--remote', url]
            r = subprocess.run(argv, cwd=client if remote else store, env=env,
                               capture_output=True, timeout=240)
            # Every proposal gets a fresh name. The rest of the reply must agree.
            rec = dict(args=argv[1:-2] if remote else argv[1:], exit=r.returncode,
                       stdout=r.stdout.decode(errors='replace'),
                       stderr=re.sub(r'P-[\w-]+', 'P-KEY', r.stderr.decode(errors='replace')))
            result['requests'].append(rec)
            if r.returncode != expected:
                raise AssertionError(f'{argv[1:]}: exit {r.returncode}, expected {expected}: {rec}')
            return rec['stdout']

        env.update(genesis(bins / 'mochi', bins / 'mochid', store, root / 'src'))
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            port = s.getsockname()[1]
        url = f'http://127.0.0.1:{port}'
        with (root / 'daemon.log').open('w') as log:
            proc = subprocess.Popen(
                [str(bins / 'mochid'), 'serve', '--plan-pool', '1', '--port', str(port)],
                                    cwd=store, env=env, stdout=log, stderr=log,
                                    start_new_session=True)
            try:
                for _ in range(1200):
                    if proc.poll() is not None:
                        raise AssertionError('daemon exited before ready')
                    if 'ready' in (root / 'daemon.log').read_text():
                        break
                    time.sleep(.1)
                else:
                    raise AssertionError('daemon boot timed out')
                for name in ['p', 'q']:
                    cmd(['workspace', 'new', name, '--base', '1'])
                    (client / f'ws/{name}/main.py').write_text(f'print("{name}")\n')
                cmd(['land', 'p', '--json'])
                def durable():
                    return {name: (store / '.mochi' / name).read_bytes() for name in ['objects', 'log']}
                before = durable()
                cmd(['land', 'q', '--json'], expected=1)
                assert 'private proposal ' in result['requests'][-1]['stderr']
                assert durable() == before
                assert json.loads(cmd(['conflicts', '--json']))['items'] == []
                result['checks'].append('overlapping landing refused, nothing written or listed')
                cmd(['workspace', 'new', 'untouched', '--base', 'head'])
                (client / 'ws/untouched/own.txt').write_text('own\n')
                marker = client / 'ws/untouched/.mochi/base'
                reads_marker = client / 'ws/untouched/.mochi/reads'
                retry_base = marker.read_bytes()
                retry_reads = reads_marker.read_bytes() if reads_marker.exists() else b''
                landed = json.loads(cmd(['land', 'untouched', '--json']))
                assert landed['flags'] == ['clean']
                result['checks'].append('disjoint landing accepted clean')
                committed = durable()
                marker.write_bytes(retry_base)
                reads_marker.write_bytes(retry_reads)
                retried = json.loads(cmd(['land', 'untouched', '--json']))
                assert retried['change'] == landed['change']
                assert all(landed.get(k) == v for k, v in retried.items())
                omitted = set(landed) - set(retried)
                assert omitted <= {'stale_via', 'field_conflicts', 'field_unparsed',
                                   'field_merged', 'build_reads'}
                assert all(landed[k] == [] for k in omitted)
                assert durable() == committed
                assert marker.read_text().strip() == str(landed['change'])
                result['checks'].append('retry recognized original change with no second landing')
                assert cmd(['show', 'own.txt']).strip() == 'own'
                assert cmd(['show', 'main.py']).strip() == 'print("p")'
                cmd(['workspace', 'new', 'check', '--base', 'head'])
                assert not (client / 'ws/check/.mochi/conflicts').exists()
                assert (client / 'ws/check/stable.txt').read_text() == 'stable through every landing\n'
                result['checks'].append('main holds the landed side and the unchanged file')
                (client / 'ws/check/main.py').write_text('print("p and q")\n')
                cmd(['land', 'check', '--json'])
                assert cmd(['show', 'main.py']).strip() == 'print("p and q")'
                assert (client / 'ws/q/main.py').read_text() == 'print("q")\n'
                result['checks'].append('reviewed edit lands on current main')
                result['passed'] = True
            except Exception as exc:
                result['error'] = str(exc)
            finally:
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
        (root / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
        results.append(result)
        print(json.dumps({k: v for k, v in result.items() if k != 'requests'}), flush=True)
    (out / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
    return 0 if all(r['passed'] for r in results) else 1


if __name__ == '__main__':
    raise SystemExit(main())
