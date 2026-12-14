#!/usr/bin/env python3
"""Exercise snapshotU through real loaded and on-disk HTTP landing routes.

No production requests. Keeps the tiny stores and transcripts in a new --out
directory, including failures. Serializes native store loads with Cove tests.
"""
import argparse
import fcntl
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import time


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
        for mode, flag in [('loaded', '--no-mapped'), ('footprint', '--footprint')]:
            root = out / mode
            store = root / 'store'
            client = root / 'client'
            (store / 'src').mkdir(parents=True)
            client.mkdir()
            (store / 'src/main.py').write_text('print("base")\n')
            # Keep a flat-table entry alive through the fork. The conflicted
            # file's entry disappears; a later disjoint U landing must carry
            # this unchanged file even though headIs is now unavailable.
            (store / 'src/stable.txt').write_text('stable through fork and U\n')
            result = dict(mode=mode, requests=[], checks=[], passed=False)

            def cmd(argv, expected=0, remote=True):
                argv = [str(bins / 'mochi'), *argv]
                if remote:
                    argv += ['--remote', url]
                r = subprocess.run(argv, cwd=client if remote else store, env=env,
                                   capture_output=True, timeout=240)
                rec = dict(args=argv[1:-2] if remote else argv[1:], exit=r.returncode,
                           stdout=r.stdout.decode(errors='replace'),
                           stderr=r.stderr.decode(errors='replace'))
                result['requests'].append(rec)
                if r.returncode != expected:
                    raise AssertionError(f'{argv[1:]}: exit {r.returncode}, expected {expected}: {rec}')
                return rec['stdout']

            cmd(['init'], remote=False)
            cmd(['snapshot', '--agent', 'setup', 'src'], remote=False)
            with socket.socket() as s:
                s.bind(('127.0.0.1', 0))
                port = s.getsockname()[1]
            url = f'http://127.0.0.1:{port}'
            with (root / 'daemon.log').open('w') as log:
                proc = subprocess.Popen([str(bins / 'mochid'), 'serve', '--hot', flag,
                                         '--plan-pool', '1', '--port', str(port)],
                                        cwd=store, env=env, stdout=log, stderr=log,
                                        start_new_session=True)
                try:
                    for _ in range(1200):
                        if proc.poll() is not None:
                            raise AssertionError('daemon exited before ready')
                        if 'ready on' in (root / 'daemon.log').read_text():
                            break
                        time.sleep(.1)
                    else:
                        raise AssertionError('daemon boot timed out')
                    selected = '(footprint;' in (root / 'daemon.log').read_text()
                    assert selected == (mode == 'footprint'), 'wrong serving mode'
                    for name in ['p', 'q']:
                        cmd(['workspace', 'new', name, '--base', '1'])
                        (client / f'ws/{name}/main.py').write_text(f'print("{name}")\n')
                    cmd(['land', 'p', '--json'])
                    cmd(['land', 'q', '--json'], expected=3)
                    before = json.loads(cmd(['conflicts', '--json'], expected=4))
                    item = next(i for i in before['items'] if i['id'].startswith('F'))
                    fid = item['id']
                    assert item['path'] == 'main.py' and item['open']
                    cmd(['workspace', 'new', 'untouched', '--base', 'head'])
                    original = (client / 'ws/untouched/main.py').read_bytes()
                    sides = sorted(p.read_bytes() for p in
                                   (client / 'ws/untouched/.mochi/conflicts').iterdir())
                    assert len(sides) == 2
                    (client / 'ws/untouched/own.txt').write_text('own\n')
                    marker = client / 'ws/untouched/.mochi/base'
                    reads_marker = client / 'ws/untouched/.mochi/reads'
                    retry_base = marker.read_bytes()
                    retry_reads = reads_marker.read_bytes() if reads_marker.exists() else b''
                    first_reply = cmd(['land', 'untouched', '--json'])
                    landed = json.loads(first_reply)
                    assert landed['flags'] == ['clean']
                    result['checks'].append('disjoint landing accepted clean')
                    durable = {name: (store / '.mochi' / name).read_bytes()
                               for name in ['objects', 'log']}
                    marker.write_bytes(retry_base)
                    reads_marker.write_bytes(retry_reads)
                    retried = json.loads(cmd(['land', 'untouched', '--json']))
                    assert retried['change'] == landed['change']
                    assert all(landed.get(k) == v for k, v in retried.items())
                    omitted = set(landed) - set(retried)
                    assert omitted <= {'stale_via', 'field_conflicts', 'field_unparsed',
                                       'field_merged', 'build_reads'}
                    assert all(landed[k] == [] for k in omitted)
                    assert all((store / '.mochi' / name).read_bytes() == content
                               for name, content in durable.items())
                    assert marker.read_text().strip() == str(landed['change'])
                    result['checks'].append('retry recognized original change with no second landing')
                    assert cmd(['show', 'own.txt']).strip() == 'own'
                    conflict = cmd(['show', 'main.py'], expected=1)
                    # The CLI may put its explanation on stderr instead of stdout.
                    assert 'is conflicted' in conflict + result['requests'][-1]['stderr']
                    after = json.loads(cmd(['conflicts', '--json'], expected=4))
                    assert next(i for i in after['items'] if i['id'] == fid) == item
                    cmd(['workspace', 'new', 'check', '--base', 'head'])
                    assert (client / 'ws/check/main.py').read_bytes() == original
                    assert sorted(p.read_bytes() for p in
                                  (client / 'ws/check/.mochi/conflicts').iterdir()) == sides
                    assert (client / 'ws/check/stable.txt').read_text() == 'stable through fork and U\n'
                    result['checks'].append('same open conflict and both exact sides preserved')
                    (client / 'ws/check/main.py').write_text('print("touch")\n')
                    refused = cmd(['land', 'check', '--json'], expected=1)
                    assert 'landing refused: your base has conflicts' in refused
                    assert fid + ' main.py' in refused
                    result['checks'].append('overlapping landing refused with conflict identity')
                    cmd(['resolve', fid, '--workspace', 'check', '--json'])
                    assert cmd(['show', 'main.py']).strip() == 'print("touch")'
                    result['checks'].append('explicit resolution succeeds')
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
    if len(results) == 2 and all(r['passed'] for r in results):
        if results[0]['requests'] != results[1]['requests']:
            results[1]['passed'] = False
            results[1]['error'] = 'HTTP command replies differ between loaded and footprint'
        else:
            results[1]['checks'].append('all command replies byte-identical to loaded')
        for r in results:
            (out / r['mode'] / 'result.json').write_text(json.dumps(r, indent=2) + '\n')
    (out / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
    return 0 if all(r['passed'] for r in results) else 1


if __name__ == '__main__':
    raise SystemExit(main())
