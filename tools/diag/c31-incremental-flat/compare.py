"""Compare complete daemon replies on serial private copies under both fleet locks."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('control', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('seed', type=Path)
p.add_argument('output', type=Path)
p.add_argument('--abba', action='store_true')
p.add_argument('--at-boot', action='store_true')
p.add_argument('--mapped', action='store_true')
p.add_argument('--land-mem-mb', type=int, help='scratch-only cap override for both arms')
p.add_argument('--timeout', type=float, default=1800)
p.add_argument('--lock-timeout', type=float, default=5400)
a = p.parse_args()
repo = Path(__file__).resolve().parents[3]
out = a.output.resolve()
if out.exists():
    p.error('output must be new')
out.mkdir(parents=True)

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

seed = a.seed.resolve()
source = {name: digest(seed / '.mochi' / name) for name in ['objects', 'log']}
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}
for key in ['MOCHI_TOKEN', 'MOCHI_REMOTE', 'MOCHID_FOOTPRINT']:
    env.pop(key, None)
held = []
start = time.monotonic()
next_log = start
while not held:
    trial = []
    try:
        for lock in ['/tmp/c27s4-footcheck.lock', '/tmp/mochi-footcheck.lock']:
            stream = open(lock, 'a')
            trial.append(stream)
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        held = trial
    except BlockingIOError:
        for stream in trial:
            stream.close()
        assert time.monotonic() - start < a.lock_timeout, 'memory slot deadline'
        if time.monotonic() >= next_log:
            print('waiting for memory slot; neither lock retained', flush=True)
            next_log = time.monotonic() + 30
        time.sleep(.5)

print('acquired both memory locks', flush=True)
rows = []
schedule = [('control-a', a.control), ('candidate-a', a.candidate)]
if a.abba:
    schedule += [('candidate-b', a.candidate), ('control-b', a.control)]
try:
    for name, binary in schedule:
        target = out / name
        cmd = [sys.executable, '-B', str(Path(__file__).with_name('measure.py')),
               str(binary.resolve()), str(seed), str(target), '--timeout', str(a.timeout)]
        if a.at_boot:
            cmd.append('--at-boot')
        if a.mapped:
            cmd.append('--mapped')
        if a.land_mem_mb is not None:
            cmd += ['--land-mem-mb', str(a.land_mem_mb)]
        print('starting', name, flush=True)
        with (out / (name + '.log')).open('wb') as log:
            subprocess.run(cmd, cwd=repo, env=env, stdout=log, stderr=log,
                           timeout=2 * a.timeout + 60, check=True)
        d = json.loads((target / 'result.json').read_text())
        d['name'] = name
        d['saved_flags_sha256'] = digest(target / 'store/.mochi-flags')
        d['flags_lines'] = [line for line in (target / 'daemon.log').read_text().splitlines()
                            if 'flags table' in line or 'boot rows:' in line]
        assert d['store_unchanged'] and d['before_sha256'] == source
        if rows:
            ref = out / rows[0]['name']
            assert d['reply'] == rows[0]['reply'], 'reply metadata differ'
            assert (target / 'reply.bin').read_bytes() == (ref / 'reply.bin').read_bytes(), 'wire reply differs'
            assert (target / 'store/.mochi-flags').read_bytes() == (ref / 'store/.mochi-flags').read_bytes(), 'saved flags differ'
        rows.append(d)
        (out / 'results.json').write_text(json.dumps(rows, indent=2) + '\n')
        print(name, 'boot_s', round(d['boot_s'], 3), 'request_s', round(d['request_s'], 3),
              'peak_KiB', d['at_stop']['kib']['VmHWM'], flush=True)
    assert source == {name: digest(seed / '.mochi' / name) for name in source}, 'source changed'
    print('complete replies, headers, saved flags and raw stores match; mismatches 0', flush=True)
finally:
    for stream in held:
        stream.close()
