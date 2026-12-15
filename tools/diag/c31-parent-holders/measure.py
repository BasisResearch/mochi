"""Isolate stamp allocations; this is not the complete daemon/U budget gate.

Usage: measure.py PROBE SAVED_ROWS NEW_OUTPUT STORE [STORE ...]
Each STORE contains .mochi/objects and .mochi/log. All inputs are read-only;
only fresh directories under NEW_OUTPUT receive auxiliary cache files.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def main():
    if len(sys.argv) < 5:
        raise SystemExit(__doc__)
    probe, rows, out = (Path(x).resolve() for x in sys.argv[1:4])
    seeds = [Path(x).resolve()/'.mochi' for x in sys.argv[4:]]
    locks = []
    try:
        for path in ['/tmp/c27s4-footcheck.lock', '/tmp/mochi-footcheck.lock']:
            f = open(path, 'a')
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BaseException:
                f.close()
                raise
            locks.append(f)
    except BlockingIOError:
        for f in locks:
            f.close()
        raise SystemExit('fleet measurement lock occupied; no run started')
    out.mkdir(exist_ok=False)
    originals = {str(p): digest(p) for seed in seeds for p in [seed/'objects', seed/'log']}
    originals[str(rows)] = digest(rows)
    env = dict(os.environ, LEAN_NUM_THREADS='6')
    for key in ['MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_AUTO_UPGRADE', 'MOCHI_UPGRADED']:
        env.pop(key, None)
    result = dict(probe=str(probe), probe_sha256=digest(probe), inputs=originals, runs=[])
    for number, seed in enumerate(seeds):
        for mode in ['old', 'new', 'new', 'old']:
            case = out/f'{number}-{len(result["runs"])}-{mode}'
            case.mkdir()
            t0 = time.monotonic()
            p = subprocess.run([str(probe), mode, str(seed/'objects'), str(seed/'log'), str(rows)],
                               cwd=case, env=env, capture_output=True, check=True)
            (case/'stdout').write_bytes(p.stdout)
            (case/'stderr').write_bytes(p.stderr)
            text = p.stdout.decode()
            row = dict(seed=str(seed), mode=mode, wall_s=time.monotonic()-t0,
                       stamp_ms=int(re.search(r'wall_ms (\d+)', text)[1]),
                       VmHWM_kB=int(re.search(r'VmHWM:\s+(\d+)', text)[1]),
                       VmRSS_kB=int(re.search(r'VmRSS:\s+(\d+)', text)[1]), case=str(case))
            result['runs'].append(row)
            print(json.dumps(row), flush=True)
        cases = result['runs'][-4:]
        control = Path(cases[0]['case'])/'.mochi/footprint'
        for c in cases[1:]:
            for name in ['flat-parent', 'flat-parent-stamp-v2']:
                assert (control/name).read_bytes() == (Path(c['case'])/'.mochi/footprint'/name).read_bytes(), name
    assert all(digest(Path(p)) == h for p, h in originals.items()), 'input changed'
    result.update(mismatches=0, inputs_unchanged=True)
    (out/'results.json').write_text(json.dumps(result, indent=2)+'\n')
    print('mismatches 0; all input hashes unchanged', flush=True)

if __name__ == '__main__':
    main()
