"""Actual-worker deadline regressions, with optional read-only production fixture.
python3 tools/remote/replan_deadline/run.py NEW_OUT [--binary CHECK] [--fixture COPY]
"""
import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('out', type=Path)
p.add_argument('--binary', type=Path)
p.add_argument('--fixture', type=Path)
a = p.parse_args()
a.out = a.out.resolve()
a.out.mkdir(parents=True, exist_ok=False)
if a.binary is None:
    subprocess.run([sys.executable, str(Path(__file__).with_name('build.py')), str(a.out/'native')], check=True)
    a.binary = a.out/'native/check'
a.binary = a.binary.resolve()
sha = lambda p: hashlib.file_digest(p.open('rb'), 'sha256').hexdigest()
rows = []
cases = [('lane', [], 0), ('no-child', ['no-child'], 0), ('prefix', ['prefix'], 0), ('parent', ['parent'], 0), ('handoff', ['handoff'], 0), ('memory', ['memory'], 0), ('queue', ['queue'], 0)]
if a.fixture:
    a.fixture = a.fixture.resolve()
    original = {f: sha(a.fixture/'.mochi'/f) for f in ['objects', 'log']}
    cases += [(x, [x], 0) for x in ['production-normal', 'production-cap']]
locks = [open(x, 'a') for x in ['/tmp/c27s4-footcheck.lock', '/tmp/mochi-footcheck.lock']]
while True:
    held = []
    try:
        for lock in locks:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            held.append(lock)
        break
    except BlockingIOError:
        for lock in held:
            fcntl.flock(lock, fcntl.LOCK_UN)
        time.sleep(5)
for name, args, expected in cases:
    work = a.out/name
    (work/'.mochi').mkdir(parents=True)
    for f in ['objects', 'log']:
        if name.startswith('production-'):
            subprocess.run(['cp', '--reflink=auto', str(a.fixture/'.mochi'/f), str(work/'.mochi'/f)], check=True)
        else:
            (work/'.mochi'/f).write_bytes(b'')
    before = {f: sha(work/'.mochi'/f) for f in ['objects', 'log']}
    def limit():
        if name == 'no-child':
            resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
    start = time.monotonic()
    with (work/'run.log').open('wb') as log:
        proc = subprocess.run([str(a.binary), *args], cwd=work, stdout=log, stderr=log,
                              preexec_fn=limit, timeout=600 if name.startswith('production-') else 120 if name == 'parent' else 15)
    unchanged = all(sha(work/'.mochi'/f) == h for f,h in before.items())
    row = dict(test=name, exit=proc.returncode, expected=expected,
               wall_s=time.monotonic()-start, raw_unchanged=unchanged,
               server_effect=(work/'must-not-run').exists())
    rows.append(row)
    (a.out/'report.json').write_text(json.dumps(rows, indent=2)+'\n')
    print(row, flush=True)
    assert proc.returncode == expected and unchanged and not row['server_effect'], row
if a.fixture:
    assert all(sha(a.fixture/'.mochi'/f) == h for f,h in original.items())
print('PASS deadline regressions; refused requests leave objects/log/server effects unchanged')
