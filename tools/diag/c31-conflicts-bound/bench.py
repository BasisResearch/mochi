"""Measure local conflicts on private reflink clones, serially under a 4 GiB cgroup.

Linux/systemd user manager and GNU time are required. Raw store hashes and the
literal reply are checked after each successful run. A cold run has no saved
flags; raw-cold also has no saved footprint tables. No global page cache is
flushed. The seed is read only.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

case_names = ['old-cold-json', 'old-cached-json', 'new-cold-json', 'new-cached-json',
              'new-raw-cold-json', 'new-corrupt-flags-json', 'new-cached-text']
p = argparse.ArgumentParser(description=__doc__)
for name in ['seed', 'new', 'old', 'out', 'flags', 'reference']:
    p.add_argument('--'+name, type=Path, required=True)
p.add_argument('--old-timeout', type=int, default=180)
p.add_argument('--cases', nargs='+', choices=case_names, default=case_names)
p.add_argument('--text-reference', type=Path)
a = p.parse_args()
a.out.mkdir(parents=True, exist_ok=False)
for name in ['seed', 'new', 'old', 'out', 'flags', 'reference']:
    setattr(a, name, getattr(a, name).resolve())

def hashes(root):
    return {name: hashlib.file_digest((root/'.mochi'/name).open('rb'), 'sha256').hexdigest()
            for name in ['objects', 'log']}

def locks():
    while True:
        held = []
        try:
            for name in ['/tmp/c27s4-footcheck.lock', '/tmp/mochi-footcheck.lock']:
                fd = open(name, 'a')
                held.append(fd)
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return held
        except BlockingIOError:
            for fd in held:
                fd.close()
            time.sleep(1)

rows = []
seed_hashes = hashes(a.seed)
for label, binary, saved, raw, text, limit in [
    ('old-cold-json', a.old, False, False, False, a.old_timeout),
    ('old-cached-json', a.old, True, False, False, a.old_timeout),
    ('new-cold-json', a.new, False, False, False, 240),
    ('new-cached-json', a.new, True, False, False, 240),
    ('new-raw-cold-json', a.new, False, True, False, 240),
    ('new-corrupt-flags-json', a.new, False, False, False, 240),
    ('new-cached-text', a.new, True, False, True, 240),
]:
    if label not in a.cases:
        continue
    d = a.out/label
    d.mkdir()
    subprocess.run(['cp', '-a', '--reflink=always', str(a.seed), str(d/'store')], check=True)
    root = d/'store'
    for name in ['.mochi/remote', '.mochi/lock', '.mochi-flags']:
        (root/name).unlink(missing_ok=True)
    if saved:
        shutil.copyfile(a.flags, root/'.mochi-flags')
    if label == 'new-corrupt-flags-json':
        (root/'.mochi-flags').write_text('corrupt saved flags\n')
    if raw:
        shutil.rmtree(root/'.mochi/footprint')
    cmd = [shutil.which('systemd-run'), '--user', '--quiet', '--wait', '--pipe', '--collect',
           '--unit=mochi-conflicts-bound-p5-'+str(os.getpid())+'-'+label,
           '-p', 'MemoryMax=4G', '-p', 'MemorySwapMax=0', '-p', 'Nice=10',
           '-p', 'RuntimeMaxSec='+str(limit+15), '--working-directory='+str(root),
           shutil.which('time'), '-v', '-o', str(d/'time'),
           shutil.which('timeout'), '--signal=TERM', '--kill-after=5', str(limit),
           shutil.which('env'), '-u', 'MOCHI_REMOTE', '-u', 'MOCHI_TOKEN',
           '-u', 'MOCHI_AUTO_UPGRADE', '-u', 'MOCHI_UPGRADED', '-u', 'MOCHI_MAPPED',
           'LEAN_NUM_THREADS=6', 'MOCHI_NO_MIRROR=1', str(binary), 'conflicts']
    if not text:
        cmd.append('--json')
    held = locks()
    try:
        start = time.monotonic()
        with (d/'out').open('wb') as out, (d/'err').open('wb') as err:
            result = subprocess.run(cmd, stdout=out, stderr=err)
        elapsed = time.monotonic()-start
    finally:
        for fd in held:
            fd.close()
    timing = (d/'time').read_text() if (d/'time').exists() else ''
    peak = re.search(r'Maximum resident set size \(kbytes\): (\d+)', timing)
    journal = subprocess.run(['journalctl', '--user', '--no-pager', '-u',
                              'mochi-conflicts-bound-p5-'+str(os.getpid())+'-'+label+'.service'],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout
    (d/'journal.txt').write_bytes(journal)
    row = {'label': label, 'command': cmd, 'exit': result.returncode,
           'binary_sha256': hashlib.file_digest(binary.open('rb'), 'sha256').hexdigest(),
           'wall_s': elapsed, 'peak_rss_kib': int(peak[1]) if peak else None,
           'store_unchanged': hashes(root) == seed_hashes,
           'reply_bytes': (d/'out').stat().st_size,
           'reply_sha256': hashlib.file_digest((d/'out').open('rb'), 'sha256').hexdigest()}
    if not text and result.returncode in [0, 4]:
        row['reply_equal_loaded_reference'] = (d/'out').read_bytes() == a.reference.read_bytes()
    if text and a.text_reference:
        row['reply_equal_loaded_reference'] = (d/'out').read_bytes() == a.text_reference.read_bytes()
    if result.returncode not in [0, 4]:
        row['failure_kind'] = ('oom-kill' if b"result 'oom-kill'" in journal else
                               'timeout' if result.returncode == 124 else 'process-exit')
    rows.append(row)
    (a.out/'results.json').write_text(json.dumps({'seed_hashes': seed_hashes, 'rows': rows}, indent=2)+'\n')
    print(json.dumps(row), flush=True)
    assert row['store_unchanged'], label
    if label.startswith('new-'):
        assert result.returncode in [0, 4], label
        if not text or a.text_reference:
            assert row['reply_equal_loaded_reference'], label
assert hashes(a.seed) == seed_hashes
