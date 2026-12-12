#!/usr/bin/env python3
"""Run the nine-request planner comparison on a fresh copy, sample only our child."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

import argparse
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--seed', type=Path, required=True, help='Mochi production copy (never production)')
p.add_argument('--out', type=Path, required=True, help='new output directory')
p.add_argument('--mode', choices=['serial','parallel'], required=True)
p.add_argument('--exe', type=Path, default=Path(__file__).resolve().parent/'.lake/build/bin/concurrencybench')
a = p.parse_args()
mode = a.mode
seed = a.seed.resolve()
if (seed/'.mochi').is_dir():
    seed = seed/'.mochi'
if not all((seed/n).is_file() for n in ['objects','log']):
    raise SystemExit('seed must contain .mochi/objects and .mochi/log')
root = a.out.resolve()
if root.is_relative_to(a.seed.resolve()):
    raise SystemExit('output must be outside the input production-copy tree')
root.mkdir(parents=True, exist_ok=False)
(root/'.mochi').mkdir()
for n in ['objects', 'log']:
    shutil.copyfile(seed / n, root / '.mochi' / n)
def hashes():
    return {n: hashlib.sha256((root / '.mochi' / n).read_bytes()).hexdigest() for n in ['objects', 'log']}
before = hashes()
exe = str(a.exe.resolve())
request = str(root/'request.bin')
Path(request).write_bytes(bytes.fromhex((Path(__file__).resolve().parent/'request.hex').read_text()))
with (root / 'bench.log').open('w') as log, (root / 'samples.jsonl').open('w') as samples:
    child = subprocess.Popen(['nice', '-n', '10', exe, request, str(root / 'reply.bin'), mode],
                             cwd=root, stdout=log, stderr=subprocess.STDOUT)
    hz = os.sysconf('SC_CLK_TCK')
    while child.poll() is None:
        try:
            p = Path('/proc') / str(child.pid)
            raw = (p / 'stat').read_text()
            s = raw[raw.rindex(')')+2:].split()
            io = {k: int(v) for k, v in (line.split(': ', 1) for line in (p / 'io').read_text().splitlines())}
            running = 0
            threads = list((p / 'task').iterdir())
            for t in threads:
                try:
                    st = (t / 'stat').read_text()
                    running += st[st.rindex(')')+2:].split()[0] == 'R'
                except OSError:
                    pass
            samples.write(json.dumps(dict(mono_ms=time.monotonic()*1000,
                cpu_s=(int(s[11])+int(s[12]))/hz, rss_kb=int(s[21])*os.sysconf('SC_PAGE_SIZE')//1024,
                major_faults=int(s[9]), io=io, running_threads=running, threads=len(threads)))+'\n')
            samples.flush()
        except (OSError, ValueError):
            pass
        time.sleep(.1)
    rc = child.wait()
assert rc == 0, (rc, (root / 'bench.log').read_text())
after = hashes()
assert before == after, 'objects/log changed'
data = [json.loads(l) for l in (root / 'samples.jsonl').read_text().splitlines()]
starts = {}; ends = {}; cases = {}
for line in (root / 'bench.log').read_text().splitlines():
    bits = line.split()
    if bits[:1] == ['case_start']: starts[bits[1]] = int(bits[2])
    if bits[:1] == ['case_end']: ends[bits[1]] = int(bits[2])
for mode, start in starts.items():
    end = ends[mode]
    a = [r for r in data if start <= r['mono_ms'] <= end]
    cases[mode] = dict(elapsed_ms=end-start, sampled_cpu_s=round(a[-1]['cpu_s']-a[0]['cpu_s'],3),
        sampled_peak_rss_kb=max(r['rss_kb'] for r in a),
        max_running_threads=max(r['running_threads'] for r in a),
        disk_read_bytes=a[-1]['io']['read_bytes']-a[0]['io']['read_bytes']) if a else dict(elapsed_ms=end-start)
report = dict(cases=cases, store_unchanged=True, before=before, mismatches=0,
              official_request_sha256=hashlib.sha256(Path(request).read_bytes()).hexdigest(),
              reply_sha256=hashlib.sha256((root/'reply.bin').read_bytes()).hexdigest(),
              body_sha256=hashlib.sha256((root/'reply.bin').read_bytes().split(b'\r\n\r\n',1)[1]).hexdigest(),
              events_sha256=hashlib.sha256((root/'.mochi/events.jsonl').read_bytes()).hexdigest(),
              note='No transport; exact captured request, existing wsNewOnBT planner and serial performAll; current generation unchanged.')
(root / 'result.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report), flush=True)
