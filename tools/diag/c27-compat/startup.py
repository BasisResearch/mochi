"""Alternate two native daemons; measure initialized empty-input exec, not store replay."""
import argparse, hashlib, json, os, statistics, subprocess, time
from pathlib import Path
p = argparse.ArgumentParser()
p.add_argument('before', type=Path)
p.add_argument('after', type=Path)
p.add_argument('--pairs', type=int, default=12)
a = p.parse_args()
bins = [a.before.resolve(), a.after.resolve()]
rows = []
with open(os.devnull, 'wb') as sink:
    for pair in range(a.pairs):
        for arm in ([0, 1] if pair % 2 == 0 else [1, 0]):
            start = time.monotonic_ns()
            child = subprocess.Popen([str(bins[arm])], stdin=subprocess.DEVNULL,
                                     stdout=sink, stderr=sink,
                                     env={**os.environ, 'LEAN_NUM_THREADS': '6'})
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
            rows.append(dict(arm=arm, pair=pair, exit=child.returncode,
                             elapsed_ms=(time.monotonic_ns()-start)/1e6,
                             peak_kib=usage.ru_maxrss,
                             user_s=usage.ru_utime, system_s=usage.ru_stime))
assert len({r['exit'] for r in rows}) == 1
print(json.dumps(dict(binaries=[dict(path=str(b), bytes=b.stat().st_size,
                                    sha256=hashlib.sha256(b.read_bytes()).hexdigest()) for b in bins],
                      rows=rows, summary=[dict(arm=i,
                          median_ms=statistics.median(r['elapsed_ms'] for r in rows if r['arm']==i),
                          median_peak_kib=statistics.median(r['peak_kib'] for r in rows if r['arm']==i))
                          for i in range(2)]), indent=2))
