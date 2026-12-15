"""Serial cold-copy boot comparison; never opens a live store or drops global caches.

Usage: python3 compare.py SEED NEW_OUTPUT OLD_MOCHID NEW_MOCHID APPEND_DRIVER
The seed is read only. Both shared heavy-test locks are held only together.
"""
import fcntl
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import time

seed, out, old, new, appender = map(lambda s: Path(s).resolve(), sys.argv[1:])
out.mkdir(exist_ok=False)
env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G')
for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHID_FOOTPRINT', 'MOCHI_AUTO_UPGRADE'):
    env.pop(key, None)
results = []


def raw_hash(store):
    return {s: hashlib.sha256((store/'.mochi'/s).read_bytes()).hexdigest()
            for s in ('objects', 'log')}


def clone(source, dest):
    dest.mkdir()
    subprocess.run(['cp', '-a', '--reflink=always', str(source/'.mochi'), str(dest)], check=True)
    (dest/'.mochi/remote').unlink(missing_ok=True)


def cold(store):
    # Each case has its own inodes. Evict only our private regular file pages.
    for p in (store/'.mochi').rglob('*'):
        if p.is_file():
            with p.open('rb') as stream:
                os.posix_fadvise(stream.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)


def boot(label, binary, store, replies=True):
    log = out/(label+'.log')
    before = raw_hash(store)
    cold(store)
    load = os.getloadavg()
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        port = s.getsockname()[1]
    command = [str(binary), 'serve', '--footprint', '--hot', '--plan-pool', '1',
               '--port', str(port)]
    t0 = time.monotonic()
    with log.open('wb') as stream:
        p = subprocess.Popen(command, cwd=store, env=env, stdout=stream, stderr=stream)
        try:
            while 'ready on' not in log.read_text():
                assert p.poll() is None and time.monotonic()-t0 < 240, log.read_text()
                time.sleep(.03)
            wall = time.monotonic()-t0
            status = Path(f'/proc/{p.pid}/status').read_text()
            rss = {k: int(v) for k,v in re.findall(r'^(VmRSS|VmHWM):\s+(\d+)', status, re.M)}
            answers = []
            if replies:
                for route in ('files', 'raw/README.md', 'change/1', 'changes?limit=3'):
                    c = http.client.HTTPConnection('127.0.0.1', port, timeout=180)
                    c.request('GET', '/api/forge/'+route)
                    r = c.getresponse()
                    data = r.read()
                    assert r.status == 200, (route, r.status, data)
                    body = out/(label+'-'+route.replace('/','_').replace('?','_')+'.body')
                    body.write_bytes(data)
                    answers.append(dict(route=route, status=r.status, headers=r.getheaders(),
                                        bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                                        body=str(body)))
                    c.close()
            text = log.read_text()
            row = dict(label=label, command=command, wall_s=wall, load=load,
                       boot_ms=int(re.search(r'footprint; boot (\d+) ms',text)[1]),
                       rss_kib=rss, answers=answers,
                       phases=[s for s in text.splitlines() if 'phase ' in s or 'flat prefix' in s],
                       raw_before=before)
        finally:
            p.terminate()
            try:
                p.wait(timeout=10)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
    row['raw_after'] = raw_hash(store)
    assert row['raw_before'] == row['raw_after']
    results.append(row)
    (out/'results.json').write_text(json.dumps(results, indent=2)+'\n')
    print({k:row[k] for k in ('label','wall_s','boot_ms','rss_kib')}, flush=True)
    return row


locks = []
while not locks:
    trial = []
    try:
        for name in ('/tmp/c27s4-footcheck.lock','/tmp/mochi-footcheck.lock'):
            stream = open(name, 'a')
            trial.append(stream)
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        locks = trial
    except BlockingIOError:
        for stream in trial:
            stream.close()
        print('waiting for shared copy-test locks', flush=True)
        time.sleep(10)

initial = raw_hash(seed)
prime = out/'prime'
clone(seed, prime)
boot('prime', old, prime, False)
appended = out/'appended'
subprocess.run([str(appender), str(prime), str(appended)], env=env, check=True,
               stdout=(out/'append.log').open('wb'), stderr=subprocess.STDOUT)
subprocess.run(['cp','-a','--reflink=always',str(prime/'.mochi/footprint'),str(appended/'.mochi')], check=True)
ref = None
for label, binary in [('old-A1',old),('new-B1',new),('new-B2',new),('old-A2',old)]:
    case = out/label
    clone(appended, case)
    row = boot(label, binary, case)
    answer = [(x['route'],x['status'],x['headers'],x['sha256']) for x in row['answers']]
    if ref is None:
        ref = answer
    assert answer == ref, label
    if label == 'new-B1':
        deployed = out/'new-after-deploy'
        clone(case, deployed)
        hit = boot('new-after-deploy', new, deployed)
        assert [(x['route'],x['status'],x['headers'],x['sha256']) for x in hit['answers']] == ref
        assert any('boot cache flat prefix: reused;' in s for s in hit['phases'])
assert raw_hash(seed) == initial
print('paired cold-copy boots and complete replies; mismatches 0', flush=True)
