#!/usr/bin/env python3
"""Serial private-copy memory curve. No production endpoint is used here.

Private memory is the maximum sampled Private_Clean+Private_Dirty (250 ms).
VmHWM includes shared pages and is kept separately. A cap refusal is a lower
bound on the private peak, not a successfully measured uncapped completion.
"""
import argparse
import filecmp
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPLAY = HERE.parent / 'c27-land-whole-rank/replay-timestamps.py'


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def summarize(out, seed, cap):
    result = json.loads((out/'result.json').read_text())
    processes = result['processes']
    parent = min(processes, key=lambda pid: processes[pid]['start_ticks'])
    children = {pid: row for pid, row in processes.items() if pid != parent}
    requests = list(result['requests'].values())
    assert len(requests) == 1
    req = requests[0]
    log = (out/'daemon.log').read_text()
    memory_refusal = ('memory cap' in req.get('receipt', {}).get('failure', '') and
                      'NOT the memory cap' not in log and 'did not decode' not in log)
    unchanged = all(filecmp.cmp(out/'.mochi'/n, seed/'.mochi'/n, shallow=False)
                    for n in ['objects','log'])
    if memory_refusal:
        assert unchanged and not result['ok']
    elif not result['ok']:
        raise RuntimeError('unexpected refusal or replay failure: '+str(out))
    return dict(output=str(out), cap_mib=cap, landed=result['ok'], memory_refusal=memory_refusal,
                store_unchanged=unchanged, private_peak_is_sampled_lower_bound=True,
                child_private_peak_kib=max((r.get('private_kib',0) for r in children.values()),default=0),
                child_rss_hwm_kib=max((r.get('rss_kib',0) for r in children.values()),default=0),
                parent_rss_hwm_kib=processes[parent]['rss_kib'],
                seconds=req['seconds'], receipt=req.get('receipt'),
                binary_sha256=result['binary_sha256'], request_sha256=result['request_sha256'],
                final_sha256=result['final_sha256'], reply_sha256=sha(out/'reply-0.bin'))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('binary',type=Path)
    ap.add_argument('seed',type=Path)
    ap.add_argument('requests',type=Path)
    ap.add_argument('out',type=Path)
    ap.add_argument('--counts',type=int,nargs='+',default=[100,500,1223,3000])
    ap.add_argument('--cap-mib',type=int,default=3222)
    ap.add_argument('--require-fit',type=int,nargs='*',default=[])
    ap.add_argument('--reference',type=Path,help='Another completed curve root; compare every successful pair literally')
    a=ap.parse_args()
    binary,seed,requests,out=(p.resolve() for p in [a.binary,a.seed,a.requests,a.out])
    out.mkdir(parents=True,exist_ok=False)
    result=dict(binary=str(binary),binary_sha256=sha(binary),seed_sha256={n:sha(seed/'.mochi'/n) for n in ['objects','log']},rows=[])
    for n in a.counts:
        target=out/str(n)
        request=requests/f'import-{n}.request.bin'
        command=[sys.executable,str(REPLAY),str(binary),str(seed),str(request),str(target),'--mem-mb',str(a.cap_mib)]
        with (out/f'{n}.log').open('wb') as stream:
            subprocess.run(command,stdout=stream,stderr=subprocess.STDOUT,check=True)
        row=summarize(target,seed,a.cap_mib);row['new_files']=n
        if a.reference and row['landed']:
            ref=a.reference.resolve()/str(n)
            if (ref/'result.json').exists() and json.loads((ref/'result.json').read_text()).get('ok'):
                equality={name:filecmp.cmp(target/name,ref/name,shallow=False) for name in ['reply-0.bin','.mochi/objects','.mochi/log']}
                assert all(equality.values()),equality
                row['literal_equality']=equality
        result['rows'].append(row)
        (out/'curve.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(row),flush=True)
        if n in a.require_fit and not row['landed']:
            raise RuntimeError(f'required {n}-file import did not fit')
    assert result['seed_sha256']=={n:sha(seed/'.mochi'/n) for n in ['objects','log']}

if __name__=='__main__':main()
