#!/usr/bin/env python3
"""Measure child planning serially, verifying the resulting canonical batch.

The 3,000-file run uses a diagnostic 8,192 MiB cap to obtain a completed peak;
smaller controls retain 3,222 MiB. Neither setting changes daemon policy.
By default the private daemon stops after the complete batch append, so slow
post-plan publication cannot obscure planning memory. This does not claim an
HTTP acknowledgement. --wait-publication retains the ordinary full RPC.
"""
import argparse
import json
from pathlib import Path
import runpy
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
helpers = runpy.run_path(str(HERE.parent / 'c27-land-memory/measure.py'))
sha = helpers['sha']


def summarize(out, seed, cap):
    result = json.loads((out/'result.json').read_text())
    journal = (out/'daemon.log').read_text()
    match = re.search(r'foot: agent:land planned by .* in (\d+) ms \(child=true\)',journal)
    loaded_match = re.search(r'attempt kind=agent:land [^\n]*? plan_ms=(\d+)',journal)
    appended = all((out/'.mochi'/n).stat().st_size > (seed/'.mochi'/n).stat().st_size
                   for n in ['objects','log'])
    planned = result.get('planned_batch_observed', False) or result.get('ok', False) or (match is not None and appended)
    if not planned:
        row = helpers['summarize'](out, seed, cap)
        row['planner_completed'] = False
        row['api_reply_received'] = any(r.get('http') is not None for r in result['requests'].values())
        row['api_landing_acknowledged'] = bool(result.get('ok'))
        return row
    # Literal prefix checks use bounded buffers. The official Lean frame/object
    # decoders below validate the whole appended object and both log records.
    tails = []
    for name in ['objects','log']:
        target = out/f'delta-{name}.bin'
        with (seed/'.mochi'/name).open('rb') as before, (out/'.mochi'/name).open('rb') as after:
            while chunk := before.read(1024*1024):
                assert after.read(len(chunk)) == chunk, f'{name}: old prefix changed'
            with target.open('wb') as tail:
                while chunk := after.read(1024*1024):
                    tail.write(chunk)
        tails.append(target)
    checker = HERE/'.lake/build/bin/native_land_delta_check'
    verified = subprocess.run([str(checker),*map(str,tails)],capture_output=True,text=True,check=True)
    assert 'mismatches 0' in verified.stdout, verified.stdout
    (out/'delta-check.log').write_text(verified.stdout)
    for tail in tails:
        tail.unlink()
    processes = result['processes']
    parent = min(processes, key=lambda pid: processes[pid]['start_ticks'])
    children = [v for pid,v in processes.items() if pid != parent]
    assert children, 'no planner child was sampled'
    req = result['requests'].get('0',{})
    return dict(output=str(out),cap_mib=cap,planner_completed=True,memory_refusal=False,
                canonical_batch_verified=True,delta_verifier=verified.stdout.strip(),
                api_reply_received=any(r.get('http') is not None for r in result['requests'].values()),
                api_landing_acknowledged=bool(result.get('ok')),receipt=req.get('receipt',{}),
                publication_intentionally_stopped=result.get('publication_intentionally_stopped',False),
                private_peak_is_sampled_lower_bound=True,
                child_private_peak_kib=max(v.get('private_kib',0) for v in children),
                child_rss_hwm_kib=max(v.get('rss_kib',0) for v in children),
                parent_rss_hwm_kib=processes[parent]['rss_kib'],
                request_seconds=req.get('seconds',result['elapsed_s']-result['boot_s']),
                plan_ms=int(match[1]) if match else int(loaded_match[1]) if loaded_match else None,
                plan_observed_after_boot_s=result.get('plan_observed_after_boot_s'),
                batch_last_growth_after_boot_s=result.get('batch_last_growth_after_boot_s'),
                flags_extended_after_boot_s=result.get('flags_extended_after_boot_s'),
                flags_main_count=result.get('flags_main_count'),
                binary_sha256=result['binary_sha256'],request_sha256=result['request_sha256'],
                final_sha256=result['final_sha256'])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('binary', type=Path)
    ap.add_argument('seed', type=Path)
    ap.add_argument('requests', type=Path)
    ap.add_argument('out', type=Path)
    ap.add_argument('--corpus', required=True, choices=['prod', 'cove'])
    ap.add_argument('--cap-mib', type=int, help='Explicit unchanged cap for every count, including 3,000')
    ap.add_argument('--loaded', action='store_true', help='Use loaded mode and wait for each ordinary RPC')
    ap.add_argument('--counts', type=int, nargs='+', default=[100, 500, 1223, 3000])
    ap.add_argument('--flags', type=Path, help='Unmodified saved flags matching the canonical seed log')
    ap.add_argument('--wait-publication', action='store_true', help='Wait for the full HTTP acknowledgement')
    ap.add_argument('--publication-grace-s', type=float, default=0,
                    help='Allow an ordinary reply after batch append before stopping the private daemon')
    a = ap.parse_args()
    binary, seed, requests, out = (p.resolve() for p in
                                    [a.binary, a.seed, a.requests, a.out])
    out.mkdir(parents=True, exist_ok=False)
    result = dict(corpus=a.corpus,daemon_mode='loaded' if a.loaded else 'mapped',counts_are='total workspace files',
                  binary_sha256=sha(binary),
                  seed_sha256={n: sha(seed/'.mochi'/n) for n in ['objects', 'log']}, rows=[])
    if a.flags:
        result['flags_sha256'] = sha(a.flags.resolve())
    for count in a.counts:
        assert count in [100, 500, 1223, 3000]
        cap = a.cap_mib if a.cap_mib is not None else 8192 if count == 3000 else 3222
        target = out / str(count)
        request = requests / f'{a.corpus}-{count}.request.bin'
        command = [sys.executable, str(HERE/'replay.py'), str(binary), str(seed),
                   str(request), str(target), '--mem-mb', str(cap)]
        if a.flags:
            command += ['--flags', str(a.flags.resolve())]
        if a.loaded:
            command += ['--loaded']
        elif not a.wait_publication:
            command += ['--stop-after-planned-batch','--publication-grace-s',str(a.publication_grace_s)]
        with (out/f'{count}.log').open('wb') as log:
            subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True)
        row = summarize(target, seed, cap)
        row['total_workspace_files'] = count
        result['rows'].append(row)
        (out/'curve.json').write_text(json.dumps(result, indent=2)+'\n')
        print(json.dumps(row), flush=True)
        if a.cap_mib is not None and not row['api_landing_acknowledged']:
            raise RuntimeError(f'required {count}-file landing did not fit/complete at {cap} MiB')
        if count == 1223 and not row['planner_completed']:
            raise RuntimeError('required 1,223-file landing did not fit')
    assert result['seed_sha256'] == {n: sha(seed/'.mochi'/n) for n in ['objects', 'log']}


if __name__ == '__main__':
    main()
