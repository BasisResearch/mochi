#!/usr/bin/env python3
"""Five counterbalanced resolve pairs on immutable private store/request bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def same(a, b):
    with a.open('rb') as left, b.open('rb') as right:
        while True:
            x, y = left.read(1048576), right.read(1048576)
            if x != y:
                return False
            if not x:
                return True


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ('before', 'after', 'seed', 'request', 'flags', 'metadata', 'out'):
        ap.add_argument(name, type=Path)
    ap.add_argument('--source-head', type=int, required=True)
    ap.add_argument('--mode', choices=['loaded', 'mapped'], default='loaded')
    args = ap.parse_args()
    paths = {key: getattr(args, key).resolve() for key in
             ('before', 'after', 'seed', 'request', 'flags', 'metadata', 'out')}
    out = paths['out']
    out.mkdir(parents=True, exist_ok=False)
    root = Path(__file__).resolve().parents[3]
    replay = root/'tools/diag/c27-land-whole-rank/replay-timestamps.py'
    env = dict(os.environ, LEAN_NUM_THREADS='6', PYTHONDONTWRITEBYTECODE='1')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHID_FOOTPRINT', 'MOCHI_LEANFACTS', 'MOCHI_AUTO_UPGRADE'):
        env.pop(key, None)
    metadata = json.loads(paths['metadata'].read_text())
    result = dict(source_head=args.source_head, mode=args.mode,
                  provenance='Locally rebuilt frozen ELFs. Production history pulled at source head; real two-author private conflict and native client request. No production writes.',
                  fixture=metadata, binaries={arm: sha(paths[arm]) for arm in ('before', 'after')},
                  seed={name: sha(paths['seed']/'.mochi'/name) for name in ('objects', 'log')},
                  request=sha(paths['request']), flags=sha(paths['flags']), order=[], runs=[], pairs=[], mismatches=0)
    reference = None
    reference_dir = None
    for pair in range(1, 6):
        arms = ('before', 'after') if pair % 2 else ('after', 'before')
        rows = {}
        for arm in arms:
            label = f'{pair}-{arm}'
            directory = out/label
            result['order'].append(label)
            print('START', label, flush=True)
            with (out/(label+'.launcher.log')).open('wb') as log:
                subprocess.run([sys.executable, str(replay), str(paths[arm]), str(paths['seed']),
                                str(paths['request']), str(directory), '--flags', str(paths['flags']),
                                '--mode', args.mode, '--hard-ms', '600000', '--wait-flags', '--no-private-sample'],
                               cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
            data = json.loads((directory/'result.json').read_text())
            req = data['requests']['0']
            receipt = req['receipt']
            assert data['ok'] and data['flags_synchronized'], (label, receipt)
            assert receipt == dict(ok=True, change=metadata['data_main']+1, flags=['clean'], exit=0,
                                   resolved=metadata['ids'], open=[]), (label, receipt)
            assert data['seed_sha256'] == result['seed'] and data['request_sha256'] == result['request']
            assert data['binary_sha256'] == result['binaries'][arm]
            journal = next(line for line in data['journal'] if 'mochid: request id=' in line)
            words = ('concurrent=1', 'replanned=0', 'outcome=answered') if args.mode == 'loaded' else ('concurrent=1', 'outcome=answered')
            for word in words:
                assert word in journal.split(), journal
            signatures = dict(reply=sha(directory/'reply-0.bin'), flags=sha(directory/'.mochi-flags'), **data['final_sha256'])
            if reference is None:
                reference, reference_dir = signatures, directory
            assert signatures == reference, (label, signatures, reference)
            for name in ('reply-0.bin', '.mochi-flags', '.mochi/objects', '.mochi/log'):
                assert same(directory/name, reference_dir/name), (label, name)
            plan = re.search(r'\bplan_ms=(\d+)', journal)
            if plan is None:
                plan = re.search(r'planned by planSharedLand in (\d+) ms', '\n'.join(data['journal']))
            assert plan is not None, (label, data['journal'])
            row = dict(pair=pair, arm=arm, http_s=req['seconds'],
                       plan_s=int(plan[1])/1000,
                       boot_s=data['boot_s'],
                       peak_individual_rss_kib=data['waited_peak_rss_kib'],
                       sampled_peak_individual_rss_kib=max((p['rss_kib'] for p in data['processes'].values()), default=None),
                       receipt=receipt, signatures=signatures, journal=data['journal'], directory=str(directory))
            result['runs'].append(row)
            rows[arm] = row
            (out/'evidence.json').write_text(json.dumps(result, indent=2)+'\n')
            print(json.dumps(row), flush=True)
            # Retain exact appended bytes; discard redundant multi-MB data copies.
            for name in ('objects', 'log'):
                with (directory/'.mochi'/name).open('rb') as stream:
                    stream.seek((paths['seed']/'.mochi'/name).stat().st_size)
                    (directory/('appended-'+name+'.bin')).write_bytes(stream.read())
                if directory != reference_dir:
                    (directory/'.mochi'/name).unlink()
        result['pairs'].append(dict(pair=pair, order=list(arms),
                                    after_over_before={metric: rows['after'][metric]/rows['before'][metric]
                                                       for metric in ('http_s', 'plan_s')}))
    result['medians'] = {arm: {metric: statistics.median(r[metric] for r in result['runs'] if r['arm'] == arm)
                               for metric in ('http_s', 'plan_s', 'peak_individual_rss_kib')}
                         for arm in ('before', 'after')}
    (out/'evidence.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result['medians'], indent=2), flush=True)
    print('5 alternating pairs; mismatches 0', flush=True)


if __name__ == '__main__':
    main()
