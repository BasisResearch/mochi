#!/usr/bin/env python3
"""Compare complete small lands on immutable copies in five counterbalanced pairs."""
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


def same_file(left, right):
    with left.open('rb') as a, right.open('rb') as b:
        while True:
            x, y = a.read(1024*1024), b.read(1024*1024)
            if x != y:
                return False
            if not x:
                return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('before', 'head', 'seed', 'request', 'flags', 'out'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--before-change', type=int, required=True)
    parser.add_argument('--head-change', type=int, required=True)
    parser.add_argument('--fixture-change', type=int, required=True)
    parser.add_argument('--before-native', type=Path)
    parser.add_argument('--head-native', type=Path)
    parser.add_argument('--candidate', type=Path)
    parser.add_argument('--candidate-native', type=Path)
    args = parser.parse_args()
    paths = {name: getattr(args, name).resolve() for name in
             ('before', 'head', 'seed', 'request', 'flags', 'out')}
    if args.candidate:
        paths['candidate'] = args.candidate.resolve()
    out = paths['out']
    out.mkdir(parents=True, exist_ok=False)
    repo = Path(__file__).resolve().parents[3]
    replay = repo / 'tools/diag/c27-land-whole-rank/replay-timestamps.py'
    scheduler = replay.with_name('scheduler.py')
    env = dict(os.environ, LEAN_NUM_THREADS='6', PYTHONDONTWRITEBYTECODE='1')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHID_FOOTPRINT',
                'MOCHI_LEANFACTS', 'MOCHI_AUTO_UPGRADE'):
        env.pop(key, None)
    manifest = {
        'source_changes': {'before': args.before_change, 'head': args.head_change},
        'fixture_change': args.fixture_change,
        'provenance': 'Local rebuilt frozen ELFs; immutable full production-history clone; generated README edit.',
        'binary_sha256': {arm: sha(paths[arm]) for arm in ('before', 'head', 'candidate') if arm in paths},
        'request_sha256': sha(paths['request']), 'flags_sha256': sha(paths['flags']),
        'seed_sha256': {name: sha(paths['seed']/'.mochi'/name) for name in ('objects', 'log')},
        'order': [], 'runs': [], 'pairs': [], 'mismatches': 0,
        'note': 'Boot excluded; complete HTTP body forced. Normal forked loaded/hot planner, pool1. No production writes. CPU counters are sampled lower bounds.'}
    if bool(args.before_native) != bool(args.head_native):
        parser.error('provide both native manifests')
    if args.before_native:
        native = {arm: json.loads(path.read_text()) for arm, path in
                  (('before', args.before_native), ('head', args.head_native))}
        if args.candidate:
            assert args.candidate_native, 'candidate requires its native manifest'
            native['candidate'] = json.loads(args.candidate_native.read_text())
        keys = ('compiler_sha256', 'driver_sha256', 'leanc_sha256',
                'flags_sha256', 'object_producers')
        assert all(native['before'][k] == n[k] for k in keys for n in native.values())
        assert all(n['native_cache_disabled'] and n['exit'] == 0 for n in native.values())
        assert all(native[arm]['binary_sha256']['mochid'] == manifest['binary_sha256'][arm]
                   for arm in native)
        manifest['native_provenance'] = native
        manifest['compiler_control'] = 'all project objects rebuilt with identical compiler, driver and flags'
    else:
        manifest['compiler_control'] = 'unverified; local rebuild alone does not exclude mixed native caches'
    expected = None
    expected_directory = None
    if args.candidate:
        manifest['candidate_pairs'] = []
    for pair in range(1, 6):
        if args.candidate:
            order = ('before', 'head', 'candidate') if pair % 2 else ('candidate', 'head', 'before')
        else:
            order = ('before', 'head') if pair % 2 else ('head', 'before')
        rows = {}
        for arm in order:
            label = f'{pair}-{arm}'
            directory = out/label
            manifest['order'].append(label)
            print('START', label, flush=True)
            with (out/(label+'.launcher.log')).open('wb') as log:
                subprocess.run([sys.executable, str(replay), str(paths[arm]),
                                str(paths['seed']), str(paths['request']), str(directory),
                                '--flags', str(paths['flags']), '--sched', '--wait-flags'],
                               cwd=repo, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
            result = json.loads((directory/'result.json').read_text())
            req = result['requests']['0']
            receipt = req['receipt']
            if not result['ok']:
                raise RuntimeError(f'{label} did not land: {receipt}')
            assert result['flags_synchronized'], label
            assert receipt == {'ok': True, 'change': args.fixture_change+1,
                               'flags': ['clean'], 'exit': 0}, receipt
            assert result['seed_sha256'] == manifest['seed_sha256']
            assert result['request_sha256'] == manifest['request_sha256']
            assert result['binary_sha256'] == manifest['binary_sha256'][arm]
            assert (directory/'.mochi/log').stat().st_size > (paths['seed']/'.mochi/log').stat().st_size
            server = next(line for line in result['journal'] if 'mochid: request id=' in line)
            attempt = next(line for line in result['journal'] if 'mochid: attempt kind=' in line)
            for word in ('concurrent=1', 'replanned=0', 'outcome=answered'):
                assert word in server.split(), server
            assert 'gen=0' in attempt.split() and 'where=child' in attempt.split(), attempt
            signatures = {'reply': sha(directory/'reply-0.bin'),
                          **result['final_sha256'], 'flags': sha(directory/'.mochi-flags')}
            if expected is None:
                expected = signatures
                expected_directory = directory
            assert signatures == expected, (label, signatures, expected)
            for name in ('reply-0.bin', '.mochi/objects', '.mochi/log', '.mochi-flags'):
                assert same_file(directory/name, expected_directory/name), (label, name)
            with (directory/'scheduler.json').open('wb') as log:
                subprocess.run([sys.executable, str(scheduler), str(directory)],
                               env=env, stdout=log, check=True)
            scheduling = json.loads((directory/'scheduler.json').read_text())
            row = {'pair': pair, 'arm': arm, 'http_s': req['seconds'],
                   'plan_s': int(re.search(r'\bplan_ms=(\d+)', server)[1])/1000,
                   'server_s': int(re.search(r'\bms=(\d+)', server)[1])/1000,
                   'boot_s': result['boot_s'],
                   'peak_individual_rss_kib': max(p['rss_kib'] for p in result['processes'].values()),
                   'sampled_child_cpu_s': scheduling['child_sampled_cpu_s'],
                   'sampled_child_runqueue_wait_s': scheduling['child_sampled_runqueue_wait_s'],
                   'nice_observed': scheduling['nice_observed'],
                   'loadavg': scheduling['loadavg'], 'throttling': scheduling['throttling'],
                   'receipt': receipt, 'signatures': signatures,
                   'journal': result['journal'], 'result_directory': str(directory)}
            rows[arm] = row
            manifest['runs'].append(row)
            (out/'evidence.json').write_text(json.dumps(manifest, indent=2)+'\n')
            print(json.dumps(row), flush=True)
        ratios = {metric: rows['head'][metric]/rows['before'][metric] for metric in ('http_s', 'plan_s')}
        manifest['pairs'].append({'pair': pair, 'order': list(order), 'head_over_before': ratios})
        if args.candidate:
            manifest['candidate_pairs'].append({'pair':pair, 'order':list(order),
                'candidate_over_head':{metric:rows['candidate'][metric]/rows['head'][metric]
                                       for metric in ('http_s','plan_s')}})
        (out/'evidence.json').write_text(json.dumps(manifest, indent=2)+'\n')
    manifest['summary'] = {}
    manifest['complete_byte_comparisons'] = True
    for metric in ('http_s', 'plan_s'):
        manifest['summary'][metric] = {
            'before_median': statistics.median(r[metric] for r in manifest['runs'] if r['arm']=='before'),
            'head_median': statistics.median(r[metric] for r in manifest['runs'] if r['arm']=='head'),
            'paired_median_head_over_before': statistics.median(p['head_over_before'][metric] for p in manifest['pairs']),
            'head_wins': sum(p['head_over_before'][metric] < 1 for p in manifest['pairs'])}
    if args.candidate:
        manifest['candidate_summary'] = {}
        for metric in ('http_s','plan_s'):
            manifest['candidate_summary'][metric] = {
                'head_median':manifest['summary'][metric]['head_median'],
                'candidate_median':statistics.median(r[metric] for r in manifest['runs'] if r['arm']=='candidate'),
                'paired_median_candidate_over_head':statistics.median(
                    p['candidate_over_head'][metric] for p in manifest['candidate_pairs']),
                'candidate_wins':sum(p['candidate_over_head'][metric]<1 for p in manifest['candidate_pairs'])}
    assert all(sha(paths['seed']/'.mochi'/name)==value for name,value in manifest['seed_sha256'].items())
    assert all(sha(paths[arm])==value for arm,value in manifest['binary_sha256'].items())
    (out/'evidence.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(json.dumps(manifest['summary']), flush=True)
    print('five whole-RPC pairs; mismatches 0', flush=True)


if __name__ == '__main__':
    main()
