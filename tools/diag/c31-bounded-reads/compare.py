"""Check complete HTTP replies and the measured mapped working-set bound.

Usage: compare.py COLD/result.json CACHED/result.json OUT.json ORACLE/result.json ...
All oracles must use loaded mode. Later oracle runs supersede earlier queries
of the same kind (for example, a different change-detail query).
"""
import json
from pathlib import Path
import sys

cold_path, cached_path, output, *oracle_paths = map(Path, sys.argv[1:])
cold, cached = [json.loads(p.read_text()) for p in [cold_path, cached_path]]
assert cold['binary_sha256'] == cached['binary_sha256']
assert not cold['flags_supplied'] and not cold['tables_supplied']
assert cached['flags_supplied'] and cached['tables_supplied']
assert '--footprint' in cold['args'] and '--footprint' in cached['args']
oracle = {}
excluded = []
sources = []
for path in oracle_paths:
    d = json.loads(path.read_text())
    assert '--no-mapped' in d['args'], path
    assert d['store_unchanged'] and d['before_sha256'] == d['after_sha256']
    assert d['before_sha256'] == cold['before_sha256'], path
    sources.append({'path': str(path), 'binary_sha256': d['binary_sha256'],
                    'boot_s': d['boot_s'], 'at_ready': d['at_ready']})
    for index, r in enumerate(d['reads']):
        if r['status'] == 200 and not r['wire_error']:
            oracle[r['kind']] = (r, path.parent / f'reply-{index}.bin')
        else:
            excluded.append({'path': str(path), 'kind': r['kind'],
                             'status': r['status'], 'sha256': r['sha256']})

bound = 2 * 1024 * 1024  # KiB


def same_bytes(a, b):
    with a.open('rb') as x, b.open('rb') as y:
        while True:
            left, right = x.read(65536), y.read(65536)
            assert left == right, (a, b)
            if not left:
                return


def measures(d, path):
    assert d['store_unchanged'] and d['before_sha256'] == d['after_sha256']
    result = {}
    for index, r in enumerate(d['reads']):
        assert r['kind'] not in result, r['kind']
        assert r['status'] == 200 and not r['wire_error'], r
        old, reply = oracle[r['kind']]
        for key in ['status', 'headers', 'bytes', 'sha256']:
            assert r[key] == old[key], (r['kind'], key)
        same_bytes(path.parent / f'reply-{index}.bin', reply)
        # A child is fresh for this read; the parent's HWM includes boot and
        # previous reads, so use its sampled RSS for a per-request comparison.
        rss = max(v['VmRSS'] if v['parent'] else v['VmHWM']
                  for v in r['process_peaks_kib'].values())
        pss = r['aggregate_pss']
        assert pss['samples'] > 0 and 0 < pss['pss_peak_kib'] < bound, (r['kind'], pss)
        assert rss < bound, (r['kind'], rss)
        result[r['kind']] = {'wall_s': r['wall_s'], 'rss_peak_kib': rss,
                             'aggregate_pss_peak_kib': pss['pss_peak_kib'],
                             'pss_samples': pss['samples'], 'bytes': r['bytes'],
                             'sha256': r['sha256']}
    return result


a, b = measures(cold, cold_path), measures(cached, cached_path)
assert a.keys() == b.keys()
evidence = {
    'binary_sha256': cold['binary_sha256'], 'seed_sha256': cold['before_sha256'],
    'uncached': {'source': str(cold_path), 'boot_s': cold['boot_s'],
                 'at_ready': cold['at_ready'], 'reads': a},
    'cached': {'source': str(cached_path), 'boot_s': cached['boot_s'],
               'at_ready': cached['at_ready'], 'reads': b},
    'loaded_oracles': sources, 'excluded_oracle_responses': excluded,
    'read_kinds': len(a), 'comparisons': len(a)+len(b), 'mismatches': 0,
    'memory_bound_kib': bound,
    'memory_measure': 'per-process RSS and sampled sum of daemon/child PSS; boot HWM separate',
    'os_page_cache_flushed': False,
}
output.write_text(json.dumps(evidence, indent=2)+'\n')
print(f"read kinds {len(a)}, comparisons {len(a)+len(b)}, mismatches 0; RSS and total PSS below 2 GiB")
