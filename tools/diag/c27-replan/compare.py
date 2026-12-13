"""Compare all isolated replay arms, including complete stores and nonclock events."""
import filecmp
import json
from pathlib import Path
import re
import statistics
import sys

allow_versions = "--versions" in sys.argv[1:]
arms = [Path(p) for p in sys.argv[1:] if p != "--versions"]
assert len(arms) >= 2, 'compare.py ARM...'
reference = arms[0]
rows = []
def events(root):
    return [{k: v for k, v in json.loads(line).items() if k != 'ts'}
            for line in (root / '.mochi/events.jsonl').read_text().splitlines()]
for root in arms:
    result = json.loads((root / 'result.json').read_text())
    assert result['ok']
    for name in ('A.response.bin', 'B.response.bin', '.mochi/objects', '.mochi/log'):
        assert filecmp.cmp(reference / name, root / name, shallow=False), (root, name)
    for name in ('A', 'B'):
        assert b'landed\n' in (root / (name + '.response.bin')).read_bytes()
    assert events(reference) == events(root), (root, 'events except ts')
    text = (root / 'daemon.log').read_text()
    times = [int(x) for x in re.findall(
        r'attempt kind=agent:land ws=replan-B .*?plan_ms=(\d+)', text)]
    assert len(times) == 2 and 'replanned=1' in text, (root, times)
    rows.append({'arm': str(root), 'discard': '--no-replan-reuse' in result['args'],
                 'binary_sha256': result['binary_sha256'],
                 'plan_ms': times[0], 'replan_ms': times[1],
                 'B_seconds': result['requests']['B']['seconds'],
                 'peak_kib': result['peak_kib']})
assert allow_versions or len({r['binary_sha256'] for r in rows}) == 1, 'different binaries; use --versions for a documented source-controlled comparison'
summary = {'arms': rows, 'mismatches': 0,
           'byte_identical': ['A reply', 'B reply', 'whole objects', 'whole log'],
           'events': 'identical except ts'}
groups = sorted({(r['binary_sha256'], r['discard']) for r in rows})
summary['groups'] = []
for binary, discard in groups:
    group = [r for r in rows if (r['binary_sha256'], r['discard']) == (binary, discard)]
    summary['groups'].append({
        'binary_sha256': binary, 'discard': discard, 'runs': len(group),
        'mean_replan_ms': statistics.mean(r['replan_ms'] for r in group),
        'median_replan_ms': statistics.median(r['replan_ms'] for r in group),
        'mean_B_seconds': statistics.mean(r['B_seconds'] for r in group),
        'peak_kib': max(r['peak_kib'] for r in group)})
if len({r['binary_sha256'] for r in rows}) == 1:
    for g in summary['groups']:
        summary['discard' if g['discard'] else 'retained'] = g
print(json.dumps(summary, indent=2))
