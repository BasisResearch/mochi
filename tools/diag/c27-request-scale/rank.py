#!/usr/bin/env python3
"""Rank completed scale-screen requests; two repositories do not prove an exponent."""
import argparse
import json
from pathlib import Path
import re
import statistics


def groups(report):
    result = {}
    for row in report['requests']:
        if row['kind'] == 'setup':
            continue
        server = [int(re.search(r'\bms=(\d+)', line)[1]) / 1000
                  for line in row['journal'] if 'request id=' in line and re.search(r'\bms=(\d+)', line)]
        result.setdefault(row['kind'], []).append(dict(
            seconds=row['seconds'], server_seconds=sum(server),
            sampled_daemon_cpu_s=sum(p['sampled_cpu_s'] for p in row['counters']),
            sampled_runqueue_s=sum(p['sampled_wait_s'] for p in row['counters']),
            client_cpu_s=row['client_cpu_s'], output_bytes=row['stdout_bytes'],
            exit=row['exit']))
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('production', type=Path)
    ap.add_argument('cove', type=Path)
    ap.add_argument('fixtures', type=Path)
    ap.add_argument('output', type=Path)
    args = ap.parse_args()
    reports = [json.loads(p.read_text()) for p in [args.production, args.cove]]
    assert all(r['passed'] for r in reports), 'incomplete arms cannot produce a final ranking'
    assert reports[0]['binaries'] == reports[1]['binaries']
    assert reports[0]['workload'] == reports[1]['workload']
    fixtures = json.loads(args.fixtures.read_text())
    ratio = fixtures['cove']['landings'] / fixtures['production']['landings']
    a, b = map(groups, reports)
    assert a.keys() == b.keys()
    rows = []
    for kind in a:
        av, bv = [statistics.median(row['seconds'] for row in arm[kind]) for arm in [a, b]]
        time_ratio = bv / av
        rows.append(dict(kind=kind, production_seconds=av, cove_seconds=bv,
                         time_ratio=time_ratio, relative_to_history=time_ratio / ratio,
                         screen_exceeds_history=time_ratio > ratio,
                         production_samples=a[kind], cove_samples=b[kind]))
    rows.sort(key=lambda x: x['relative_to_history'], reverse=True)
    result = dict(history_ratio=ratio, fixtures=fixtures, ranking=rows,
                  note='Screen of two different projects; confirm a suspected superlinear term using a same-repo prefix/profile before attributing complexity.')
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print('| Request | Production s | Cove s | Time ratio | Ratio/history |')
    print('| --- | ---: | ---: | ---: | ---: |')
    for row in rows:
        print(f"| {row['kind']} | {row['production_seconds']:.3f} | {row['cove_seconds']:.3f} | "
              f"{row['time_ratio']:.2f}x | {row['relative_to_history']:.2f}x |")


if __name__ == '__main__':
    main()
