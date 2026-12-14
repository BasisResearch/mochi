#!/usr/bin/env python3
"""Offline attribution of safe c27-queue journal captures; never contacts a host.

queue_ms ends at the commit turn and overlaps plan_ms. Only their difference
is used for a conservative aggregate residual. This is not a pool-wait metric.
Wall-clock reconstructed intervals are approximate: journal timestamps are not
monotonic timestamps, and admission follows beginReq by a small unlogged gap.
"""
import argparse
import collections
import datetime
import hashlib
import json
import re
from pathlib import Path


def parse(text):
    rows = []
    for line in text.splitlines():
        m = re.match(r'(\S+) .* mochid\[(\d+)\]: mochid: (.*)', line)
        if not m:
            continue
        stamp, pid, message = m.groups()
        row = dict(t=datetime.datetime.fromisoformat(stamp).timestamp(),
                   utc=stamp, pid=int(pid), message=message)
        for key, val in re.findall(r'(\w+)=(\S*)', message):
            row[key] = int(val) if val.isdecimal() else val
        rows.append(row)
    return rows


def overlap(a, b):
    return max(0, min(a[1], b[1]) - max(a[0], b[0]))


def span_sum(interval, spans):
    # Merge first: overlapping blockers must not be counted twice.
    union = []
    for lo, hi in sorted(spans):
        if union and lo <= union[-1][1]:
            union[-1] = (union[-1][0], max(union[-1][1], hi))
        else:
            union.append((lo, hi))
    return sum(overlap(interval, s) for s in union)


def analyze(rows, split, hours):
    finish = max(r['t'] for r in rows)
    start = finish - hours * 3600
    requests = [r for r in rows if r['message'].startswith('request id=') and 'queue_ms' in r]
    flags = [r for r in rows if r['message'].startswith('flags table: extended')]
    attempts = [r for r in rows if r['message'].startswith('attempt kind=')]
    used = set()
    traced = []
    for r in sorted(requests, key=lambda r: (r['t'] - r['ms']/1000, r['t'])):
        admit = r['t'] - r['ms']/1000
        turn = admit + r['queue_ms']/1000
        candidates = []
        for i, a in enumerate(attempts):
            if i in used or (a['pid'], a['kind'], a.get('ws')) != (r['pid'], r['kind'], r.get('ws')):
                continue
            duration = sum(a.get(k, 0) for k in ['gate_ms', 'rows_ms', 'prep_ms', 'plan_ms'])
            # Whole initial duration must agree with the per-request initial duration.
            # Tight tolerance prevents silently assigning a retry as an initial plan.
            if abs(duration - r['plan_ms']) <= 150 and admit - .15 <= a['t'] <= turn + .15:
                candidates.append((abs(duration-r['plan_ms']), a['t'], i, a, duration))
        trace = dict(pid=r['pid'], id=r['id'], utc=r['utc'], kind=r['kind'], ws=r.get('ws'),
                     total_ms=r['ms'], queue_ms=r['queue_ms'], plan_ms=r['plan_ms'],
                     replan_ms=r['replan_ms'], replanned=r['replanned'], concurrent=r['concurrent'],
                     residual_ms=max(0, r['queue_ms']-r['plan_ms']), matched=False)
        if candidates:
            _, _, i, a, duration = min(candidates)
            used.add(i)
            ready = a['t']
            waiting = (ready, max(ready, turn))
            matching_flags = [(x['t']-x['ms']/1000, x['t']) for x in flags if x['pid']==r['pid']]
            retries = [(x['t']-x['ms']/1000+x['queue_ms']/1000,
                        x['t']-x['ms']/1000+(x['queue_ms']+x['replan_ms'])/1000)
                       for x in requests if x['pid']==r['pid'] and x['replan_ms']>0]
            trace.update(matched=True, initial_gen=a['gen'],
                         approx_start_gap_ms=round(max(0,a['t']-duration/1000-admit)*1000,3),
                         approx_ready_wait_ms=round(max(0,turn-ready)*1000,3),
                         approx_flags_overlap_ms=round(span_sum(waiting, matching_flags)*1000,3),
                         approx_replan_overlap_ms=round(span_sum(waiting, retries)*1000,3),
                         approx_flags_or_replan_overlap_ms=round(span_sum(waiting,matching_flags+retries)*1000,3))
        traced.append(trace)
    result = dict(window_end_utc=datetime.datetime.fromtimestamp(finish,datetime.timezone.utc).isoformat(),
                  window_hours=hours, split_utc=datetime.datetime.fromtimestamp(split,datetime.timezone.utc).isoformat(),
                  metric_caveat='queue_ms overlaps initial planning; residual=max(0,queue_ms-plan_ms) is combined unclassified pre/post-plan delay, not a measured pool wait',
                  interval_caveat='matched attempt log timestamps and inferred admission/turn are approximate wall-clock intervals; no exact request id on attempt records',
                  periods={}, requests=traced)
    for label, lo, hi in [('before',start,split),('after',split,finish+.001)]:
        rr=[r for r in requests if lo<=r['t']<hi]
        ff=[r for r in flags if lo<=r['t']<hi]
        table=[]
        for kind in sorted(set(r['kind'] for r in rr)):
            rs=[r for r in rr if r['kind']==kind]
            item=dict(kind=kind,n=len(rs))
            for key in ['ms','queue_ms','plan_ms','wait_ms','replan_ms','replanned']:
                item[key]=sum(r.get(key,0) for r in rs)
            item['residual_ms']=sum(max(0,r['queue_ms']-r['plan_ms']) for r in rs)
            item['max_concurrent']=max(r['concurrent'] for r in rs)
            table.append(item)
        tt=[r for r in traced if lo<=datetime.datetime.fromisoformat(r['utc']).timestamp()<hi]
        result['periods'][label]=dict(by_kind=table, n=len(rr),
            flags_n=len(ff), flags_total_ms=sum(r['ms'] for r in ff), flags_max_ms=max([r['ms']for r in ff],default=0),
            flags_over_10s=[dict(utc=r['utc'],ms=r['ms'],message=r['message']) for r in ff if r['ms']>10000],
            matched_attempts=sum(r['matched']for r in tt),
            approx_ready_wait_ms=round(sum(r.get('approx_ready_wait_ms',0) for r in tt),3),
            approx_flags_overlap_ms=round(sum(r.get('approx_flags_overlap_ms',0) for r in tt),3),
            approx_replan_overlap_ms=round(sum(r.get('approx_replan_overlap_ms',0) for r in tt),3),
            approx_flags_or_replan_overlap_ms=round(sum(r.get('approx_flags_or_replan_overlap_ms',0) for r in tt),3),
            top_residual=sorted(tt,key=lambda r:r['residual_ms'],reverse=True)[:12])
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('capture',type=Path)
    p.add_argument('--split',required=True,help='first ready timestamp of the deployment, ISO with timezone')
    p.add_argument('--hours',type=float,default=12)
    p.add_argument('--out',required=True,type=Path)
    args=p.parse_args()
    raw=args.capture.read_bytes()
    result=analyze(parse(raw.decode()),datetime.datetime.fromisoformat(args.split).timestamp(),args.hours)
    result['capture_sha256']=hashlib.sha256(raw).hexdigest()
    args.out.write_text(json.dumps(result,indent=1)+'\n')
    for label,period in result['periods'].items():
        print(label,'n',period['n'],'flags_max_ms',period['flags_max_ms'],
              'matched',period['matched_attempts'],'approx_ready_wait_ms',period['approx_ready_wait_ms'],
              'approx_flags_overlap_ms',period['approx_flags_overlap_ms'])
        for row in period['by_kind']: print(json.dumps(row))

if __name__=='__main__':main()
