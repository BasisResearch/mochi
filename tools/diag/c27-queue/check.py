#!/usr/bin/env python3
"""Controls for overlapping metric and blocker attribution, using synthetic logs."""
import sys
sys.dont_write_bytecode = True
from analyze import analyze, parse, span_sum
from datetime import datetime

# Both waits cross the same flags stall; only B waits behind A's serial retry.
# A's own initial planning overlaps queue_ms and must not be counted as idle.
base='2026-12-14T00:00:'
def line(second,pid,message):
    return f'{base}{second:02d}+00:00 host mochid[{pid}]: mochid: {message}'
text='\n'.join([
 line(5,1,'attempt kind=agent:land ws=B gen=0 gate_ms=0 rows_ms=0 prep_ms=0 plan_ms=3000'),
 line(10,1,'attempt kind=agent:land ws=A gen=0 gate_ms=0 rows_ms=0 prep_ms=0 plan_ms=10000'),
 line(14,1,'flags table: extended to 2 landings (1 flagged) ms=2000'),
 line(20,1,'request id=1 kind=agent:land ws=A ms=20000 queue_ms=15000 plan_ms=10000 wait_ms=0 replan_ms=5000 replanned=1 concurrent=2'),
 line(25,1,'request id=2 kind=agent:land ws=B ms=23000 queue_ms=18000 plan_ms=3000 wait_ms=0 replan_ms=0 replanned=0 concurrent=2'),
 # Same id/workspace in another daemon invocation must not steal the attempt.
 line(26,2,'attempt kind=agent:land ws=B gen=0 gate_ms=0 rows_ms=0 prep_ms=0 plan_ms=1000'),
 line(27,2,'request id=2 kind=agent:land ws=B ms=2000 queue_ms=1000 plan_ms=1000 wait_ms=0 replan_ms=0 replanned=0 concurrent=1'),
])
split=datetime.fromisoformat('2026-12-14T00:00:26+00:00').timestamp()
r=analyze(parse(text),split,12)
assert r['periods']['before']['n']==2 and r['periods']['after']['n']==1
by={(x['pid'],x['id']):x for x in r['requests']}
a,b,c=by[(1,1)],by[(1,2)],by[(2,2)]
assert (a['residual_ms'],b['residual_ms'],c['residual_ms'])==(5000,15000,0)
assert (a['approx_ready_wait_ms'],b['approx_ready_wait_ms'],c['approx_ready_wait_ms'])==(5000,15000,0)
assert (a['approx_flags_overlap_ms'],b['approx_flags_overlap_ms'])==(2000,2000)
assert (a['approx_replan_overlap_ms'],b['approx_replan_overlap_ms'])==(0,5000)
assert span_sum((0,10),[(1,4),(3,6),(1,4)])==5
assert span_sum((5,7),[(1,4),(3,6)])==1
assert parse('not a journal line')==[]
# A mismatched attempt's duration must remain explicitly unclassified.
missing=analyze(parse(text.replace('plan_ms=3000','plan_ms=4000',1)),split,12)
assert not next(x for x in missing['requests']if x['pid']==1 and x['id']==2)['matched']
print('queue attribution controls: PASS')
