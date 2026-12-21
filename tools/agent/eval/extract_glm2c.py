"""Extract durations, classifications and token counters only. Reads a pilot capture."""
import json, pathlib, re, sys

root = pathlib.Path(sys.argv[1])
run = 'w1s00-2C'
log = (root/'pilot.out').read_text()
start = int(1000 * min(map(float, re.findall(r'start w1-'+run+r'-a\d (\d+\.\d+)', log))))
events = list(map(json.loads,(root/run/'mochi/.mochi/events.jsonl').read_text().splitlines()))
winner, = [e for e in events if e['event']=='resolve']
land, = [e for e in events if e['event']=='land' and e['workspace']=='a3']
def classify(p):
    if p['tool']!='bash':
        return p['tool']
    c=p['state']['input']['command']
    if c.startswith('../bin/resolve'):
        assert 'unknown conflict F467' in p['state']['output']
        return 'retry'
    if c.startswith('../bin/fresh'): return 'fresh'
    if c.startswith('../bin/conflicts'): return 'list'
    if c.startswith('diff '): return 'diff'
    if 'pytest' in c: return 'test'
    if 'runtools' in c or c.startswith(('RD=', 'cat ../bin/', '/opt/bin/mochi --help')): return 'diagnose'
    return 'verify'
steps=[]
totals=[0]*3
for line in (root/('w1-'+run+'-a3.log')).read_text().splitlines():
    event=json.loads(line)
    ts=event['timestamp']-start
    p=event['part']
    if event['type']=='step_start':
        lo=ts
        actions=[]
    elif event['type']=='tool_use' and ts>land['ts']-start+200:
        t=p['state']['time']
        actions.append([classify(p), t['start']-start, t['end']-start])
    elif event['type']=='step_finish':
        t=p['tokens']
        tokens=[t['input'], t['output'], t['cache']['read']]
        assert sum(tokens)==t['total'] and not t['reasoning']
        totals=[x+y for x,y in zip(totals,tokens)]
        if lo>=land['ts']-start:
            steps.append([lo,ts,*tokens,actions])
assert sum(totals)==2278654
print(json.dumps(dict(land=land['ts']-start,won=winner['ts']-start,closed=winner['resolved'],change=winner['change'],steps=steps),separators=(',',':')))
