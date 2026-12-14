#!/usr/bin/env python3
"""Partition an owned daemon's real callback trace; never sum inclusive scopes.

Inputs contain only function names, monotonic times and process counters. Optional
perf-script input must be flat cpu-clock:u samples, without collected stacks.
"""
import argparse
import collections
import json
from pathlib import Path
import re

PREFIX = 'lp_mochi_'
ROOT = 'planInMemo___lam__0'
LABELS = {
    'Mochi_Remote_ReplanViews_keys': 'Tree-context key selection',
    'Mochi_Remote_ReplanViews_warm': 'Prepare base/main tree scenes',
    'Mochi_Impl_Agent_buildReadsBA': 'Build explicit/graph reads',
    'Mochi_Remote_TreeScene_fieldStatus': 'Workspace field checks',
    'Mochi_Remote_TreeScene_undecided': 'Undecided-conflict checks',
    'Mochi_Impl_Agent_P4Shared_run': 'P4 proof filtering',
    'Mochi_Impl_Agent_SnapshotMemo_landStoreG___redArg': 'Snapshot, merge and stored-candidate validation',
    'Mochi_Impl_Agent_afterOn': 'Replay candidate for reply',
    'Mochi_Impl_Agent_ResolveThin_report': 'Candidate conflict/staleness report',
    'Mochi_Impl_Agent_ReplanAlign_report': 'Changed/conflicting hunks',
    'Mochi_Forge_Thin_storeOfT': 'Reply thin-store conversion',
    'Mochi_Impl_Agent_ResolveOwn_groupedSpans': 'Shared declaration-span preparation',
    'Mochi_Impl_Agent_DeclSkipVerts_touches': 'Declaration touched-name preparation',
    'List_mapTR_loop___at___00Mochi_Impl_Agent_DeclMarks_rows_spec__0': 'Declaration parsing and marker rows',
    'Mochi_Impl_Agent_DeclMarks_reads': 'Declaration reads after rows (spans, vertices, read IDs)',
    'Mochi_Impl_Agent_declWitnessesH': 'Declaration stale witnesses',
    'Mochi_Impl_Agent_ResolveOwn_ownCheap': 'Dropped-own-edit checks',
    'Mochi_Impl_Agent_treeConflictsG': 'Reply tree-conflict checks',
    'Mochi_Impl_Agent_reportJPaths': 'Report JSON fields',
    'Mochi_Impl_Agent_landEventsPaths': 'Landing events',
    'Mochi_Impl_Agent_priorLandingWB': 'Initial retry lookup',
    'Mochi_Impl_Agent_priorLandingWBA': 'Initial retry lookup',
    'Mochi_Impl_Agent_ReplanReplyFast_reply': 'Reply setup/release remainder',
    'Mochi_Impl_Agent_ReplanReplyFast_replyWith': 'Reply policy/fields/output/release remainder',
    'Mochi_Remote_ReplanMemo_actsPlan': 'Package append batch',
    'Mochi_Remote_TreeGuardMemo_guard': 'Pre-WAL tree and repair guards',
    'Mochi_Remote_ReplanViews_encode': 'Encode plan and retained memo packet',
    ROOT: 'Callback orchestration/release outside the probed phases',
    'Mochi_Remote_ReplanViews_guarded': 'Other core orchestration/release',
}
# These scopes are deliberately inclusive categories: their helpers do not add
# another row. The reply is instead expanded into its mutually exclusive parts.
ATOMIC = {
    'Mochi_Remote_ReplanViews_warm',
    'Mochi_Remote_TreeScene_fieldStatus',
    'Mochi_Remote_TreeScene_undecided',
    'Mochi_Impl_Agent_P4Shared_run',
    'Mochi_Impl_Agent_SnapshotMemo_landStoreG___redArg',
    'Mochi_Impl_Agent_ResolveThin_report',
    'Mochi_Impl_Agent_ReplanAlign_report',
    'Mochi_Remote_TreeGuardMemo_guard',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace', type=Path)
    parser.add_argument('result', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('--perf-script', type=Path)
    args = parser.parse_args()
    events = [json.loads(x) for x in args.trace.read_text().splitlines()]
    result = json.loads(args.result.read_text())
    enter, scopes = {}, []
    for event in events:
        if event['kind'] == 'enter':
            enter[event['cookie']] = event
        elif event['kind'] == 'return':
            first = enter.pop(event['cookie'])
            assert first['pid'] == event['pid']
            scopes.append(dict(name=first['symbol'].removeprefix(PREFIX),
                               pid=first['pid'], begin=first['mono_ns'],
                               end=event['mono_ns'], enter=first, leave=event))
    roots = [s for s in scopes if s['name'] == ROOT]
    assert len(roots) == 1, roots
    root = roots[0]
    child = root['pid']
    assert not [s for s in enter.values() if s['pid'] == child], 'unclosed child scopes'
    own = [s for s in scopes if s['pid'] == child]
    assert all(s['enter'].get('tid') == root['enter'].get('tid') and
               s['leave'].get('tid') == root['leave'].get('tid') for s in own), \
        'cross-thread callback requires separate counter accounting'
    coalesced = []
    # Tail calls share a machine return stop. Python invokes its breakpoint
    # callbacks consecutively while the inferior remains stopped; their observed
    # wall times can reverse the nesting by a few microseconds. Coalesce only
    # when the precise native task-runtime counter proves no execution occurred.
    for a in own:
        for b in own:
            if a['begin'] < b['begin'] < a['end'] < b['end']:
                assert 0 < b['end']-a['end'] < 10_000_000, (a, b)
                assert a['leave']['task_run_ns'] == b['leave']['task_run_ns'], (a,b)
                coalesced.append(dict(outer=a['name'],inner=b['name'],observer_ns=b['end']-a['end']))
                b['end'] = a['end']
    # Retry validation follows landWith and is part of landChecked. Capture that
    # whole interval, including replay and the recognizing lookup, exactly once.
    checked = next(s for s in own if s['name'] == 'Mochi_Remote_ReplanPrepared_landChecked___redArg')
    land = next(s for s in own if s['name'] == 'Mochi_Remote_ReplanDelta_landWith')
    retry = (land['end'], checked['end'])
    # The field reader is invoked by lean_apply_3. Dispatch/return work can
    # continue after the exported reader returns, before the undecided reader
    # enters. This exact interval belongs to field preparation, not an unnamed
    # callback bucket. The generated runLand C has only that dispatch between
    # these two calls. Keep both the native body and its enclosing interval.
    field = next(s for s in own if s['name'] == 'Mochi_Remote_TreeScene_fieldStatus')
    undecided = next(s for s in own if s['name'] == 'Mochi_Remote_TreeScene_undecided'
                     and s['begin'] >= field['end'])
    fields = (field['begin'], undecided['begin'])

    def category(t):
        if retry[0] <= t < retry[1]:
            return 'Validate that a retry recognizes the candidate'
        if fields[0] <= t < fields[1]:
            return 'Workspace field reader (body and dispatch interval)'
        active = sorted((s for s in own if s['begin'] <= t < s['end']),
                        key=lambda s: (s['begin'], -s['end']))
        atomic = [s for s in active if s['name'] in ATOMIC]
        if atomic:
            return LABELS[atomic[0]['name']]
        tagged = [s for s in active if s['name'] in LABELS]
        return LABELS[tagged[-1]['name']] if tagged else 'Unclassified'

    points = {root['begin']: root['enter'], root['end']: root['leave']}
    for s in own:
        if root['begin'] <= s['begin'] <= s['end'] <= root['end']:
            points[s['begin']] = s['enter']
            points[s['end']] = s['leave']
    totals = collections.defaultdict(collections.Counter)
    points = sorted(points.items())
    for (a, ea), (b, eb) in zip(points, points[1:]):
        label = category((a+b)//2)
        totals[label]['wall_ns'] += b-a
        for field in ('cpu_ns', 'task_run_ns', 'runqueue_wait_ns'):
            if field in ea and field in eb:
                totals[label][field] += eb[field]-ea[field]
    assert sum(x['wall_ns'] for x in totals.values()) == root['end']-root['begin']
    for field in ('cpu_ns', 'task_run_ns', 'runqueue_wait_ns'):
        assert sum(x[field] for x in totals.values()) == root['leave'][field]-root['enter'][field], field
    assert 'Unclassified' not in totals
    leaves = collections.defaultdict(collections.Counter)
    if args.perf_script:
        # perf script --ns -F comm,pid,tid,time,period,event,ip,sym,dso
        header = re.compile(r'^\s*\S+\s+(\d+)/(\d+)\s+(\d+)\.(\d+):\s+(\d+)\s+cpu-clock:u:(.*)$')
        sample = None

        def leaf(payload, current):
            parts = payload.strip().rsplit(' (',1)[0].split(maxsplit=1)
            symbol = parts[1] if len(parts)>1 else '<unknown>'
            label, period = current
            totals[label]['user_sample_ns'] += period
            totals[label]['samples'] += 1
            leaves[label][symbol] += period

        for line in args.perf_script.read_text().splitlines():
            m = header.match(line)
            if m:
                pid, tid, sec, ns, period = map(int, m.groups()[:5])
                t = sec*1_000_000_000+ns
                sample = (category(t), period) if pid == child and root['begin'] <= t < root['end'] else None
                if sample and m[6].strip():
                    leaf(m[6],sample)
                    sample = None
            elif sample and line.strip():
                # With no call graph there is exactly one symbol/IP row.
                leaf(line,sample)
                sample = None
    ranking = [dict(phase=k, **v, top_user_leaves=leaves[k].most_common(5))
               for k, v in sorted(totals.items(), key=lambda kv: -kv[1]['wall_ns'])]
    attempt = next(x for x in result['journal'] if 'attempt kind=' in x)
    server = next(x for x in result['journal'] if 'request id=' in x)
    plan_ns = int(re.search(r'plan_ms=(\d+)', attempt)[1])*1_000_000
    server_ns = int(re.search(r'\bms=(\d+)', server)[1])*1_000_000
    http_ns = result['requests']['0']['end_mono_ns']-result['requests']['0']['begin_mono_ns']
    out = dict(child_pid=child, callback_wall_ns=root['end']-root['begin'],
               plan_ns=plan_ns, plan_outside_callback_ns=plan_ns-(root['end']-root['begin']),
               server_outside_plan_ns=server_ns-plan_ns,
               http_outside_server_ns=http_ns-server_ns,
               callback_cpu_ns=root['leave'].get('cpu_ns',0)-root['enter'].get('cpu_ns',0),
               callback_task_run_ns=root['leave'].get('task_run_ns',0)-root['enter'].get('task_run_ns',0),
               callback_runqueue_wait_ns=root['leave'].get('runqueue_wait_ns',0)-root['enter'].get('runqueue_wait_ns',0),
               ranking=ranking, complete_scopes=[dict(name=s['name'],begin_ns=s['begin'],end_ns=s['end']) for s in own],
               unmatched_parent_scopes=[s['symbol'] for s in enter.values()],
               coalesced_return_stops=coalesced,
               reply=result['requests']['0'], result_ok=result['ok'],
               partition_exact=True, no_runtime_changes=True)
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    for row in ranking:
        print(f"{row['wall_ns']/1e9:7.3f} wall {row.get('cpu_ns',0)/1e9:7.3f} cpu {row.get('user_sample_ns',0)/1e9:7.3f} sampled  {row['phase']}")
    print('callback/plan/server/http', (root['end']-root['begin'])/1e9, plan_ns/1e9, server_ns/1e9, http_ns/1e9)


if __name__ == '__main__':
    main()
