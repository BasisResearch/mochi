#!/usr/bin/env python3
"""Summarize owned replay samples. Polling maxima are lower bounds, not exact exits."""
import argparse
import json
from pathlib import Path
import re


def counters(text):
    return {line.split()[0]: int(line.split()[1]) for line in (text or '').splitlines()
            if len(line.split()) == 2 and line.split()[1].isdigit()}


def summarize(directory, child=None):
    result = json.loads((directory/'result.json').read_text())
    assert result['ok'] and result['clients'] == 1
    assert 'scheduler_before_request' in result, 'replay must be recorded with --sched'
    if child is None:
        ranking = directory.parent/'ranking.json'
        if ranking.exists():
            child = str(json.loads(ranking.read_text())['child_pid'])
        else:
            assert len(result['processes']) == 2, 'supply --child for nonstandard launchers'
            child = max(result['processes'], key=lambda pid: result['processes'][pid]['start_ticks'])
    child = str(child)
    samples = [json.loads(line) for line in (directory/'samples.jsonl').read_text().splitlines()]
    samples = [row for row in samples if str(row['pid']) == child]
    assert samples and all(row['start_ticks'] == result['processes'][child]['start_ticks'] for row in samples)
    threads = {}
    for row in samples:
        for tid, data in row['threads'].items():
            old = threads.get(tid)
            assert old is None or old['start_ticks'] == data['start_ticks']
            if old:
                assert data['run_ns'] >= old['run_ns'] and data['wait_ns'] >= old['wait_ns']
            threads[tid] = data
    assert threads
    run = sum(data['run_ns'] for data in threads.values())/1e9
    wait = sum(data['wait_ns'] for data in threads.values())/1e9
    before, after = (result['scheduler_'+name] for name in ('before_request', 'after_reply'))
    throttling = {}
    for group, initial in before['groups'].items():
        a, b = counters(initial['cpu.stat']), counters(after['groups'][group]['cpu.stat'])
        throttling[group] = {
            'cpu_max': initial['cpu.max'], 'cpu_weight': initial['cpu.weight'],
            'nr_throttled_delta': b.get('nr_throttled', 0)-a.get('nr_throttled', 0),
            'throttled_usec_delta': b.get('throttled_usec', 0)-a.get('throttled_usec', 0)}
    attempt = next(line for line in result['journal'] if 'attempt kind=' in line)
    server = next(line for line in result['journal'] if 'request id=' in line)
    plan = int(re.search(r'plan_ms=(\d+)', attempt)[1])/1000
    server_s = int(re.search(r'\bms=(\d+)', server)[1])/1000
    request = result['requests']['0']
    return {
        'directory': str(directory), 'child_pid': child, 'nice_increment': result['nice'],
        'nice_observed': sorted({row['nice'] for row in samples}),
        'plan_s': plan, 'server_s': server_s, 'http_s': request['seconds'],
        'child_sampled_cpu_s': result['processes'][child]['cpu_s'],
        'child_sampled_run_s': run, 'child_sampled_runqueue_wait_s': wait,
        'last_sample_before_reply_s': (request['end_mono_ns']-samples[-1]['mono_ns'])/1e9,
        'sampling_note': '250ms polling; child exit counters may be higher; reply also includes parent publication',
        'threads': threads, 'parent_outside_plan_s': server_s-plan,
        'flags_journal': result['flags_journal'], 'request_journal': server,
        'receipt': request['receipt'], 'reply_sha256': request['sha256'],
        'store_sha256': result['final_sha256'],
        'affinity': before['affinity'], 'loadavg': [before['loadavg'], after['loadavg']],
        'pressure': [before['pressure'], after['pressure']], 'throttling': throttling,
        'binary_sha256': result['binary_sha256']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--child', type=int)
    args = parser.parse_args()
    print(json.dumps(summarize(args.directory, args.child), indent=2))


if __name__ == '__main__':
    main()
