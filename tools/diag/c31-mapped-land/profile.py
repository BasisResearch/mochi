#!/usr/bin/env python3
"""Observe broad native phases of one mapped land on an owned scratch daemon.

GDB attaches only to the daemon this script launches; no inferior calls or
source/native edits. Instrumented wall times are diagnostic, not benchmarks.
"""
import argparse
from contextlib import ExitStack
import ctypes
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('land_bench', HERE / 'bench.py')
bench = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bench)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ['bin', 'fixture', 'out', 'gdb', 'phase-script']:
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--flags-cache', type=Path)
    args = p.parse_args()
    for key, value in vars(args).items():
        if value is not None:
            setattr(args, key, value.resolve())
    if args.out == args.fixture or args.fixture in args.out.parents:
        p.error('output must be new and outside the seed')
    args.out.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if not k.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(LEAN_NUM_THREADS='6', MOCHI_LEAN_THREADS='6', MOCHI_AUTO_UPGRADE='0',
               MOCHI_NO_MIRROR='1', MOCHI_RESOLVE_RETRY='0', MOCHI_DISK_FLOOR='1G')
    seed = {n: bench.sha(args.fixture / '.mochi' / n) for n in ['objects', 'log']}
    phases = ['memoHeads', 'LandTreeMemo_head', 'LandTextCache_fillRows',
              'WriteReadCache_graphA', 'WriteReadCache_fields', 'P4TabRead_on',
              'SnapshotArrays_snapshot', 'DeclNativeSkip_reads', 'ReplyTabPlan_replyIndexed',
              'UFlatRetry_retry', 'admitRd', 'LandDrops_prepare']
    symbols = ['lp_mochi_planFoot___lam__0'] + ['lp_mochi_Mochi_Foot_' + x for x in phases]
    available = set(subprocess.check_output(['nm', '-j', '--defined-only',
                                             str(args.bin / 'mochid')], text=True).splitlines())
    if set(symbols) - available:
        p.error('native probes missing: ' + str(sorted(set(symbols) - available)))
    bench.save(args.out / 'symbols.json', symbols)
    trace = args.out / 'trace.jsonl'
    config = args.out / 'trace.gdb'
    config.write_text('\n'.join([
        'set pagination off', 'set confirm off', 'set debuginfod enabled off',
        'set print thread-events off', 'set detach-on-fork on',
        'set follow-fork-mode child', 'set schedule-multiple off',
        'set auto-load libthread-db off', 'set libthread-db-search-path /nonexistent',
        'handle SIGCHLD nostop noprint pass', 'handle SIGPIPE nostop noprint pass',
        'handle SIGTERM nostop noprint pass',
        'python exec(compile(open(' + json.dumps(str(args.phase_script)) + ').read(), ' +
        json.dumps(str(args.phase_script)) + ", 'exec'))", 'continue', '']))
    with ExitStack() as stack:
        for path in ['/tmp/c27s4-footcheck.lock', '/tmp/mochi-footcheck.lock']:
            lock = stack.enter_context(open(path, 'a+'))
            fcntl.flock(lock, fcntl.LOCK_EX)
        (args.out / 'bin').mkdir()
        for name in ['mochi', 'mochid']:
            shutil.copy2(args.bin / name, args.out / 'bin' / name)
        # Linux Yama permits this driver's GDB child to trace only the daemon
        # it launches. No global sysctl, ptrace capability, or ANY grant.
        parent = os.getpid()
        libc = ctypes.CDLL(None, use_errno=True)
        def allow_driver():
            if libc.prctl(0x59616d61, parent, 0, 0, 0) != 0:  # PR_SET_PTRACER
                raise OSError(ctypes.get_errno(), 'PR_SET_PTRACER for own driver')
        arm = bench.Arm('mapped', args, env, preexec_fn=allow_driver)
        stack.callback(arm.close)
        boot = arm.ready()
        arm.call('workspace-new', ['workspace', 'new', 'bench', '--base', 'head', '--json'])
        with (arm.client / 'ws/bench/README.md').open('ab') as stream:
            stream.write(b'\nC31 mapped land native diagnostic.\n')
        genv = dict(env, DEBUGINFOD_URLS='', MOCHI_PHASE_TRACE=str(trace),
                    MOCHI_PHASE_SYMBOLS=str(args.out / 'symbols.json'))
        with (args.out / 'gdb.log').open('w') as log:
            tracer = subprocess.Popen([str(args.gdb), '-q', '-nx', '-batch', '-x', str(config),
                                       '-p', str(arm.proc.pid)], env=genv, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 30
                while time.monotonic() < deadline:
                    if tracer.poll() is not None:
                        raise RuntimeError('GDB exited before probes were ready')
                    if trace.exists() and 'probes-ready' in trace.read_text():
                        break
                    time.sleep(.05)
                else:
                    raise TimeoutError('GDB probe setup')
                row = arm.call('land-profile', ['land', '--agent', 'c31-land-profile', '--intent',
                    'C31 mapped land native diagnostic', '--json', 'bench'])
                assert tracer.wait(timeout=60) == 0, 'GDB failed'
            finally:
                if tracer.poll() is None:
                    tracer.terminate()
                    tracer.wait(timeout=10)
        events = [json.loads(line) for line in trace.read_text().splitlines()]
        entered, scopes = {}, []
        for event in events:
            if event['kind'] == 'enter':
                entered[event['cookie']] = event
            elif event['kind'] == 'return':
                start = entered[event['cookie']]
                assert start['pid'] == event['pid'] and start['tid'] == event['tid']
                scopes.append(dict(symbol=start['symbol'], pid=start['pid'],
                    wall_s=(event['mono_ns']-start['mono_ns'])/1e9,
                    cpu_s=(event['cpu_ns']-start['cpu_ns'])/1e9,
                    task_s=(event['task_run_ns']-start['task_run_ns'])/1e9,
                    wait_s=(event['runqueue_wait_ns']-start['runqueue_wait_ns'])/1e9))
        assert scopes, 'no completed native scopes'
        assert seed == {n: bench.sha(args.fixture / '.mochi' / n) for n in seed}
        bench.save(args.out / 'profile.json', dict(boot_seconds=boot, seed_sha256=seed,
            binary_sha256=bench.sha(args.out / 'bin/mochid'), request=row,
            scope_kind='inclusive native task/process counters; nested scopes overlap',
            scopes=scopes, unmatched_enters=len(entered)-len(scopes),
            wall_is_instrumented=True, seed_unchanged=True))
        print(json.dumps(sorted(scopes, key=lambda x: x['cpu_s'], reverse=True)), flush=True)


if __name__ == '__main__':
    main()
