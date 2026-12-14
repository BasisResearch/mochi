#!/usr/bin/env python3
"""Profile an owned production COPY with the existing x86-64 Linux executable.

Never points at production or changes source/native bytes. Requires local perf,
GDB, nm, and permission to trace one's own processes. OUT must be a new directory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('binary', 'seed', 'request', 'out'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--original', type=Path, required=True)
    parser.add_argument('--nice', type=int, default=10, choices=range(20))
    parser.add_argument('--sched', action='store_true')
    parser.add_argument('--wait-flags', action='store_true')
    args = parser.parse_args()
    binary, seed, request, out, original = (
        p.resolve() for p in (args.binary, args.seed, args.request, args.out, args.original))
    if out.exists() or out == seed or seed in out.parents:
        parser.error('OUT must be new and outside the immutable seed')
    symbols = json.loads((HERE/'symbols.json').read_text())
    available = {line.split()[-1] for line in subprocess.check_output(
        ['nm', '-n', str(binary)], text=True).splitlines() if len(line.split()) >= 3}
    missing = set(symbols)-available
    if missing:
        parser.error('existing probes missing from this binary: '+str(sorted(missing)))
    out.mkdir(parents=True)
    manifest = dict(native_before_sha256=sha(binary), request_sha256=sha(request),
                    seed_sha256={n:sha(seed/'.mochi'/n) for n in ('objects','log')},
                    symbols=symbols, no_runtime_source_changes=True)
    config = out/'trace.gdb'
    config.write_text('\n'.join([
        'set pagination off', 'set confirm off', 'set debuginfod enabled off',
        'set print thread-events off', 'set disable-randomization off',
        'set detach-on-fork on', 'set follow-fork-mode child',
        'set schedule-multiple off', 'set auto-load libthread-db off',
        'set libthread-db-search-path /nonexistent',
        'handle SIGCHLD nostop noprint pass', 'handle SIGPIPE nostop noprint pass',
        'handle SIGTERM nostop noprint pass',
        'python exec(compile(open('+json.dumps(str(HERE/'phase-gdb.py'))+
        ').read(), '+json.dumps(str(HERE/'phase-gdb.py'))+", 'exec'))", 'run', '']))
    wrapper = out/'gdb-mochid'
    wrapper.write_text('#!/bin/sh\nexport DEBUGINFOD_URLS=\n'
        +'export MOCHI_PHASE_TRACE='+shlex.quote(str(out/'trace.jsonl'))+'\n'
        +'export MOCHI_PHASE_SYMBOLS='+shlex.quote(str(HERE/'symbols.json'))+'\n'
        +'exec gdb -q -nx -batch -x '+shlex.quote(str(config))
        +' --args '+shlex.quote(str(binary))+' "$@"\n')
    wrapper.chmod(0o755)
    env = dict(os.environ, DEBUGINFOD_URLS='', PERF_BUILDID_DIR=str(out/'buildids'))
    command = ['perf', 'record', '--no-buildid-cache', '--clockid', 'mono',
               '-e', 'cpu-clock:u', '-F', '99', '-m', '256', '-o', str(out/'perf.data'),
               '--', sys.executable, str(HERE/'replay-timestamps.py'), str(wrapper),
               str(seed), str(request), str(out/'replay'), '--pool', '1']
    command.extend(['--nice', str(args.nice)])
    if args.sched:
        command.append('--sched')
    if args.wait_flags:
        command.append('--wait-flags')
    with (out/'run.log').open('wb') as log:
        subprocess.run(command, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    with (out/'samples.perf.txt').open('wb') as samples:
        subprocess.run(['perf', 'script', '--ns', '--show-lost-events', '-i', str(out/'perf.data'),
                        '-F', 'comm,pid,tid,time,period,event,ip,sym,dso'], env=env,
                       stdout=samples, check=True)
    subprocess.run([sys.executable, str(HERE/'summarize.py'), str(out/'trace.jsonl'),
                    str(out/'replay/result.json'), str(out/'ranking.json'),
                    '--perf-script', str(out/'samples.perf.txt')], check=True)
    with (out/'verify.log').open('wb') as log:
        subprocess.run([sys.executable, str(HERE.parent/'c27-land-gap/fixture.py'), 'verify',
                        str(original), str(seed), str(out/'replay')], stdout=log, check=True)
    manifest['native_after_sha256'] = sha(binary)
    assert manifest['native_before_sha256'] == manifest['native_after_sha256']
    (out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')


if __name__ == '__main__':
    main()
