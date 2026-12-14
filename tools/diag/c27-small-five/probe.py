#!/usr/bin/env python3
"""Trace native phases of one owned loopback land, including the state's RC flags."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('binary', 'seed', 'request', 'flags', 'out'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--gdb', default='gdb')
    args = parser.parse_args()
    binary, seed, request, flags, out = (
        getattr(args, k).resolve() for k in ('binary', 'seed', 'request', 'flags', 'out'))
    out.mkdir(parents=True, exist_ok=False)
    def digest(path):
        with path.open('rb') as stream:
            return hashlib.file_digest(stream, 'sha256').hexdigest()
    native_before = digest(binary)
    here = Path(__file__).resolve().parent
    shared = here.parent/'c27-land-whole-rank'
    available = {s.split()[-1] for s in subprocess.check_output(
        ['nm', '-n', str(binary)], text=True).splitlines() if len(s.split()) >= 3}
    wanted = json.loads((shared/'symbols.json').read_text()) + [
        'lp_mochi_Mochi_Remote_ReplanViews_guardedU',
        'lp_mochi_Mochi_Remote_ReplanPrepared_runLandU',
        'lp_mochi_Mochi_Impl_Agent_buildReadsByIds',
        'lp_mochi_Mochi_Remote_TreeSceneIndex_fieldStatus',
        'lp_mochi_Mochi_Impl_Agent_P4Array_run',
        *['lp_mochi_Mochi_Impl_Agent_SnapshotMemo_'+n for n in
          ('snapshotA', 'snapshotT', 'snapshotG', 'snapCoreMemo___redArg',
           'finish', 'doSnapshotG', 'snapOnG', 'foldSteps___redArg')]]
    symbols = [s for s in wanted if s in available]
    (out/'symbols.json').write_text(json.dumps(symbols))
    extra = out/'state-rc.py'
    extra.write_text('''import gdb,json
class StateRC(gdb.Breakpoint):
 def stop(self):
  inf=gdb.selected_inferior()
  try:
   p=int(gdb.parse_and_eval('$rdx'))
   header=bytes(inf.read_memory(p,8))
   if header[6]!=16:
    raise ValueError('FState field annotations require its16-pointer layout')
   def rc(q):
    return None if q&1 else int.from_bytes(bytes(inf.read_memory(q,4)), 'little', signed=True)
   fields={}
   for name,i in [('env',2),('snaps',10),('head',11),('texts',13)]:
    q=int.from_bytes(bytes(inf.read_memory(p+8+8*i,8)), 'little')
    fields[name]=rc(q)
   emit('state-rc',symbol=self.location,pid=inf.pid,rc=rc(p),fields=fields)
  except Exception as e:
   emit('state-rc-error',error=str(e),pid=inf.pid)
  return False
for name in json.load(open(os.environ['MOCHI_PHASE_SYMBOLS'])):
 if name.endswith('_buildReadsBA') or name.endswith('_buildReadsByIds'):
  StateRC('*'+name, internal=True)
''')
    def load(p):
        return 'python exec(compile(open('+json.dumps(str(p))+').read(), '+json.dumps(str(p)) + ", 'exec'))"
    config = out/'trace.gdb'
    config.write_text('\n'.join([
        'set pagination off', 'set confirm off', 'set debuginfod enabled off',
        'set print thread-events off', 'set disable-randomization off',
        'set detach-on-fork on', 'set follow-fork-mode child',
        'set schedule-multiple off', 'set auto-load libthread-db off',
        'set libthread-db-search-path /nonexistent',
        'handle SIGCHLD nostop noprint pass', 'handle SIGPIPE nostop noprint pass',
        'handle SIGTERM nostop noprint pass', load(shared/'phase-gdb.py'), load(extra), 'run', '']))
    wrapper = out/'gdb-mochid'
    wrapper.write_text('#!/bin/sh\nexport DEBUGINFOD_URLS=\n'
        +'export MOCHI_PHASE_TRACE='+shlex.quote(str(out/'trace.jsonl'))+'\n'
        +'export MOCHI_PHASE_SYMBOLS='+shlex.quote(str(out/'symbols.json'))+'\n'
        +'exec '+shlex.quote(args.gdb)+' -q -nx -batch -x '+shlex.quote(str(config))
        +' --args '+shlex.quote(str(binary))+' "$@"\n')
    wrapper.chmod(0o755)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', LEAN_NUM_THREADS='6')
    with (out/'run.log').open('wb') as log:
        subprocess.run([sys.executable, str(shared/'replay-timestamps.py'), str(wrapper),
                        str(seed), str(request), str(out/'replay'), '--flags', str(flags),
                        '--sched', '--wait-flags'], env=env, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
    rows = [json.loads(line) for line in (out/'trace.jsonl').read_text().splitlines()]
    assert any(r['kind']=='state-rc' for r in rows), 'native build-read caller not observed'
    entries = {r['cookie']:r for r in rows if r['kind']=='enter'}
    scopes = []
    for row in rows:
        if row['kind']=='return':
            start = entries[row['cookie']]
            scopes.append({'symbol':row['symbol'], 'wall_ms':(row['mono_ns']-start['mono_ns'])/1e6,
                           'cpu_ms':(row['cpu_ns']-start['cpu_ns'])/1e6,
                           'task_ms':(row['task_run_ns']-start['task_run_ns'])/1e6})
    (out/'scopes.json').write_text(json.dumps(scopes,indent=2)+'\n')
    native_after = digest(binary)
    assert native_before == native_after
    (out/'manifest.json').write_text(json.dumps({
        'native_sha256':native_before, 'native_unchanged':True,
        'request_sha256':digest(request), 'flags_sha256':digest(flags),
        'symbols':symbols, 'no_inferior_calls':True}, indent=2)+'\n')
    print('native child trace complete; use counters for attribution, not traced wall speed')


if __name__ == '__main__':
    main()
