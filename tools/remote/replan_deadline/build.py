"""Build actual daemon code with a test entry point; no production test hooks.
Usage: python3 build.py OUT [BASELINE_MOCHID_SOURCE]
"""
import os
from pathlib import Path
import re
import subprocess
import sys
spec = Path(__file__).resolve().parents[3] / 'spec'
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=False)
source = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else spec / 'Mochid.lean'
body, n = re.subn(r'^def main \(args : List String\)', 'def productionMain (args : List String)', source.read_text(), flags=re.M)
assert n == 1
# The production sampler reads Linux procfs. Keep the actual handoff,
# watchdog, refusal and retirement intact on Darwin. Supply the live
# process's RSS through ps in this test translation unit only.
if sys.platform == 'darwin':
    marker = 'def residentBytes : IO (Option Nat) := do'
    assert body.count(marker) == 1
    body = body.replace(marker, "initialize useTestRSS : IO.Ref Bool ← IO.mkRef false\n" + marker + """
  if ← useTestRSS.get then
    let r ← IO.Process.output {cmd := "/bin/ps", args := #["-o", "rss=", "-p", toString (← IO.Process.getPID)]}
    let some kb := r.stdout.trimAscii.toString.toNat? | throw (IO.userError "ps RSS unavailable")
    return some (kb * 1024)""")
    # Other cases deliberately exhaust file descriptors. Never spawn ps there.
    body += '\n' + Path(__file__).with_name('Check.lean').read_text()
    arm = '["memory"] => DeadlineCheck.handoff true'
    assert body.count(arm) == 1
    body = body.replace(arm, '["memory"] => useTestRSS.set true *> DeadlineCheck.handoff true')
    print('Darwin test sampler: live RSS from ps (KiB)', flush=True)
else:
    body += '\n' + Path(__file__).with_name('Check.lean').read_text()
(out / 'Check.lean').write_text(body)
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}
def run(*args):
    subprocess.run(['nice', 'lake', 'env', *map(str,args)], cwd=spec, env=env, check=True)
# Keep the response file and native dependencies synchronized with this tree.
subprocess.run(['nice','lake','build','mochi','mochid','leanfacts'], cwd=spec, env=env, check=True)
run('lean', '--root='+str(out), '-c', out/'check.c', out/'Check.lean')
run('leanc', '-O3', '-c', out/'check.c', '-o', out/'check.o')
rsp, n = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export', str(out/'check.o'), (spec/'.lake/build/bin/mochid.rsp').read_text())
assert n == 1
(out/'check.rsp').write_text(rsp)
run('leanc', '-o', out/'check', '@'+str(out/'check.rsp'))
print(out/'check',flush=True)
