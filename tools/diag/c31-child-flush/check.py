#!/usr/bin/env python3
"""The planning child flushes its own stdio before _exit.

Compiles the trusted shim (spec/c/mochid_fork.c) against a harness whose child prints
through BUFFERED stdout and returns a result, with stdout redirected to a file so it is
block-buffered -- the condition under which the bug appears, and the condition the daemon
runs in under systemd.

Without the flush the child's line is discarded at _exit and this REPRODUCES: the result
still arrives (the pipe is write(2)) but the printed line is absent. That is why
child-side phase logging produced nothing on Linux (MEM's child_plan_phases.sh, 2097/2098)
-- the lines were written and thrown away, not never written.
"""
import hashlib, pathlib, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parents[3]
harness = pathlib.Path(__file__).with_name('child_flush_check.c')
shim = root / 'spec/c/mochid_fork.c'
toolchain = pathlib.Path(subprocess.check_output(
    ['lean', '--print-prefix'], cwd=root / 'spec', text=True).strip())

fails = []
with tempfile.TemporaryDirectory() as tmp:
    tmp = pathlib.Path(tmp)
    binary = tmp / 'child_flush_check'
    cmd = ['cc', '-O2', '-I' + str(toolchain / 'include'), str(harness), str(shim),
           '-L' + str(toolchain / 'lib/lean'),
           '-Wl,-rpath,' + str(toolchain / 'lib/lean'), '-lleanshared', '-o', str(binary)]
    build = subprocess.run(cmd, capture_output=True, text=True)
    if build.returncode:
        print('FAIL: the harness did not compile'); print(build.stderr[-2000:]); sys.exit(1)
    outfile = tmp / 'child-stdout.txt'
    run = subprocess.run([str(binary), str(outfile)], capture_output=True, text=True, timeout=120)
    text = outfile.read_text() if outfile.exists() else ''
    if run.returncode != 0:
        fails.append(f'the child ABI itself failed: rc={run.returncode} {run.stderr.strip()[-300:]}')
    if 'child-flush-probe' not in text:
        fails.append('REPRODUCED: the child printed a line and it was discarded at _exit; '
                     'stdio is block-buffered when stdout is a file, so nothing logged from '
                     'inside a planning child can ever be seen. Expected the probe line in '
                     f'{outfile.name}, got {text!r}')
    else:
        print('  ok   a line printed inside the planning child survives its _exit')
    print(f'  ok   the child ABI still returns its result ({run.stderr.strip()})'
          if not fails else '')

print(f'child_flush_check: shim_sha256={hashlib.sha256(shim.read_bytes()).hexdigest()[:12]}')
if fails:
    for f in fails:
        print('FAIL: ' + f)
    sys.exit(1)
print('child_flush_check: ok')
