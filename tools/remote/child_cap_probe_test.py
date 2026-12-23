#!/usr/bin/env python3
"""The child memory cap must be enforced without walking the child's page tables.

C31-R-speed-probe-cost. `mochid_fork.c`'s parent samples the planning child's private
resident memory every SAMPLE_MS (100) to enforce `--land-mem-mb`, and read
/proc/PID/smaps_rollup to get it. smaps_rollup walks EVERY page table entry of the
target, so the probe's cost grows with the child's memory: measured on production's
live daemon at 3.6 GB resident, one read cost 17,993 us against statm's 4.5 us, and
`perf record -F 199` on that daemon put private_rss -> show_smaps_rollup ->
walk_pgd_range at 6.1% of all daemon CPU. Ten probes a second at 18 ms each is 18% of
a core per watched child, and the parent is the thread serving every other request.

The fix screens the exact probe with statm's resident total -- an O(1) upper bound on
Private_Clean+Private_Dirty -- and pays for smaps_rollup only when the cheap bound is
already over the cap. The kill decision is unchanged.

  A. THE CAP STILL FIRES. With a cap of 1 MB every child is over it, so the screen
     trips, the exact probe runs and the child is killed. The daemon must still report
     the memory cap and must not claim a crash. This is the branch the screen could
     have broken, and it passes before the fix as well -- it is a guard, not the bug.
  B. THE PREMISE, as a ratio so it does not depend on the machine: against a process
     holding a few hundred MB, smaps_rollup must cost many times statm.
  C. THE BEHAVIOUR CHANGE. Under a cap the child stays far below, the parent must not
     open smaps_rollup at all. Before the fix it opened it about ten times a second,
     so this is the part that fails on the old binary -- provided the plan is slow
     enough to span a few 100 ms ticks, which the run reports.

Usage: child_cap_probe_test.py --mochi PATH --mochid PATH [--files N]
"""
import argparse
import os
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PAGE = os.sysconf('SC_PAGE_SIZE')
SAMPLE_MS = 100


def die_with_parent():
    """Make the spawned daemon die if this test does, even when the test is SIGKILLed.

    `reap_groups` below covers every ending this process can observe -- the normal path,
    an exception, SIGTERM, SIGINT -- but it cannot run when the test is killed outright,
    and that is the case that actually leaked: a mochid was left listening on port 36187
    after a cut-off run and the lead had to trace whose it was and stop it.
    PR_SET_PDEATHSIG is the kernel doing it for us. setsid still happens here, so the
    process GROUP remains the unit `reap_groups` signals, which matters because part C
    runs mochid under strace and the daemon is strace's child, not this process's. The
    same helper is in land_connection_lost_test.py; the two gates should not differ here.
    """
    import ctypes
    os.setsid()
    PR_SET_PDEATHSIG = 1
    ctypes.CDLL('libc.so.6', use_errno=True).prctl(PR_SET_PDEATHSIG, signal.SIGKILL, 0, 0, 0)
    if os.getppid() == 1:        # the parent died during the fork; do not outlive it
        os._exit(0)


GROUPS = []


def reap_groups(*_):
    """Kill every process group this test started, and say nothing if already gone.

    Part C runs mochid UNDER strace, so the Popen handle is strace's: signalling it
    left the daemon behind, which is how a mochid stayed on port 36187 after a cut-off
    run and had to be traced and stopped by hand. `start_new_session` makes strace a
    group leader, so the group is the right unit -- it covers strace and the daemon it
    spawned. The .sh wrapper uses `exec`, so a shell trap would never run; this has to
    be here.
    """
    for pid in GROUPS:
        try:
            os.killpg(pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError, OSError):
            pass
    del GROUPS[:]


def on_term(signum, _frame):
    reap_groups()
    os._exit(128 + signum)


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def probe_cost(path, n):
    """Mean microseconds for one open+read+close of `path`."""
    t0 = time.perf_counter()
    for _ in range(n):
        fd = os.open(path, os.O_RDONLY)
        try:
            os.read(fd, 4096)
        finally:
            os.close(fd)
    return (time.perf_counter() - t0) * 1e6 / n


def part_b(hold_mb=384, n=200):
    """smaps_rollup must cost many times statm on a process of real size."""
    holder = subprocess.Popen(
        [sys.executable, '-c',
         f"b=bytearray({hold_mb}*1024*1024)\n"
         "for i in range(0, len(b), 4096): b[i] = 1\n"
         "import sys; print('up', flush=True)\n"
         "import time; time.sleep(300)\n"],
        stdout=subprocess.PIPE, text=True)
    try:
        if (holder.stdout.readline() or '').strip() != 'up':
            return None, 'the holder process did not start'
        pid = holder.pid
        rss_kb = int(Path(f'/proc/{pid}/statm').read_text().split()[1]) * PAGE // 1024
        if rss_kb < hold_mb * 1024 // 2:
            return None, f'the holder only reached {rss_kb} kB resident'
        return (rss_kb, probe_cost(f'/proc/{pid}/smaps_rollup', n),
                probe_cost(f'/proc/{pid}/statm', n)), None
    finally:
        holder.kill()
        holder.wait()


def wait_ready(daemon, logfile, what):
    for _ in range(3000):
        if daemon.poll() is not None:
            return f'the daemon exited during boot ({what})'
        if 'ready on' in logfile.read_text(errors='replace'):
            return None
        time.sleep(0.1)
    return f'the daemon never became ready ({what})'


def serve(mochid, store, cap_mb, logpath, env, port, strace_to=None):
    """Start a daemon with a given per-child cap; return it, its log handle and url.

    The PORT is passed in and reused across the setup and landing daemons: a workspace
    records the project it was made against, and a new port is a different remote, so
    the landing is refused by the project-id guard (C27-R-project-id) before the cap is
    ever reached.
    """
    cmd = [str(mochid), 'serve', '--hot', '--port', str(port), '--plan-pool', '1',
           '--footprint', '--land-mem-mb', str(cap_mb)]
    if strace_to:
        cmd = ['strace', '-f', '-e', 'trace=openat', '-o', str(strace_to)] + cmd
    log = logpath.open('w')
    daemon = subprocess.Popen(cmd, cwd=store, env=env, stdout=log, stderr=log,
                              preexec_fn=die_with_parent)
    GROUPS.append(daemon.pid)
    return daemon, log, f'http://127.0.0.1:{port}'


def stop(daemon, log):
    try:
        os.killpg(os.getpgid(daemon.pid), signal.SIGKILL)
    except (ProcessLookupError, PermissionError, OSError):
        pass
    try:
        GROUPS.remove(daemon.pid)
    except ValueError:
        pass
    try:
        daemon.wait(timeout=60)
    except subprocess.TimeoutExpired:
        daemon.kill()
    log.close()


def land_under_cap(mochi, mochid, work, src, cap_mb, strace_to=None, files=0):
    """Land one edit against a daemon whose per-child cap is `cap_mb`.

    The WORKSPACE is made first, against a daemon with a generous cap, and the capped
    daemon is started only for the landing. `workspace new` plans in a child of its own,
    so once the cap is actually enforced between samples (C31-R-join-gates) a 1 MB cap
    refuses the setup as well as the landing -- which is correct, and meant the fixture
    could no longer create the workspace it was going to land. The assertions are
    unchanged: what is under test is still a LANDING under the cap.

    Returns (reply_text, client_exit, plan_ms, daemon_log).
    """
    env = dict(os.environ)
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_READS_LOG'):
        env.pop(key, None)
    env['MOCHI_DISK_FLOOR'] = '0'
    store, client = work / 'store', work / 'client'
    store.mkdir(parents=True)
    client.mkdir(parents=True)
    subprocess.run([str(mochi), 'init'], cwd=store, env=env, check=True,
                   capture_output=True)
    subprocess.run([str(mochi), 'snapshot', '--agent', 'gate', '--intent',
                    'the fixture', str(src)], cwd=store, env=env, check=True,
                   capture_output=True)
    # A log PER daemon: with one appended file, `wait_ready` found the first daemon's
    # "ready on" line and reported the second ready before it had started, so the
    # landing could not connect and every case failed on a curl (7).
    setup_log, cap_log = work / 'daemon-setup.log', work / 'daemon-cap.log'
    port = free_port()

    SETUP_CAP = 8000
    daemon, log, url = serve(mochid, store, SETUP_CAP, setup_log, env, port)
    try:
        err = wait_ready(daemon, setup_log, 'setup')
        if err:
            return None, None, None, err
        subprocess.run([str(mochi), 'workspace', 'new', 'w', '--base', 'head',
                        '--remote', url], cwd=client, env=env, check=True,
                       capture_output=True, timeout=600)
    finally:
        stop(daemon, log)

    ws = client / 'ws/w'
    for i in range(min(files, 40) or 1):
        (ws / f'f{i:04d}.txt').write_text(f'an edit the landing carries {i}\n')

    daemon, log, url = serve(mochid, store, cap_mb, cap_log, env, port, strace_to)
    try:
        err = wait_ready(daemon, cap_log, f'cap {cap_mb} MB')
        if err:
            return None, None, None, err
        t0 = time.monotonic()
        land = subprocess.run([str(mochi), 'land', '--agent', 'gate', '--intent',
                               'a landing under a memory cap', 'w', '--remote', url],
                              cwd=client, env=env, capture_output=True, timeout=1800)
        plan_ms = (time.monotonic() - t0) * 1000
        reply = (land.stdout + land.stderr).decode('utf-8', 'replace')
        return reply, land.returncode, plan_ms, cap_log.read_text(errors='replace')
    finally:
        stop(daemon, log)


def main():
    signal.signal(signal.SIGTERM, on_term)
    signal.signal(signal.SIGINT, on_term)
    try:
        return _main()
    finally:
        reap_groups()


def _main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    ap.add_argument('--files', type=int, default=1200,
                    help='fixture size; the plan must span a few 100 ms probe ticks')
    args = ap.parse_args()
    if sys.platform != 'linux':
        print('skip: /proc/PID/smaps_rollup and the planning child are Linux-only')
        return 0
    mochi, mochid = Path(args.mochi).resolve(), Path(args.mochid).resolve()
    for p in (mochi, mochid):
        if not p.exists():
            print(f'setup: {p} does not exist', file=sys.stderr)
            return 2

    failures = []
    root = Path(tempfile.mkdtemp(prefix='child-cap-probe-'))
    try:
        # ---- B: the premise ------------------------------------------------
        got, err = part_b()
        if err:
            print(f'setup: part B: {err}', file=sys.stderr)
            return 2
        rss_kb, smaps_us, statm_us = got
        ratio = smaps_us / statm_us if statm_us else 0
        print(f'B: a {rss_kb/1024:.0f} MB process: smaps_rollup {smaps_us:.1f} us, '
              f'statm {statm_us:.1f} us, ratio {ratio:.0f}x '
              f'({smaps_us/1000*(1000/SAMPLE_MS):.1f} ms a second per watched child)')
        if ratio < 20:
            failures.append(f'B: smaps_rollup is only {ratio:.1f}x statm on a '
                            f'{rss_kb/1024:.0f} MB process; the screen assumes far more')

        src = root / 'src'
        src.mkdir()
        for i in range(args.files):
            (src / f'f{i:04d}.txt').write_text(f'line one of {i}\nline two of {i}\n')

        # ---- A: the cap still fires -----------------------------------------
        reply, code, _, log = land_under_cap(mochi, mochid, root / 'a', src, 1,
                                             files=args.files)
        if reply is None:
            print(f'setup: part A: {log}', file=sys.stderr)
            return 2
        low = reply.lower()
        print(f'A: cap 1 MB -> client exit {code}; reply: {reply.strip()[:140]!r}')
        if code == 0:
            failures.append('A: a landing with a 1 MB child cap SUCCEEDED; the cap is '
                            'no longer enforced')
        elif 'memory' not in low:
            failures.append(f'A: refused but the reply does not say memory: '
                            f'{reply.strip()[:160]!r}')
        if 'crash' in low or 'without a usable plan' in low:
            failures.append('A: the cap was reported as a dead child, which is the '
                            'C27-R-childcap misreport')

        # ---- C: no page-table walk under a cap the child is far below --------
        if not shutil.which('strace'):
            print('C: skipped, no strace on this machine')
        else:
            trace = root / 'openat.txt'
            reply, code, plan_ms, log = land_under_cap(
                mochi, mochid, root / 'c', src, 8000, strace_to=trace,
                files=args.files)
            if reply is None:
                print(f'setup: part C: {log}', file=sys.stderr)
                return 2
            text = trace.read_text(errors='replace') if trace.exists() else ''
            opens = len(re.findall(r'openat\([^)]*smaps_rollup', text))
            ticks = plan_ms / SAMPLE_MS if plan_ms else 0
            print(f'C: cap 8000 MB -> client exit {code}; the landing took '
                  f'{plan_ms:.0f} ms ({ticks:.0f} probe ticks); '
                  f'smaps_rollup opened {opens} time(s)')
            if code != 0:
                failures.append(f'C: the landing under a generous cap failed '
                                f'(exit {code}): {reply.strip()[:160]!r}')
            elif opens > 0:
                failures.append(f'C: the parent opened smaps_rollup {opens} time(s) '
                                f'for a child far below the cap; each one walks the '
                                f'child\'s whole page table')
            elif ticks < 3:
                print(f'C: NOTE the landing only spanned {ticks:.0f} probe ticks, so '
                      f'0 opens is weak evidence; raise --files for a longer plan')
    finally:
        shutil.rmtree(root, ignore_errors=True)

    if failures:
        print('REPRODUCED: ' + '; '.join(failures))
        return 1
    print('ok: the cap still fires, and it no longer walks the page table to enforce it')
    return 0


if __name__ == '__main__':
    sys.exit(main())
