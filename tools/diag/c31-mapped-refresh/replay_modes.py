#!/usr/bin/env python3
"""C31-G7 / C27-S4-P0: one refresh, timed in the loaded and the mapped parent.

The question this answers is the one gate left before production can be flipped
to the mapped daemon: a refresh in mapped mode must be within about 1.2 times
the loaded one (landing is already 0.92x). Both modes run against a **private
copy** of the same production store, with the same client, the same workspace
and the same daemon flags; only `--footprint` / `--no-mapped` differ. Nothing
touches the real store.

Each run: copy the seed store, boot the daemon, make a workspace against it,
then time one `mochi refresh`. The server-side number is the daemon's own
journal line for that request (`kind=refresh ms=`), which is the planning cost
without the client and the wire; `client_seconds` is the whole call.

    replay_modes.py MOCHID MOCHI SEED OUT [--runs 2] [--edit]

`--edit` writes one line into a file of the workspace first, so the refresh has
a real workspace to project rather than a clean one.
"""
import argparse, json, os, pathlib, re, shutil, socket, subprocess, sys, threading, time

p = argparse.ArgumentParser()
p.add_argument('mochid', type=pathlib.Path)
p.add_argument('mochi', type=pathlib.Path)
p.add_argument('seed', type=pathlib.Path)
p.add_argument('out', type=pathlib.Path)
p.add_argument('--runs', type=int, default=2)
p.add_argument('--edit', action='store_true')
p.add_argument('--only', choices=['loaded', 'mapped'], help='one mode only')
p.add_argument('--extra', default='', help='extra daemon flags, space separated')
p.add_argument('--flags', action='store_true',
               help="write .mochi-flags first (mochid flags-table), as a deployed store has")
p.add_argument('--behind', type=int, default=0, metavar='K',
               help="check the workspace out K changes behind head, so the refresh has main to "
                    "cross; 0 (the default) is the base=head case")
a = p.parse_args()

mochid, mochi, seed, out = (x.resolve() for x in (a.mochid, a.mochi, a.seed, a.out))
out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G')
for k in ['MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT']:
    env.pop(k, None)


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def rss_of(pid):
    try:
        status = pathlib.Path(f'/proc/{pid}/status').read_text().splitlines()
        return max([int(l.split()[1]) for l in status if l.startswith(('VmRSS:', 'VmHWM:'))] or [0])
    except (OSError, ValueError):
        return 0


def peak_sampler(pid, stop, peak):
    """The parent and whatever planning children it forks (the cap counts the
    child's own memory, so the child is the number that matters here)."""
    while not stop.is_set():
        peak['parent_peak_kb'] = max(peak['parent_peak_kb'], rss_of(pid))
        try:
            kids = set()
            for f in pathlib.Path(f'/proc/{pid}/task').glob('*/children'):
                try:
                    kids.update(map(int, f.read_text().split()))
                except OSError:
                    pass
            for q in kids:
                peak['child_peak_kb'] = max(peak['child_peak_kb'], rss_of(q))
                try:
                    private = sum(int(l.split()[1]) for l in
                                  pathlib.Path(f'/proc/{q}/smaps_rollup').read_text().splitlines()
                                  if l.startswith(('Private_Clean:', 'Private_Dirty:')))
                    peak['child_private_kb'] = max(peak['child_private_kb'], private)
                except (OSError, ValueError):
                    pass
        except OSError:
            pass
        stop.wait(.25)


def one(mode, i):
    """One boot and one refresh in `mode`; returns the measurements."""
    run = out / f'{mode}-{i}'
    if run.exists():
        shutil.rmtree(run)
    store, clients = run / 'store', run / 'clients'
    (store / '.mochi').mkdir(parents=True)
    clients.mkdir(parents=True)
    for f in ['objects', 'log']:
        subprocess.run(['cp', '--reflink=auto', str(seed / '.mochi' / f),
                        str(store / '.mochi' / f)], check=True)
    if a.flags:
        t0 = time.monotonic()
        ft = subprocess.run([str(mochid), 'flags-table'], cwd=store, env=env,
                            capture_output=True, text=True, timeout=3600)
        if ft.returncode != 0:
            raise RuntimeError(f'{mode}: flags-table: {ft.stdout}{ft.stderr}')
        (run / 'flags-table.log').write_text(ft.stdout + ft.stderr)
        print(json.dumps({'mode': mode, 'flags_table_seconds': round(time.monotonic() - t0, 1)}),
              flush=True)
    port = free_port()
    url = f'http://127.0.0.1:{port}'
    flags = ['--footprint'] if mode == 'mapped' else ['--no-mapped']
    log = (run / 'daemon.log').open('wb')
    d = subprocess.Popen([str(mochid), 'serve', '--port', str(port), '--hot',
                          '--plan-pool', '1', '--land-hard-ms', '1800000']
                         + flags + a.extra.split(),
                         cwd=store, env=env, stdout=log, stderr=subprocess.STDOUT)
    stop = threading.Event()
    peak = {'parent_peak_kb': 0, 'parent_rss_kb': 0, 'child_peak_kb': 0, 'child_private_kb': 0}
    t = threading.Thread(target=peak_sampler, args=(d.pid, stop, peak))
    t.start()
    try:
        for _ in range(2400):
            if d.poll() is not None:
                raise RuntimeError(f'{mode}: the daemon exited before ready')
            if 'ready on 127.0.0.1:' in (run / 'daemon.log').read_text(errors='replace'):
                break
            time.sleep(.5)
        else:
            raise TimeoutError(f'{mode}: boot')
        ready = (run / 'daemon.log').read_text(errors='replace')
        boot_ms = int(re.search(r'boot (\d+) ms', ready).group(1))
        # a workspace of this store, through this daemon. `--behind K` names a
        # numbered base K changes back, which is what an agent refreshing a main
        # that has moved actually has; base=head only exercises the snapshot.
        base_arg = 'head'
        if a.behind:
            lg = subprocess.run([str(mochi), 'log', '-n', str(a.behind + 1), '--remote', url],
                                cwd=clients, env=env, capture_output=True, text=True, timeout=600)
            if lg.returncode != 0:
                raise RuntimeError(f'{mode}: log: {lg.stdout}{lg.stderr}')
            ids = [m.group(1) for m in
                   (re.match(r'\s*(\d+)\s', l) for l in lg.stdout.splitlines()) if m]
            if len(ids) <= a.behind:
                raise RuntimeError(f'{mode}: main has fewer than {a.behind + 1} changes')
            base_arg = ids[a.behind]
        w = subprocess.run([str(mochi), 'workspace', 'new', 'fx', '--base', base_arg,
                            '--remote', url], cwd=clients, env=env,
                           capture_output=True, text=True, timeout=1800)
        if w.returncode != 0:
            raise RuntimeError(f'{mode}: workspace new: {w.stdout}{w.stderr}')
        base = int(re.search(r'base: (\d+)', w.stdout).group(1))
        if a.edit:
            f = clients / 'ws/fx/README.md'
            if f.exists():
                f.write_text(f.read_text() + f'\n<!-- refresh timing {mode} {i} -->\n')
        start = time.monotonic()
        r = subprocess.run([str(mochi), 'refresh', 'fx', '--json', '--remote', url],
                           cwd=clients, env=env, capture_output=True, text=True, timeout=1810)
        client_seconds = time.monotonic() - start
        (run / 'reply.json').write_text(r.stdout)
        if r.returncode != 0:
            raise RuntimeError(f'{mode}: refresh: {r.stdout}{r.stderr}')
        # the daemon's own line for that request
        server_ms = None
        for line in (run / 'daemon.log').read_text(errors='replace').splitlines():
            m = re.search(r'kind=agent:refresh ws=\S* ms=(\d+)', line)
            if m:
                server_ms = int(m.group(1))
        plan_ms = None
        for line in (run / 'daemon.log').read_text(errors='replace').splitlines():
            m = re.search(r'kind=agent:refresh .*? plan_ms=(\d+)', line)
            if m:
                plan_ms = int(m.group(1))
        return {'mode': mode, 'run': i, 'base': base, 'behind': a.behind, 'boot_ms': boot_ms,
                'server_ms': server_ms, 'plan_ms': plan_ms,
                'client_seconds': round(client_seconds, 2),
                'parent_peak_mb': peak['parent_peak_kb'] // 1024,
                'child_peak_mb': peak['child_peak_kb'] // 1024,
                'child_private_mb': peak['child_private_kb'] // 1024}
    finally:
        d.terminate()
        try:
            d.wait(timeout=20)
        except subprocess.TimeoutExpired:
            d.kill(); d.wait()
        stop.set(); t.join(); log.close()


rows = []
for i in range(1, a.runs + 1):
    for mode in ([a.only] if a.only else ['loaded', 'mapped']):   # paired by default
        row = one(mode, i)
        rows.append(row)
        print(json.dumps(row), flush=True)

summary = {'rows': rows}
for key in ['server_ms', 'plan_ms', 'client_seconds', 'boot_ms', 'parent_peak_mb', 'child_peak_mb']:
    for mode in ['loaded', 'mapped']:
        vals = [r[key] for r in rows if r['mode'] == mode and r[key] is not None]
        if vals:
            summary[f'{mode}_{key}_min'] = min(vals)
            summary[f'{mode}_{key}_median'] = sorted(vals)[len(vals) // 2]
for key in ['server_ms', 'plan_ms', 'client_seconds']:
    lo = summary.get(f'loaded_{key}_median')
    mp = summary.get(f'mapped_{key}_median')
    if lo and mp:
        summary[f'{key}_ratio'] = round(mp / lo, 3)
(out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({k: v for k, v in summary.items() if k != 'rows'}, indent=2))
