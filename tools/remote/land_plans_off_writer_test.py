#!/usr/bin/env python3
"""A landing that is still planning must not hold the writer.

2229 planned for 392 s and then 506 s while holding the only writer, and every other write on
the server waited behind it. Here the landing's planning child is stopped with SIGSTOP, so it
plans for as long as the test likes:
  1. another agent's `workspace new`, `workspace rm` and `refresh` are answered meanwhile;
  2. a second landing waits its turn and is not lost;
  3. released, both landings land clean, with both edits on main;
  4. when main moves during the plan (`workspace new --base head` publishes a merge of two
     heads), the landing is planned again on the new main and still lands.
Usage: land_plans_off_writer_test.py --mochi PATH --mochid PATH
"""
import argparse, os, signal, socket, subprocess, sys, tempfile, time
from pathlib import Path

LIMIT = 15  # seconds an unrelated write may take while the landing is stopped


def fail(msg):
    print(f'REPRODUCED: {msg}')
    sys.exit(1)


def descendants(pid):
    out = set()
    try:
        for task in Path(f'/proc/{pid}/task').iterdir():
            out.update(int(x) for x in (task / 'children').read_text().split())
    except OSError:
        pass
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    a = ap.parse_args()
    if sys.platform != 'linux':
        print('skip: planning children and /proc are Linux-only')
        return
    env = {k: v for k, v in os.environ.items() if k not in ('MOCHI_REMOTE', 'MOCHI_TOKEN')}
    env.update(MOCHI_DISK_FLOOR='0', MOCHI_TELEMETRY='0')
    with tempfile.TemporaryDirectory(prefix='land-off-writer-') as tmp:
        root = Path(tmp)
        store, client, src = root / 'store', root / 'client', root / 'src'
        for d in (store, client, src):
            d.mkdir()
        for i in range(400):
            (src / f'f{i:04d}.txt').write_text(f'one {i}\ntwo {i}\n')

        def run(*args, cwd=client, timeout=120, ok=(0,)):
            r = subprocess.run([a.mochi, *args], cwd=cwd, env=env, text=True, timeout=timeout,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if r.returncode not in ok:
                fail(f'mochi {" ".join(args)} exits {r.returncode}: {r.stdout.strip()[-400:]}')
            return r.stdout

        run('init', cwd=store)
        run('snapshot', '--agent', 'seed', str(src), cwd=store)
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            port = s.getsockname()[1]
        remote = ('--remote', f'http://127.0.0.1:{port}')
        log = (root / 'log').open('w')
        daemon = subprocess.Popen([a.mochid, 'serve', '--hot', '--port', str(port), '--plan-pool', '2'],
                                  cwd=store, env=env, stdout=log, stderr=log, start_new_session=True)
        stopped = None
        try:
            for _ in range(600):
                if 'ready on' in (root / 'log').read_text():
                    break
                time.sleep(0.1)
            else:
                fail('the daemon never became ready (setup, not the bug)')

            def start_stopped(ws):
                """Start `land ws` and stop its planning child."""
                p = subprocess.Popen([a.mochi, 'land', '--agent', ws, '--intent', ws, ws, *remote],
                                     cwd=client, env=env, text=True, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT)
                end = time.monotonic() + 60
                while time.monotonic() < end:
                    # the plan's child, not one a read forks: its landing has been dispatched
                    if 'plan inputs kind=agent:land' in (root / 'log').read_text()[mark:]:
                        for pid in descendants(daemon.pid):
                            os.kill(pid, signal.SIGSTOP)
                            return p, pid
                    if p.poll() is not None:
                        fail(f'the landing ended before its child was seen (setup): {p.stdout.read()}')
                    time.sleep(0.001)
                fail('no planning child appeared (setup, not the bug)')

            for w in ('slow', 'second', 'gone', 'other', 'moved'):
                run('workspace', 'new', w, '--base', '1', *remote)
            (client / 'ws/slow/f0000.txt').write_text('slow\n')
            (client / 'ws/second/f0001.txt').write_text('second\n')
            mark = len((root / 'log').read_text())
            slow, stopped = start_stopped('slow')
            for args in (('workspace', 'new', 'fresh', '--base', '1'), ('workspace', 'rm', 'gone'),
                         ('refresh', 'other')):
                t = time.monotonic()
                try:
                    run(*args, *remote, timeout=LIMIT)
                except subprocess.TimeoutExpired:
                    fail(f'`mochi {" ".join(args)}` waited over {LIMIT} s for another agent\'s '
                         'landing to finish planning')
                print(f'ok: mochi {" ".join(args)} in {time.monotonic() - t:.1f} s beside a stopped landing')
            second = subprocess.Popen([a.mochi, 'land', '--agent', 'second', '--intent', 'second',
                                       'second', *remote], cwd=client, env=env, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            time.sleep(1)
            if slow.poll() is not None or second.poll() is not None:
                fail('a landing was answered while its turn had not come')
            os.kill(stopped, signal.SIGCONT)
            stopped = None
            for name, p in (('slow', slow), ('second', second)):
                out = p.communicate(timeout=60)[0]
                if p.returncode != 0:
                    fail(f'the {name} landing exits {p.returncode}: {out[-400:]}')
            for f, want in (('f0000.txt', 'slow'), ('f0001.txt', 'second')):
                if run('show', f, *remote).strip() != want:
                    fail(f'{f} on main is not the {want} landing\'s')
            print('ok: both landings landed, in turn')
            (client / 'ws/moved/f0002.txt').write_text('moved\n')
            mark = len((root / 'log').read_text())
            moved, stopped = start_stopped('moved')
            before = run('log', '-n', '1', *remote).split()[0]
            run('workspace', 'new', 'merger', '--base', 'head', *remote, timeout=LIMIT)
            if run('log', '-n', '1', *remote).split()[0] == before:
                fail('main did not move while the landing was stopped (setup, not the bug)')
            os.kill(stopped, signal.SIGCONT)
            stopped = None
            out = moved.communicate(timeout=60)[0]
            if moved.returncode != 0:
                fail(f'the landing main moved under exits {moved.returncode}: {out[-400:]}')
            lines = [l for l in (root / 'log').read_text()[mark:].splitlines()
                     if 'request id=' in l and 'kind=agent:land' in l]
            if len(lines) != 1 or ' off_lane=true' not in lines[0] or ' replan_ms=0 ' in lines[0]:
                fail(f'the landing was not planned again ahead of the writer: {lines}')
            for f, want in (('f0000.txt', 'slow'), ('f0001.txt', 'second'), ('f0002.txt', 'moved')):
                if run('show', f, *remote).strip() != want:
                    fail(f'{f} on main is not the {want} landing\'s after main moved')
            print('ok: main moved during the plan; planned again and landed')
        finally:
            if stopped:
                try:
                    os.kill(stopped, signal.SIGCONT)
                except ProcessLookupError:
                    pass
            os.killpg(daemon.pid, signal.SIGKILL)
            daemon.wait()
    print('PASS: a landing plans without holding the writer')


main()
