#!/usr/bin/env python3
"""Common native CLI commands on a fresh private copy of hosted Cove.

Never issues a production write. OUT must not exist. Each request records a
separate memory window; fork-shared RSS is never added. /usr/bin/time reports
the client's own native-process high-water mark. Daemon RSS/private/PSS are
sampled lower bounds. All owned processes are stopped on success or failure.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import socket
import subprocess
import threading
import time


def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def save(p, value):
    q = p.with_suffix(p.suffix + '.tmp')
    q.write_text(json.dumps(value, indent=2) + '\n')
    q.replace(p)


class Memory:
    def __init__(self, proc, out):
        self.proc, self.out = proc, out
        self.stop = threading.Event()
        self.lock = threading.Lock()
        self.window = {}
        self.thread = threading.Thread(target=self.loop, daemon=True)
        self.thread.start()

    def reset(self):
        with self.lock:
            self.window = {}
        self.sample()

    def sample(self):
        pending, rows = [self.proc.pid], []
        while pending:
            pid = pending.pop()
            try:
                base = Path('/proc') / str(pid)
                status = (base / 'status').read_text()
                rss = int(re.search(r'^VmRSS:\s+(\d+)', status, re.M)[1])
                roll = (base / 'smaps_rollup').read_text()
                private = sum(int(n) for n in re.findall(r'^Private_(?:Clean|Dirty):\s+(\d+)', roll, re.M))
                pss = int(re.search(r'^Pss:\s+(\d+)', roll, re.M)[1])
                rows.append(dict(pid=pid, role='parent' if pid == self.proc.pid else 'child',
                                 rss_kib=rss, private_kib=private, pss_kib=pss))
                children = set()
                for task in (base / 'task').iterdir():
                    try:
                        children.update(map(int, (task / 'children').read_text().split()))
                    except OSError:
                        pass
                pending.extend(children)
            except (OSError, TypeError, ValueError):
                pass
        with self.lock:
            for row in rows:
                for key in ['rss_kib', 'private_kib', 'pss_kib']:
                    label = row['role'] + '_' + key
                    self.window[label] = max(self.window.get(label, 0), row[key])
            self.window['concurrent_pss_kib'] = max(self.window.get('concurrent_pss_kib', 0),
                                                     sum(r['pss_kib'] for r in rows))
            return rows

    def finish(self):
        self.sample()
        with self.lock:
            return dict(self.window)

    def loop(self):
        with (self.out / 'memory.jsonl').open('w') as f:
            while not self.stop.wait(.1):
                f.write(json.dumps(dict(mono_ns=time.monotonic_ns(), rows=self.sample())) + '\n')
                f.flush()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin', type=Path, required=True)
    ap.add_argument('--fixture', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--samples', type=int, default=3)
    ap.add_argument('--mode', choices=['loaded', 'mapped'], default='loaded')
    args = ap.parse_args()
    bins, fixture, out = (p.resolve() for p in [args.bin, args.fixture, args.out])
    assert not out.exists() and fixture not in out.parents
    (out / 'store/.mochi').mkdir(parents=True)
    (out / 'client').mkdir()
    for name in ['objects', 'log']:
        subprocess.run(['cp', '--reflink=auto', str(fixture / '.mochi' / name),
                        str(out / 'store/.mochi' / name)], check=True)
    (out / 'token').write_text('private-cove-dogfood\n')
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_AUTO_UPGRADE='0', MOCHI_CAS='0',
               MOCHI_TOKEN='private-cove-dogfood', MOCHI_DISK_FLOOR='1G',
               PYTHONDONTWRITEBYTECODE='1')
    for key in ['MOCHI_REMOTE', 'MOCHID_FOOTPRINT', 'MOCHI_LEANFACTS']:
        env.pop(key, None)
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    url = f'http://127.0.0.1:{port}'
    report = dict(mode=args.mode, seed={n: sha(fixture / '.mochi' / n) for n in ['objects', 'log']},
                  binaries={n: sha(bins / n) for n in ['mochi', 'mochid']}, requests=[], passed=False,
                  memory_note='100ms sampled per-command daemon peaks; RSS of forks not summed; client GNU time max RSS',
                  source='https://mochi.kirancodes.me/cove')
    command = ['nice', '-n', '10', str(bins / 'mochid'), 'serve', '--hot',
               '--no-mapped' if args.mode == 'loaded' else '--footprint',
               '--plan-pool', '1', '--land-mem-mb', '3222', '--port', str(port),
               '--token-file', str(out / 'token')]
    report['serve_command'] = command
    journal = out / 'daemon.log'
    begin = time.monotonic()
    with journal.open('w') as log:
        proc = subprocess.Popen(command, cwd=out / 'store', env=env, stdout=log, stderr=log,
                                start_new_session=True)
        mem = Memory(proc, out)
        try:
            while 'ready on' not in journal.read_text():
                if proc.poll() is not None or time.monotonic() - begin > 600:
                    raise RuntimeError('private daemon boot failed/timed out')
                time.sleep(.1)
            report['boot_s'] = time.monotonic() - begin
            report['boot_memory'] = mem.finish()
            save(out / 'report.json', report)

            def cli(label, kind, argv):
                cmd = [str(bins / 'mochi'), *argv]
                if argv[0] != 'clone':
                    cmd += ['--remote', url]
                timing = out / (label + '.time')
                start, pos = time.monotonic(), journal.stat().st_size
                mem.reset()
                with (out / (label + '.out')).open('wb') as so, (out / (label + '.err')).open('wb') as se:
                    child = subprocess.Popen(['/usr/bin/time', '-v', '-o', str(timing), *cmd],
                                             cwd=out / 'client', env=env, stdout=so, stderr=se,
                                             start_new_session=True)
                    try:
                        code = child.wait(timeout=600)
                    except BaseException:
                        os.killpg(child.pid, signal.SIGTERM)
                        child.wait(timeout=10)
                        raise
                seconds = time.monotonic() - start
                peaks = mem.finish()
                stats = timing.read_text()
                with journal.open() as f:
                    f.seek(pos)
                    lines = f.read().splitlines()
                row = dict(label=label, kind=kind, argv=cmd, exit=code, seconds=seconds,
                           client_peak_kib=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)', stats)[1]),
                           client_user_s=float(re.search(r'User time \(seconds\): ([\d.]+)', stats)[1]),
                           client_system_s=float(re.search(r'System time \(seconds\): ([\d.]+)', stats)[1]),
                           daemon=peaks, journal=lines,
                           stdout_bytes=(out / (label + '.out')).stat().st_size,
                           stdout_sha256=sha(out / (label + '.out')))
                report['requests'].append(row)
                save(out / 'report.json', report)
                print(json.dumps(row), flush=True)
                if code != 0:
                    raise RuntimeError(f'{label} exit {code}')
                return (out / (label + '.out')).read_bytes()

            cli('clone', 'clone', ['clone', url, 'archive'])
            assert all(sha(out / 'client/archive/.mochi' / n) == report['seed'][n] for n in ['objects', 'log'])
            for i in range(args.samples):
                cli(f'workspace-new-{i}', 'workspace-new', ['workspace', 'new', f'bench{i}', '--base', 'head', '--json'])
                cli(f'refresh-setup-{i}', 'setup', ['workspace', 'new', f'stale{i}', '--base', 'head', '--json'])
            ws = out / 'client/ws/bench0'
            paths = sorted(str(p.relative_to(ws)) for p in ws.rglob('*')
                           if p.is_file() and '.mochi' not in p.relative_to(ws).parts)
            report['initial_files'] = len(paths)
            target = next((p for p in paths if p.lower().startswith('readme')), paths[0])
            report['edited_path'] = target
            original = (ws / target).read_bytes()
            for i in range(args.samples):
                cli(f'status-{i}', 'status', ['workspace', 'status', 'bench0', '--json'])
                cli(f'log-{i}', 'log', ['log', '-n', '20'])
                cli(f'show-{i}', 'show', ['show', target])
            for i in range(args.samples):
                (ws / target).write_bytes(original + f'\nPrivate Cove dogfood edit {i}.\n'.encode())
                try:
                    ans = json.loads(cli(f'land-{i}', 'land-small', ['land', '--agent', 'cove-dogfood',
                                         '--intent', f'Private small edit {i}', 'bench0', '--json']))
                    assert ans['ok'] and ans['flags'] == ['clean']
                finally:
                    cli(f'land-status-{i}', 'post-land-status', ['workspace', 'status', 'bench0', '--json'])
            final = (ws / target).read_bytes()
            for i in range(args.samples):
                stale = out / f'client/ws/stale{i}'
                local = stale / 'private-cove-uncommitted.txt'
                local.write_text('Keep this independent uncommitted edit.\n')
                backup = out / f'stale{i}.bak'
                subprocess.run(['cp', '-a', str(stale), str(backup)], check=True)
                try:
                    ans = json.loads(cli(f'refresh-{i}', 'refresh', ['refresh', f'stale{i}', '--json']))
                    assert ans['ok']
                finally:
                    with (out / f'refresh-{i}.full-diff').open('wb') as diff:
                        rc = subprocess.run(['diff', '-r', str(backup), str(stale)], stdout=diff).returncode
                        assert rc in [0, 1]
                assert local.read_text() == 'Keep this independent uncommitted edit.\n'
                assert (stale / target).read_bytes() == final
            report['final_store'] = {n: sha(out / 'store/.mochi' / n) for n in ['objects', 'log']}
            assert report['seed'] == {n: sha(fixture / '.mochi' / n) for n in ['objects', 'log']}
            report['passed'] = True
        except Exception as e:
            report['error'] = type(e).__name__ + ': ' + str(e)
            print(report['error'], flush=True)
        finally:
            save(out / 'report.json', report)
            mem.stop.set()
            mem.thread.join(timeout=5)
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
