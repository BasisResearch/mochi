#!/usr/bin/env python3
"""Everyday request scaling on one new private copy; never query production.

Outputs and generated stores stay in OUT, outside the immutable fixture. All
measured CLI calls use one loopback daemon. Boot is reported separately. Sampled
CPU/runqueue counters are lower bounds for children that exit between polls.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import signal
import socket
import subprocess
import threading
import time


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def save(path, obj):
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(obj, indent=2) + '\n')
    temp.replace(path)


def process(pid):
    p = Path('/proc') / str(pid)
    stat = (p / 'stat').read_text().rsplit(')', 1)[1].split()
    status = (p / 'status').read_text().splitlines()
    row = dict(pid=pid, start_ticks=int(stat[19]), nice=int(stat[16]),
               cpu_ticks=int(stat[11]) + int(stat[12]), threads={})
    for line in status:
        if line.startswith(('VmRSS:', 'VmHWM:')):
            k, v, *_ = line.split()
            row[k[:-1] + '_kib'] = int(v)
    children = set()
    for task in (p / 'task').iterdir():
        try:
            children.update(map(int, (task / 'children').read_text().split()))
            st = (task / 'stat').read_text().rsplit(')', 1)[1].split()
            run, wait, *_ = map(int, (task / 'schedstat').read_text().split())
            row['threads'][task.name] = dict(start_ticks=int(st[19]), run_ns=run, wait_ns=wait)
        except (OSError, ValueError):
            pass
    return row, children


class Sampler:
    def __init__(self, proc, out):
        self.proc, self.out = proc, out
        self.stop, self.lock = threading.Event(), threading.Lock()
        self.known, self.latest, self.maxima = {proc.pid}, {}, {}
        self.thread = threading.Thread(target=self.loop, daemon=True)
        self.thread.start()

    def sample(self):
        pending = list(self.known)
        rows = []
        for pid in pending:
            try:
                row, children = process(pid)
                for child in children - self.known:
                    self.known.add(child)
                    pending.append(child)
                rows.append(row)
            except (OSError, ValueError, IndexError):
                pass
        with self.lock:
            for row in rows:
                pid = str(row['pid'])
                prior = self.latest.get(pid)
                if prior and prior['start_ticks'] != row['start_ticks']:
                    raise RuntimeError('owned PID reused')
                self.latest[pid] = row
                for key in ['VmRSS_kib', 'VmHWM_kib']:
                    label = ('parent_' if int(pid) == self.proc.pid else 'child_') + key
                    self.maxima[label] = max(self.maxima.get(label, 0), row.get(key, 0))
            return json.loads(json.dumps(self.latest))

    def loop(self):
        with (self.out / 'samples.jsonl').open('w') as stream:
            while not self.stop.wait(.25):
                stream.write(json.dumps(dict(mono_ns=time.monotonic_ns(), processes=self.sample())) + '\n')
                stream.flush()


def counter_delta(before, after, parent):
    tick = os.sysconf('SC_CLK_TCK')
    rows = []
    for pid, row in after.items():
        old = before.get(pid, {})
        if old:
            assert row['start_ticks'] == old['start_ticks']
        run = wait = 0
        for tid, data in row['threads'].items():
            initial = old.get('threads', {}).get(tid, {})
            if initial:
                assert initial['start_ticks'] == data['start_ticks']
            run += data['run_ns'] - initial.get('run_ns', 0)
            wait += data['wait_ns'] - initial.get('wait_ns', 0)
        rows.append(dict(pid=pid, role='parent' if int(pid) == parent else 'child', nice=row['nice'],
                         sampled_cpu_s=(row['cpu_ticks'] - old.get('cpu_ticks', 0)) / tick,
                         sampled_run_s=run / 1e9, sampled_wait_s=wait / 1e9,
                         peak_kib=row.get('VmHWM_kib')))
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin', type=Path, required=True)
    ap.add_argument('--fixture', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--boot-timeout', type=int, default=1800)
    ap.add_argument('--request-timeout', type=int, default=1800)
    ap.add_argument('--samples', type=int, default=3)
    ap.add_argument('--nice', type=int, default=10, choices=range(20))
    args = ap.parse_args()
    bins, fixture, out = (p.resolve() for p in (args.bin, args.fixture, args.out))
    if out.exists() or fixture == out or fixture in out.parents:
        ap.error('OUT must be new and outside the immutable fixture')
    (out / 'store/.mochi').mkdir(parents=True)
    (out / 'client').mkdir()
    for name in ['objects', 'log']:
        subprocess.run(['cp', '--reflink=auto', str(fixture / '.mochi' / name),
                        str(out / 'store/.mochi' / name)], check=True)
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_CAS='0', MOCHI_AUTO_UPGRADE='0',
               MOCHI_DISK_FLOOR='1G', MOCHI_TOKEN='private-request-scale', PYTHONDONTWRITEBYTECODE='1')
    for key in ['MOCHI_REMOTE', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT']:
        env.pop(key, None)
    (out / 'token').write_text('private-request-scale\n')
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        port = s.getsockname()[1]
    url = f'http://127.0.0.1:{port}'
    report = dict(fixture=str(fixture), binaries={n: digest(bins / n) for n in ['mochi', 'mochid']},
                  seed={n: digest(fixture / '.mochi' / n) for n in ['objects', 'log']},
                  url=url, requests=[], passed=False, nice_increment=args.nice,
                  counter_note='250ms polling; sampled child exit CPU/wait are lower bounds')
    save(out / 'report.json', report)
    command = ['nice', '-n', str(args.nice), str(bins / 'mochid'), 'serve', '--hot', '--no-mapped',
               '--plan-pool', '1', '--port', str(port), '--token-file', str(out / 'token'),
               '--land-hard-ms', str(args.request_timeout * 1000), '--land-mem-mb', '16384']
    report['serve_command'] = command
    log_path = out / 'daemon.log'
    begin = time.monotonic()
    with log_path.open('w') as log:
        proc = subprocess.Popen(command, cwd=out / 'store', env=env, stdout=log, stderr=log,
                                start_new_session=True)
        sampler = Sampler(proc, out)
        try:
            while 'ready on' not in log_path.read_text():
                if proc.poll() is not None or time.monotonic() - begin > args.boot_timeout:
                    raise RuntimeError('private daemon failed or exceeded boot timeout')
                if (out / 'STOP').exists():
                    raise RuntimeError('owned replay STOP requested')
                time.sleep(.2)
            report['boot_s'] = time.monotonic() - begin
            report['boot_memory'] = sampler.sample()
            print(json.dumps(dict(boot_s=report['boot_s'])), flush=True)

            def cli(label, kind, argv, expected=(0,)):
                before = sampler.sample()
                usage = resource.getrusage(resource.RUSAGE_CHILDREN)
                journal_pos = log_path.stat().st_size
                start = time.monotonic_ns()
                stdout, stderr = out / (label + '.out'), out / (label + '.err')
                with stdout.open('wb') as so, stderr.open('wb') as se:
                    cmd = [str(bins / 'mochi'), *argv]
                    if argv[0] != 'clone':
                        cmd += ['--remote', url]
                    p = subprocess.Popen(cmd, cwd=out / 'client', env=env, stdout=so, stderr=se,
                                         start_new_session=True)
                    try:
                        code = p.wait(timeout=args.request_timeout + 30)
                    except BaseException:
                        os.killpg(p.pid, signal.SIGTERM)
                        p.wait(timeout=10)
                        raise
                end = time.monotonic_ns()
                later = resource.getrusage(resource.RUSAGE_CHILDREN)
                after = sampler.sample()
                with log_path.open('rb') as f:
                    f.seek(journal_pos)
                    journal = f.read().decode(errors='replace').splitlines()
                row = dict(label=label, kind=kind, args=argv, exit=code, seconds=(end-start)/1e9,
                           client_cpu_s=(later.ru_utime + later.ru_stime - usage.ru_utime - usage.ru_stime),
                           counters=counter_delta(before, after, proc.pid),
                           journal=journal, stdout_bytes=stdout.stat().st_size, stdout_sha256=digest(stdout),
                           start_mono_ns=start, end_mono_ns=end)
                report['requests'].append(row)
                save(out / 'report.json', report)
                print(json.dumps(row), flush=True)
                if code not in expected:
                    raise RuntimeError(f'{label} exit{code}; see {stderr}')
                return stdout.read_bytes()

            def repeated(label, kind, argv, expected=(0,)):
                for n in range(args.samples):
                    cli(f'{label}-{n}', kind, argv, expected)

            cli('workspace-new', 'workspace-new', ['workspace', 'new', 'bench', '--base', 'head', '--json'])
            cli('refresh-setup', 'setup', ['workspace', 'new', 'stale', '--base', 'head', '--json'])
            ws = out / 'client/ws/bench'
            report['initial_files'] = sum(p.is_file() for p in ws.rglob('*') if '.mochi' not in p.relative_to(ws).parts)
            repeated('status', 'status', ['workspace', 'status', 'bench', '--json'])
            repeated('log', 'log', ['log', '-n', '20'])
            repeated('conflicts', 'conflicts', ['conflicts', '--json'], (0, 4))
            small = b''.join(f'C27 request-scale small row {i:04d}\n'.encode() for i in range(32))
            big = b''.join(f'C27 request-scale big row {i:04d}: '.encode() + b'x' * 64 + b'\n' for i in range(2590))
            report['workload'] = dict(small_bytes=len(small), small_lines=32, big_bytes=len(big), big_lines=2590,
                                      small_sha256=hashlib.sha256(small).hexdigest(), big_sha256=hashlib.sha256(big).hexdigest())
            (ws / 'c27-scale-small.txt').write_bytes(small)
            ans = json.loads(cli('land-small', 'land-small', ['land', '--agent', 'request-scale',
                                  '--intent', 'private identical small workload', 'bench', '--json']))
            assert ans['ok'] and ans['flags'] == ['clean']
            repeated('show', 'show', ['show', 'c27-scale-small.txt'])
            (ws / 'c27-scale-big.txt').write_bytes(big)
            ans = json.loads(cli('land-big', 'land-big', ['land', '--agent', 'request-scale',
                                  '--intent', 'private identical big workload', 'bench', '--json']))
            assert ans['ok'] and ans['flags'] == ['clean']
            repeated('diff', 'diff', ['show', str(ans['change'])])
            (out / 'client/ws/stale/c27-scale-refresh.txt').write_text('preserve the same local addition\n')
            ans = json.loads(cli('refresh', 'refresh', ['refresh', 'stale', '--json']))
            assert ans['ok']
            assert (out / 'client/ws/stale/c27-scale-refresh.txt').read_text() == 'preserve the same local addition\n'
            assert (out / 'client/ws/stale/c27-scale-big.txt').read_bytes() == big
            repeated('status-after', 'status-after', ['workspace', 'status', 'stale', '--json'])
            cli('workspace-new-after', 'workspace-new-after', ['workspace', 'new', 'after', '--base', 'head', '--json'])
            cli('clone', 'clone', ['clone', url, 'full-clone'])
            report['final_store'] = {n: digest(out / 'store/.mochi' / n) for n in ['objects', 'log']}
            assert report['final_store'] == {n: digest(out / 'client/full-clone/.mochi' / n) for n in ['objects', 'log']}
            assert report['seed'] == {n: digest(fixture / '.mochi' / n) for n in ['objects', 'log']}
            report['passed'] = True
        except Exception as exc:
            report['error'] = type(exc).__name__ + ': ' + str(exc)
            print(report['error'], flush=True)
        finally:
            report['memory_peaks'] = sampler.maxima
            save(out / 'report.json', report)
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
            sampler.stop.set()
            sampler.thread.join(timeout=2)
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
