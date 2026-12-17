#!/usr/bin/env python3
"""Alternate completed lands through two owned loopback daemons at default caps.

No production requests. Input objects/log are immutable; output must be new.
Boot and workspace creation are separate from each timed complete CLI call.
"""
import argparse
from contextlib import ExitStack
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import socket
import statistics
import subprocess
import threading
import time


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def memory(pid):
    try:
        proc = Path('/proc') / str(pid)
        stat = (proc / 'stat').read_text().rsplit(')', 1)[1].split()
        if 'Z' in stat[0]:
            return {}
        row = {'birth': int(stat[19])}
        for line in (proc / 'status').read_text().splitlines():
            if line.startswith(('VmRSS:', 'VmHWM:')):
                row[line.split(':')[0]] = int(line.split()[1])
        row['Pss'] = row['Private'] = 0
        for line in (proc / 'smaps_rollup').read_text().splitlines():
            if line.startswith('Pss:'):
                row['Pss'] = int(line.split()[1])
            if line.startswith(('Private_Clean:', 'Private_Dirty:')):
                row['Private'] += int(line.split()[1])
        return row
    except (OSError, ValueError):
        return {}


class Monitor:
    def __init__(self, proc, path):
        self.proc, self.path = proc, path
        self.stop = threading.Event()
        self.active = threading.Event()
        self.active.set()
        self.lock = threading.Lock()
        self.peak = {}
        self.epoch = 0
        self.thread = threading.Thread(target=self.run, daemon=True)
        self.thread.start()

    def sample(self):
        with self.lock:
            epoch = self.epoch
        ids, todo = {self.proc.pid}, [self.proc.pid]
        for pid in todo:
            try:
                for task in (Path('/proc') / str(pid) / 'task').iterdir():
                    for raw in (task / 'children').read_text().split():
                        child = int(raw)
                        if child not in ids:
                            ids.add(child)
                            todo.append(child)
            except OSError:
                pass
        row, rss, pss = {}, 0, 0
        for pid in ids:
            m = memory(pid)
            rss += m.get('VmRSS', 0)
            pss += m.get('Pss', 0)
            role = 'parent' if pid == self.proc.pid else 'child'
            for k in ['VmRSS', 'VmHWM', 'Pss', 'Private']:
                key = role + '_' + k + '_kB'
                row[key] = max(row.get(key, 0), m.get(k, 0))
        row.update(aggregate_RSS_kB=rss, aggregate_PSS_kB=pss)
        with self.lock:
            if epoch == self.epoch:
                for k, value in row.items():
                    self.peak[k] = max(self.peak.get(k, 0), value)
        return row

    def reset(self):
        with self.lock:
            self.peak = {}
            self.epoch += 1
        self.active.set()

    def result(self):
        self.sample()
        with self.lock:
            row = dict(self.peak)
        self.active.clear()
        return row

    def run(self):
        with self.path.open('w') as stream:
            while not self.stop.is_set():
                if self.active.is_set():
                    stream.write(json.dumps({'ns': time.monotonic_ns(), **self.sample()}) + '\n')
                    stream.flush()
                self.stop.wait(.2)

    def close(self):
        self.stop.set()
        self.thread.join()


def endpoint_prefix(data):
    n = shift = pos = 0
    while True:
        byte = data[pos]
        pos += 1
        n |= (byte & 127) << shift
        if byte < 128:
            return data[pos:pos+n].decode(), data[pos+n:]
        shift += 7


def files(root, url):
    result = {}
    for p in sorted(root.rglob('*')):
        name = str(p.relative_to(root))
        if p.is_symlink():
            result[name] = ['symlink', os.readlink(p)]
        elif p.is_file():
            data = p.read_bytes()
            if name.endswith('/.mochi/remote'):
                assert data in [url.encode(), url.encode()+b'\n'], name
                data = b'<validated-loopback-url>' + data[len(url):]
            elif name.endswith(('/.mochi/status-basis', '/.mochi/status-tip')):
                endpoint, data = endpoint_prefix(data)
                assert endpoint == url, name
            result[name] = ['file', p.stat().st_mode & 0o777, len(data),
                            hashlib.sha256(data).hexdigest()]
    return result


class Arm:
    def __init__(self, mode, args, env, preexec_fn=None):
        self.mode, self.env = mode, env
        self.out = args.out / mode
        self.store, self.client = self.out / 'store', self.out / 'client'
        (self.store / '.mochi').mkdir(parents=True)
        self.client.mkdir()
        for name in ['objects', 'log']:
            subprocess.run(['cp', '--reflink=auto', str(args.fixture / '.mochi' / name),
                            str(self.store / '.mochi' / name)], check=True)
        if args.flags_cache:
            shutil.copy2(args.flags_cache, self.store / '.mochi-flags')
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}'
        self.cli = args.out / 'bin/mochi'
        self.command = [str(args.out / 'bin/mochid'), 'serve', '--hot', '--plan-pool', '1',
                        '--port', str(port), '--no-mapped' if mode == 'loaded' else '--footprint']
        self.log = (self.out / 'daemon.log').open('w')
        self.proc = subprocess.Popen(self.command, cwd=self.store, env=env, stdout=self.log,
                                     stderr=self.log, start_new_session=True, preexec_fn=preexec_fn)
        self.monitor = Monitor(self.proc, self.out / 'memory.jsonl')

    def ready(self):
        start = time.monotonic_ns()
        while time.monotonic_ns() - start < 2400_000_000_000:
            if self.proc.poll() is not None:
                raise RuntimeError(self.mode + ': daemon exited during boot')
            text = (self.out / 'daemon.log').read_text()
            if 'ready on 127.0.0.1:' in text:
                assert ('(footprint;' in text) == (self.mode == 'mapped')
                return round((time.monotonic_ns() - start) / 1e9, 6)
            time.sleep(.2)
        raise TimeoutError(self.mode + ': boot')

    def call(self, label, command):
        self.monitor.reset()
        before = (self.out / 'daemon.log').stat().st_size
        start = time.monotonic_ns()
        with (self.out / (label + '.out')).open('wb') as stdout, \
                (self.out / (label + '.err')).open('wb') as stderr:
            r = subprocess.run([str(self.cli), *command, '--remote', self.url], cwd=self.client,
                               env=self.env, stdout=stdout, stderr=stderr, timeout=1800)
        elapsed = time.monotonic_ns() - start
        row = dict(label=label, mode=self.mode, client_seconds=elapsed / 1e9,
                   exit=r.returncode, memory_kB=self.monitor.result())
        if r.returncode:
            save(self.out / (label + '.json'), row)
            raise AssertionError(self.mode + ': ' + label + ' exit ' + str(r.returncode))
        with (self.out / 'daemon.log').open() as stream:
            stream.seek(before)
            journal = stream.read()
        (self.out / (label + '.journal')).write_text(journal)
        if label.startswith('land-'):
            request = re.findall(r'request .*?kind=agent:land .*', journal)
            if len(request) != 1:
                raise AssertionError(self.mode + ': expected exactly one land request')
            row['server'] = {k: int(v) for k, v in re.findall(
                r'\b(ms|queue_ms|plan_ms|wait_ms|replan_ms|replanned)=(\d+)', request[0])}
            row['path'] = re.search(r'\bpath=(\S+)', request[0])[1]
            if self.mode == 'mapped':
                plans = re.findall(r'foot: agent:land planned by planSharedLand in (\d+) ms', journal)
                assert len(plans) == 1, 'expected exactly one completed mapped attempt'
                row['server']['plan_ms'] = int(plans[0])
                row['server']['attempts_observed'] = len(plans)
            else:
                assert row['server'].get('replanned') == 0, row
            reply = json.loads((self.out / (label + '.out')).read_bytes())
            row['receipt'] = {k: reply[k] for k in ['ok', 'change', 'flags', 'exit'] if k in reply}
            assert reply.get('change') is not None and reply.get('flags') == ['clean'], reply
        save(self.out / (label + '.json'), row)
        print(json.dumps(row), flush=True)
        return row

    def close(self):
        if self.proc.poll() is None:
            os.killpg(self.proc.pid, signal.SIGTERM)
            try:
                self.proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(self.proc.pid, signal.SIGKILL)
                self.proc.wait()
        self.monitor.close()
        self.log.close()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ['bin', 'fixture', 'out']:
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--flags-cache', type=Path)
    p.add_argument('--pairs', type=int, default=5)
    args = p.parse_args()
    for key in ['bin', 'fixture', 'out', 'flags_cache']:
        if getattr(args, key) is not None:
            setattr(args, key, getattr(args, key).resolve())
    if args.pairs < 1 or args.out == args.fixture or args.fixture in args.out.parents:
        p.error('positive pair count and a new output outside the fixture are required')
    args.out.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if not k.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(LEAN_NUM_THREADS='6', MOCHI_LEAN_THREADS='6', MOCHI_AUTO_UPGRADE='0',
               MOCHI_NO_MIRROR='1', MOCHI_RESOLVE_RETRY='0', MOCHI_DISK_FLOOR='1G')
    seed = {n: sha(args.fixture / '.mochi' / n) for n in ['objects', 'log']}
    result = dict(fixture=str(args.fixture), seed_sha256=seed, requests=[], pairs=[],
                  default_caps=True, threads=6, binaries={}, passed=False)
    with ExitStack() as stack:
        # Append-only open: flock acquisition must never truncate a peer's lock.
        for path in ['/tmp/c27s4-footcheck.lock', '/tmp/mochi-footcheck.lock']:
            lock = stack.enter_context(open(path, 'a+'))
            fcntl.flock(lock, fcntl.LOCK_EX)
        (args.out / 'bin').mkdir()
        for name in ['mochi', 'mochid']:
            shutil.copy2(args.bin / name, args.out / 'bin' / name)
            result['binaries'][name] = sha(args.out / 'bin' / name)
        arms = {}
        for mode in ['loaded', 'mapped']:
            arm = Arm(mode, args, env)
            stack.callback(arm.close)
            result.setdefault('boot_seconds', {})[mode] = arm.ready()
            result.setdefault('serve_args', {})[mode] = arm.command[1:]
            result['requests'].append(arm.call('workspace-new',
                ['workspace', 'new', 'bench', '--base', 'head', '--json']))
            arms[mode] = arm
        for i in range(1, args.pairs + 1):
            order = ['loaded', 'mapped'] if i % 2 else ['mapped', 'loaded']
            rows = {}
            for mode in order:
                arm = arms[mode]
                before = {n: sha(arm.store / '.mochi' / n) for n in ['objects', 'log']}
                base = (arm.client / 'ws/bench/.mochi/base').read_text().strip()
                with (arm.client / 'ws/bench/README.md').open('ab') as stream:
                    stream.write(f'\nC31 mapped land alternating pair {i}.\n'.encode())
                row = arm.call('land-' + str(i), ['land', '--agent', 'c31-land-pair',
                    '--intent', f'C31 mapped land pair {i}', '--json', 'bench'])
                after = {n: sha(arm.store / '.mochi' / n) for n in before}
                assert all(before[n] != after[n] for n in before), 'land did not append a change'
                landed = str(row['receipt']['change'])
                assert landed != base, 'retry is not a fresh land'
                assert (arm.client / 'ws/bench/.mochi/base').read_text().strip() == landed
                result['requests'].append(row)
                rows[mode] = row
            checks, bad = 0, []
            for suffix in ['out', 'err']:
                checks += 1
                name = f'land-{i}.{suffix}'
                if (arms['loaded'].out / name).read_bytes() != (arms['mapped'].out / name).read_bytes():
                    bad.append(name)
            for name in ['objects', 'log']:
                checks += 1
                if sha(arms['loaded'].store / '.mochi' / name) != sha(arms['mapped'].store / '.mochi' / name):
                    bad.append('store/' + name)
            aa, bb = [files(arms[m].client / 'ws', arms[m].url) for m in ['loaded', 'mapped']]
            for name in sorted(aa.keys() | bb.keys()):
                checks += 1
                if aa.get(name) != bb.get(name):
                    bad.append('workspace/' + name)
            pair = dict(pair=i, order=order, checks=checks, mismatches=len(bad), differences=bad,
                        client_ratio=rows['mapped']['client_seconds']/rows['loaded']['client_seconds'])
            result['pairs'].append(pair)
            save(args.out / 'result.json', result)
            print(json.dumps(pair), flush=True)
            assert not bad, bad
        assert seed == {n: sha(args.fixture / '.mochi' / n) for n in seed}, 'input seed changed'
        result['summary'] = {}
        for field in ['client_seconds', 'ms', 'plan_ms']:
            medians = {}
            for mode in arms:
                rows = [r for r in result['requests'] if r['label'].startswith('land-') and r['mode'] == mode]
                values = [r[field] if field == 'client_seconds' else r['server'][field] for r in rows]
                medians[mode] = statistics.median(values)
            result['summary'][field] = dict(**medians, ratio=medians['mapped']/medians['loaded'])
        result.update(passed=True, input_seed_unchanged=True)
        save(args.out / 'result.json', result)
        print(json.dumps(result['summary']), flush=True)


if __name__ == '__main__':
    main()
