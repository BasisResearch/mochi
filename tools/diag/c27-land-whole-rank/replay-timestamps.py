#!/usr/bin/env python3
"""Force an encoded RPC through a private loopback daemon; never contact production.

The caller supplies a captured or explicitly reconstructed request. Each run uses
a fresh store, records the binary/input hashes, and samples only its own children.
"""
import argparse
import concurrent.futures
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import signal
import socket
import subprocess
import threading
import time


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def receipt(data):
    """Inspect v3 response actions. HTTP 200 alone does not mean a landing."""
    position = 0

    def nat():
        nonlocal position
        value = shift = 0
        while True:
            byte = data[position]
            position += 1
            value |= (byte & 127) << shift
            if byte < 128:
                return value
            shift += 7

    def text():
        return ''.join(chr(nat()) for _ in range(nat()))

    def blob():
        nonlocal position
        length = nat()
        value = data[position:position+length]
        position += length
        return value

    if nat() != 3:
        return {'error': 'unexpected response version'}
    kind = nat()
    if kind == 2:
        return {'failure': text()}
    if kind != 0:
        return {'error': 'expected response actions'}
    answer = {}
    for _ in range(nat()):
        action = nat()
        if action == 0:
            try:
                value = json.loads(blob())
                answer.update({k: value[k] for k in
                               ('ok', 'change', 'flags', 'exit', 'resolved', 'open')
                               if k in value})
            except (ValueError, TypeError):
                pass
        elif action in (1, 2, 6):
            text()
        elif action in (3, 4, 5):
            text()
            blob()
        elif action == 7:
            answer['exit'] = nat()
        else:
            raise ValueError(f'unknown action {action}')
    if position != len(data):
        raise ValueError('trailing response bytes')
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('seed', type=Path)
    parser.add_argument('request', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('--flags', type=Path)
    parser.add_argument('--pool', type=int, default=1)
    parser.add_argument('--clients', type=int, default=1,
                        help='simultaneous copies of the same RPC (a contention control)')
    parser.add_argument('--in-process', action='store_true')
    parser.add_argument('--mem-mb', type=int, default=8192)
    args = parser.parse_args()
    binary, seed, request, out = (p.resolve() for p in
                                  (args.binary, args.seed, args.request, args.out))
    if out.exists() or seed == out or seed in out.parents:
        parser.error('output must be a new directory outside the input store')
    if not 1 <= args.clients <= args.pool <= 16:
        parser.error('require 1 <= clients <= pool <= 16')
    if args.mem_mb < 1:
        parser.error('memory cap must be positive')
    (out / '.mochi').mkdir(parents=True)
    for name in ('objects', 'log'):
        subprocess.run(['cp', '--reflink=auto', str(seed / '.mochi' / name),
                        str(out / '.mochi' / name)], check=True)
    if args.flags:
        (out / '.mochi-flags').write_bytes(args.flags.read_bytes())
    # Private fixture credential, unrelated to any configured production token.
    (out / 'token').write_text('private-land-gap\n')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    command = [str(binary), 'serve', '--no-mapped', '--hot', '--port', str(port),
               '--token-file', str(out / 'token'), '--plan-pool', str(args.pool),
               '--land-hard-ms', '1800000', '--land-mem-mb', str(args.mem_mb)]
    if args.in_process:
        command.append('--plan-in-process')
    env = dict(os.environ, LEAN_NUM_THREADS='6')
    for name in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT'):
        env.pop(name, None)
    result = {'binary_sha256': sha(binary), 'request_sha256': sha(request),
              'seed_sha256': {n: sha(seed / '.mochi' / n) for n in ('objects', 'log')},
              'command': command, 'clients': args.clients, 'processes': {}, 'requests': {}}
    stop = threading.Event()
    tick = os.sysconf('SC_CLK_TCK')
    log = out / 'daemon.log'
    start = time.monotonic()
    result['start_mono_ns'] = time.monotonic_ns()
    with log.open('wb') as stream:
        daemon = subprocess.Popen(['nice', '-n', '10', *command], cwd=out, env=env,
                                  stdout=stream, stderr=stream, start_new_session=True)

        def sample():
            known = {daemon.pid}
            with (out / 'samples.jsonl').open('w') as samples:
                while not stop.wait(.25):
                    for pid in list(known):
                        try:
                            proc = Path('/proc') / str(pid)
                            for task in (proc / 'task').iterdir():
                                known.update(map(int, (task / 'children').read_text().split()))
                            stat = (proc / 'stat').read_text().rsplit(')', 1)[1].split()
                            if 'Z' in stat[0]:
                                continue
                            status = (proc / 'status').read_text()
                            rss = int(re.search(r'^VmHWM:\s+(\d+)', status, re.M)[1])
                            private = sum(int(line.split()[1]) for line in
                                          (proc / 'smaps_rollup').read_text().splitlines()
                                          if line.startswith(('Private_Clean:', 'Private_Dirty:')))
                            row = {'pid': pid, 'elapsed_s': round(time.monotonic()-start, 3),
                                   'cpu_s': (int(stat[11]) + int(stat[12])) / tick,
                                   'major_faults': int(stat[9]), 'start_ticks': int(stat[19]), 'rss_kib': rss,
                                   'private_kib': private}
                            previous = result['processes'].setdefault(str(pid), {})
                            for key in ('cpu_s', 'major_faults', 'rss_kib', 'private_kib', 'start_ticks'):
                                previous[key] = max(previous.get(key, 0), row[key])
                            samples.write(json.dumps(row) + '\n')
                        except (OSError, ValueError, TypeError):
                            continue
                    samples.flush()

        monitor = threading.Thread(target=sample, daemon=True)
        monitor.start()

        def post(index):
            body = request.read_bytes()
            connection = http.client.HTTPConnection('127.0.0.1', port, timeout=1810)
            begin = time.monotonic()
            begin_ns = time.monotonic_ns()
            try:
                connection.request('POST', '/api/v1', body,
                                   {'Authorization': 'Bearer private-land-gap',
                                    'Content-Type': 'application/octet-stream'})
                response = connection.getresponse()
                data = response.read()
                (out / f'reply-{index}.bin').write_bytes(data)
                item = {'http': response.status, 'begin_mono_ns': begin_ns, 'end_mono_ns': time.monotonic_ns(), 'seconds': time.monotonic()-begin,
                        'reply_bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
                        'receipt': receipt(data)}
                item['landed_or_retry'] = (item['receipt'].get('ok') is True and
                                          isinstance(item['receipt'].get('change'), int))
                print(f'request={index} {json.dumps(item)}', flush=True)
                return index, item
            finally:
                connection.close()

        try:
            while 'ready on' not in log.read_text():
                if daemon.poll() is not None or time.monotonic()-start > 600:
                    raise RuntimeError('daemon did not become ready; inspect daemon.log')
                time.sleep(.1)
            result['boot_s'] = time.monotonic()-start
            print(f'ready seconds={result["boot_s"]:.3f}', flush=True)
            with concurrent.futures.ThreadPoolExecutor(args.clients) as pool:
                for index, item in pool.map(post, range(args.clients)):
                    result['requests'][str(index)] = item
            deadline = time.monotonic() + 10
            while log.read_text().count('mochid: request id=') < args.clients and time.monotonic() < deadline:
                time.sleep(.05)
            result['journal'] = [line for line in log.read_text().splitlines()
                                 if 'attempt kind=' in line or 'request id=' in line]
            print('\n'.join(result['journal']), flush=True)
            result['ok'] = all(r['http'] == 200 and r['landed_or_retry']
                               for r in result['requests'].values())
        finally:
            try:
                os.killpg(daemon.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                daemon.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(daemon.pid, signal.SIGKILL)
                daemon.wait()
            # A debugger may put its inferior in a separate process group.
            # Only signal descendants observed by this launcher, with matching birth ticks.
            for own_pid, own_stats in result['processes'].items():
                try:
                    own_stat = (Path('/proc')/own_pid/'stat').read_text().rsplit(')',1)[1].split()
                    if int(own_stat[19]) == own_stats.get('start_ticks'):
                        os.kill(int(own_pid), signal.SIGTERM)
                except (OSError, ValueError):
                    pass
            stop.set()
            monitor.join(2)
            result['elapsed_s'] = time.monotonic()-start
            result['final_sha256'] = {n: sha(out / '.mochi' / n) for n in ('objects', 'log')}
            (out / 'result.json').write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
