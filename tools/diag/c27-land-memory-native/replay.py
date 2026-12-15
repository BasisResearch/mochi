#!/usr/bin/env python3
"""Run a hot native landing on a private loopback copy; never contact production.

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


def scheduling_environment(pid):
    """Read only our process and its CPU cgroup ancestors; never inspect argv/env."""
    def read(path):
        try:
            return Path(path).read_text().strip()
        except OSError:
            return None

    root = Path('/sys/fs/cgroup')
    groups = {}
    cgroup = read(f'/proc/{pid}/cgroup') or ''
    for line in cgroup.splitlines():
        if not line.startswith('0::'):
            continue
        group = (root / line[3:].lstrip('/')).resolve()
        while group.is_relative_to(root):
            groups[str(group)] = {name: read(group/name) for name in
                                 ('cpu.max', 'cpu.weight', 'cpu.stat', 'cpu.pressure',
                                  'cpuset.cpus.effective')}
            if group == root:
                break
            group = group.parent
    status = read(f'/proc/{pid}/status') or ''
    return {'mono_ns': time.monotonic_ns(), 'loadavg': read('/proc/loadavg'),
            'host_cpu': (read('/proc/stat') or '').splitlines()[:1],
            'pressure': {name: read('/proc/pressure/'+name) for name in ('cpu', 'io', 'memory')},
            'affinity': [line for line in status.splitlines() if line.startswith('Cpus_allowed_list:')],
            'cgroup': cgroup, 'groups': groups}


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
    parser.add_argument('--loaded', action='store_true',
                        help='Use the explicit loaded daemon; ordinary full RPC only')
    parser.add_argument('--pool', type=int, default=1)
    parser.add_argument('--clients', type=int, default=1,
                        help='simultaneous copies of the same RPC (a contention control)')
    parser.add_argument('--in-process', action='store_true')
    parser.add_argument('--nice', type=int, default=10, choices=range(20),
                        help='private replay nice increment; 0 retains launcher priority, default remains +10')
    parser.add_argument('--no-private-sample', action='store_true',
                        help='sample RSS/HWM without extra smaps_rollup reads; avoids perturbing child transport')
    parser.add_argument('--sched', action='store_true',
                        help='sample every owned thread plus host/CPU-cgroup counters')
    parser.add_argument('--wait-flags', action='store_true',
                        help='wait after the reply until appended log bytes have a saved flags table and commit publication marker')
    parser.add_argument('--mem-mb', type=int, default=8192)
    parser.add_argument('--stop-after-planned-batch', action='store_true',
                        help='measure one child plan, then stop this private daemon after its batch is appended; no HTTP-success claim')
    parser.add_argument('--publication-grace-s', type=float, default=0,
                        help='with planned-batch measurement, allow this many seconds for an ordinary HTTP reply after append')
    args = parser.parse_args()
    binary, seed, request, out = (p.resolve() for p in
                                  (args.binary, args.seed, args.request, args.out))
    if out.exists() or seed == out or seed in out.parents:
        parser.error('output must be a new directory outside the input store')
    if not 1 <= args.clients <= args.pool <= 16:
        parser.error('require 1 <= clients <= pool <= 16')
    if args.mem_mb < 1:
        parser.error('memory cap must be positive')
    if args.publication_grace_s < 0 or (args.publication_grace_s and not args.stop_after_planned_batch):
        parser.error('publication grace must be nonnegative and requires planned-batch mode')
    if args.stop_after_planned_batch and (args.clients != 1 or args.pool != 1 or args.in_process):
        parser.error('planned-batch measurement requires one client and one child planner')
    if args.loaded and args.stop_after_planned_batch:
        parser.error('planned-batch measurement is mapped only; loaded measurements wait for the ordinary RPC')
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
    command = [str(binary), 'serve', '--no-mapped' if args.loaded else '--footprint', '--hot', '--port', str(port),
               '--token-file', str(out / 'token'), '--plan-pool', str(args.pool),
               '--land-hard-ms', '1800000', '--land-mem-mb', str(args.mem_mb)]
    if args.in_process:
        command.append('--plan-in-process')
    env = dict(os.environ, LEAN_NUM_THREADS='6')
    for name in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT'):
        env.pop(name, None)
    result = {'daemon_mode': 'loaded' if args.loaded else 'mapped',
              'binary_sha256': sha(binary), 'request_sha256': sha(request),
              'seed_sha256': {n: sha(seed / '.mochi' / n) for n in ('objects', 'log')},
              'command': command, 'clients': args.clients, 'processes': {}, 'requests': {}}
    result['nice'] = args.nice
    result['private_rss_sampled'] = not args.no_private_sample
    stop = threading.Event()
    publication_stopped = threading.Event()
    def interrupt_owned(signum, frame):
        # Terminate our process group before ThreadPoolExecutor waits for HTTP.
        if daemon is not None:
            try:
                os.killpg(daemon.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
        raise KeyboardInterrupt
    daemon = None
    signal.signal(signal.SIGINT, interrupt_owned)
    tick = os.sysconf('SC_CLK_TCK')
    log = out / 'daemon.log'
    start = time.monotonic()
    result['start_mono_ns'] = time.monotonic_ns()
    with log.open('wb') as stream:
        daemon = subprocess.Popen(['nice', '-n', str(args.nice), *command], cwd=out, env=env,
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
                            private = 0 if args.no_private_sample else sum(int(line.split()[1]) for line in
                                          (proc / 'smaps_rollup').read_text().splitlines()
                                          if line.startswith(('Private_Clean:', 'Private_Dirty:')))
                            row = {'pid': pid, 'elapsed_s': round(time.monotonic()-start, 3),
                                   'mono_ns': time.monotonic_ns(),
                                   'cpu_s': (int(stat[11]) + int(stat[12])) / tick,
                                   'major_faults': int(stat[9]), 'start_ticks': int(stat[19]), 'rss_kib': rss,
                                   'private_kib': private}
                            if args.no_private_sample:
                                row.pop('private_kib')
                            previous = result['processes'].setdefault(str(pid), {})
                            if previous.get('start_ticks', int(stat[19])) != int(stat[19]):
                                continue
                            for key in ('cpu_s', 'major_faults', 'rss_kib', 'private_kib', 'start_ticks'):
                                if key in row:
                                    previous[key] = max(previous.get(key, 0), row[key])
                            if args.sched:
                                row['nice'] = int(stat[16])
                                row['threads'] = {}
                                for task in (proc/'task').iterdir():
                                    try:
                                        ts = (task/'stat').read_text().rsplit(')', 1)[1].split()
                                        ss = list(map(int, (task/'schedstat').read_text().split()))
                                        row['threads'][task.name] = {
                                            'start_ticks': int(ts[19]), 'nice': int(ts[16]),
                                            'state': ts[0], 'run_ns': ss[0], 'wait_ns': ss[1],
                                            'slices': ss[2]}
                                    except (OSError, ValueError, IndexError):
                                        pass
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
            except (OSError, http.client.HTTPException) as error:
                if not publication_stopped.is_set():
                    raise
                return index, {'http': None, 'reply_received': False,
                               'landed_or_retry': False, 'receipt': {},
                               'publication_intentionally_stopped': True,
                               'seconds': time.monotonic()-begin,
                               'transport_error': type(error).__name__}
            finally:
                connection.close()

        try:
            while 'ready on' not in log.read_text():
                if daemon.poll() is not None or time.monotonic()-start > 600:
                    raise RuntimeError('daemon did not become ready; inspect daemon.log')
                time.sleep(.1)
            result['boot_s'] = time.monotonic()-start
            print(f'ready seconds={result["boot_s"]:.3f}', flush=True)
            if args.sched:
                result['scheduler_before_request'] = scheduling_environment(daemon.pid)
            with concurrent.futures.ThreadPoolExecutor(args.clients) as pool:
                if args.stop_after_planned_batch:
                    future = pool.submit(post, 0)
                    sizes_before = tuple((seed/'.mochi'/n).stat().st_size for n in ['objects','log'])
                    last_sizes, stable_since = None, None
                    while not future.done():
                        text = log.read_text()
                        planned = re.search(r'foot: agent:land planned by .* in (\d+) ms \(child=true\)', text)
                        if planned and 'plan_observed_after_boot_s' not in result:
                            result['plan_observed_after_boot_s'] = time.monotonic()-start-result['boot_s']
                        sizes = tuple((out/'.mochi'/n).stat().st_size for n in ['objects','log'])
                        if args.flags and sizes[1] > sizes_before[1] and 'flags_extended_after_boot_s' not in result:
                            try:
                                fields = (out/'.mochi-flags').read_text().splitlines()[0].split()
                                if fields[:2] == ['mochi-flags','1'] and int(fields[2]) == sizes[1]:
                                    result['flags_extended_after_boot_s'] = time.monotonic()-start-result['boot_s']
                                    result['flags_log_bytes'] = int(fields[2])
                                    result['flags_main_count'] = int(fields[4])
                            except (OSError,IndexError,ValueError):
                                pass
                        if planned and all(x > y for x,y in zip(sizes,sizes_before)):
                            if sizes != last_sizes:
                                last_sizes, stable_since = sizes, time.monotonic()
                                result['batch_last_growth_after_boot_s'] = stable_since-start-result['boot_s']
                            elif time.monotonic()-stable_since >= max(.5,args.publication_grace_s):
                                if daemon.poll() is not None or os.getpgid(daemon.pid) != daemon.pid:
                                    raise RuntimeError('private daemon exited before planned-batch measurement')
                                result['planned_batch_observed'] = True
                                result['plan_ms'] = int(planned[1])
                                result['batch_sizes'] = dict(zip(['objects','log'],sizes))
                                result['publication_intentionally_stopped'] = True
                                publication_stopped.set()
                                os.killpg(daemon.pid, signal.SIGTERM)
                                break
                        time.sleep(.05)
                    index, item = future.result()
                    result['requests'][str(index)] = item
                else:
                    for index, item in pool.map(post, range(args.clients)):
                        result['requests'][str(index)] = item
            if args.sched:
                result['scheduler_after_reply'] = scheduling_environment(daemon.pid)
            if args.wait_flags and all(r['landed_or_retry'] for r in result['requests'].values()):
                begin_flags = time.monotonic()
                expected_size = (out/'.mochi/log').stat().st_size
                original_size = (seed/'.mochi/log').stat().st_size
                deadline = begin_flags + 1800
                while True:
                    fields = []
                    try:
                        fields = (out/'.mochi-flags').read_text().splitlines()[0].split()
                    except (OSError, IndexError):
                        pass
                    saved = (len(fields) == 5 and fields[0:2] == ['mochi-flags','1']
                             and int(fields[2]) == expected_size)
                    committed = (expected_size == original_size or
                                 f'log_after={expected_size} published=true' in log.read_text())
                    if saved and committed:
                        break
                    if daemon.poll() is not None or time.monotonic() > deadline:
                        raise RuntimeError('reply arrived but flags/publication did not finish; inspect daemon.log')
                    time.sleep(.05)
                result['flags_synchronized'] = True
                result['post_reply_flags_wait_s'] = time.monotonic()-begin_flags
                result['flags_log_bytes'] = expected_size
                print(f'flags_synchronized post_reply_s={result["post_reply_flags_wait_s"]:.3f}',flush=True)
            deadline = time.monotonic() + 10
            while log.read_text().count('mochid: request id=') < args.clients and time.monotonic() < deadline:
                time.sleep(.05)
            result['journal'] = [line for line in log.read_text().splitlines()
                                 if 'attempt kind=' in line or 'request id=' in line]
            result['flags_journal'] = [line for line in log.read_text().splitlines()
                                      if 'flags table:' in line or 'commit batch=' in line]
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
