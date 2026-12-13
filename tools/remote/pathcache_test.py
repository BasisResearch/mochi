#!/usr/bin/env python3
"""One isolated A/B arm; never contacts a non-loopback server.

The fixture is read only. Writes and daemon processes belong to --out.
Run both arms with the same request directory; cmp each response file.
"""
import argparse
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import resource
import signal
import shutil
import socket
import subprocess
import threading
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary', type=Path, required=True)
    ap.add_argument('--seed', type=Path, required=True)
    ap.add_argument('--requests', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--case', action='append', choices=[
        'refresh-empty-text', 'refresh-reads-json', 'status-json', 'resolve-replay'])
    options = ap.parse_args()
    binary, seed, out = (p.resolve() for p in
                         (options.binary, options.seed, options.out))
    assert binary.is_file() and (seed / '.mochi').is_dir()
    assert not out.exists(), 'output must be new'
    assert seed != out and seed not in out.parents and out not in seed.parents
    out.mkdir(parents=True)
    shutil.copytree(seed / '.mochi', out / '.mochi')
    if (seed / '.mochi-flags').exists():
        shutil.copy2(seed / '.mochi-flags', out / '.mochi-flags')
    before = {n: digest(out / '.mochi' / n) for n in ('objects', 'log')}
    (out / 'token').write_text('pathmap-private-test\n')
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        port = probe.getsockname()[1]
    cases = options.case or ['refresh-empty-text', 'refresh-reads-json', 'status-json']
    args = [str(binary), 'serve', '--port', str(port), '--hot',
            '--token-file', str(out / 'token'), '--plan-pool', '1',
            '--land-hard-ms', '1800000']
    result = {'binary': str(binary), 'binary_sha256': digest(binary),
              'seed': str(seed), 'store_sha256': before,
              'args': args, 'cases': []}
    stop = threading.Event()
    process_peaks = {}
    phase = 'boot'
    phase_peaks = {}

    def sample(root):
        known = {root}
        while not stop.wait(.05):
            for pid in list(known):
                proc = Path(f'/proc/{pid}')
                try:
                    for task in (proc / 'task').iterdir():
                        known.update(int(s) for s in (task / 'children').read_text().split())
                    status = (proc / 'status').read_text()
                    if re.search(r'^State:\s+Z', status, re.M):
                        continue
                    hwm = re.search(r'^VmHWM:\s+(\d+) kB', status, re.M)
                    if hwm:
                        process_peaks[pid] = max(process_peaks.get(pid, 0), int(hwm[1]))
                        current = phase_peaks.setdefault(phase, {
                            'parent_rss_peak_kib': 0, 'descendant_hwm_peak_kib': 0})
                        if pid == root:
                            rss = re.search(r'^VmRSS:\s+(\d+) kB', status, re.M)
                            if rss:
                                current['parent_rss_peak_kib'] = max(
                                    current['parent_rss_peak_kib'], int(rss[1]))
                        else:
                            current['descendant_hwm_peak_kib'] = max(
                                current['descendant_hwm_peak_kib'], int(hwm[1]))
                except (FileNotFoundError, ProcessLookupError, PermissionError):
                    pass

    start = time.monotonic()
    log = out / 'daemon.log'
    with log.open('wb') as stream:
        daemon = subprocess.Popen(args, cwd=out, stdout=stream, stderr=stream,
                                  start_new_session=True,
                                  env={**os.environ, 'LEAN_NUM_THREADS': '6'})
        monitor = threading.Thread(target=sample, args=(daemon.pid,), daemon=True)
        monitor.start()
        result['daemon_pid'] = daemon.pid
        try:
            deadline = start + 180
            while True:
                lines = log.read_text().splitlines()
                ready = next((l for l in lines if 'ready on' in l), None)
                if ready:
                    result['ready'] = ready
                    result['boot_s'] = round(time.monotonic() - start, 3)
                    print(json.dumps({'boot_s': result['boot_s'], 'ready': ready}), flush=True)
                    break
                assert daemon.poll() is None, log.read_text()
                assert time.monotonic() < deadline, 'daemon boot deadline'
                time.sleep(.05)
            for case in cases:
                phase = case
                request_path = options.requests / (case + '.bin')
                body = request_path.read_bytes()
                began = time.monotonic()
                connection = http.client.HTTPConnection('127.0.0.1', port, timeout=1800)
                try:
                    connection.request('POST', '/api/v1', body, {
                        'Authorization': 'Bearer pathmap-private-test',
                        'Content-Type': 'application/octet-stream'})
                    response = connection.getresponse()
                    reply = response.read()
                    status = response.status
                finally:
                    connection.close()
                (out / (case + '.response.bin')).write_bytes(reply)
                item = {'case': case, 'request_sha256': digest(request_path),
                        'request_bytes': len(body), 'http_status': status,
                        'response_sha256': hashlib.sha256(reply).hexdigest(),
                        'response_bytes': len(reply),
                        'elapsed_s': round(time.monotonic() - began, 3)}
                result['cases'].append(item)
                print(json.dumps(item), flush=True)
                assert status == 200, f'{case}: HTTP {status}'
            after = {n: digest(out / '.mochi' / n) for n in ('objects', 'log')}
            result['store_after_sha256'] = after
            result['store_unchanged'] = before == after
            assert before == after, 'refresh/status changed store bytes'
            result['ok'] = True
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
            stop.set()
            monitor.join(timeout=2)
            result['daemon_exit'] = daemon.returncode
            result['sampled_process_hwm_kib'] = process_peaks
            result['sampled_phases'] = phase_peaks
            result['sampled_max_individual_hwm_kib'] = max(process_peaks.values(), default=0)
            # A separate probe process is used for each arm so this is not a
            # maximum carried over from an earlier daemon or compiler.
            result['waited_children_maxrss_kib'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            result['total_s'] = round(time.monotonic() - start, 3)
            (out / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
            print(json.dumps({'saved': str(out / 'result.json'),
                              'sampled_max_individual_hwm_kib': result['sampled_max_individual_hwm_kib'],
                              'waited_children_maxrss_kib': result['waited_children_maxrss_kib']}), flush=True)


if __name__ == '__main__':
    main()
