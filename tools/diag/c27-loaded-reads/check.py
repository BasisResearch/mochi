#!/usr/bin/env python3
"""Compare the native old/new clients and servers, including binary/error reads."""
import argparse
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('old_client', 'old_daemon', 'new_client', 'new_daemon'):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_TOKEN='private-cli-check')
    for key in ('MOCHI_REMOTE', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT', 'MOCHI_AUTO_UPGRADE'):
        env.pop(key, None)
    new_read_seconds: list[float] = []
    all_answers: list[list[tuple[list[str], int, bytes, bytes]]] = []
    with tempfile.TemporaryDirectory(prefix='c27-loaded-read-check-') as tmp:
        root = Path(tmp)
        for arm, cli, daemon in [('old', a.old_client.resolve(), a.old_daemon.resolve()),
                                  ('new', a.new_client.resolve(), a.new_daemon.resolve()),
                                  ('fallback', a.new_client.resolve(), a.old_daemon.resolve()),
                                  ('old-client', a.old_client.resolve(), a.new_daemon.resolve())]:
            d = root/arm; (d/'source').mkdir(parents=True); (d/'client').mkdir()
            (d/'source/a.txt').write_bytes(b'first\nsecond\n')
            (d/'source/bin.dat').write_bytes(b'\x00\xff\xfe\r\n')
            (d/'source/123').write_bytes(b'numeric file\n')
            answers: list[tuple[list[str], int, bytes, bytes]] = []
            def run(args: list[str], cwd: Path = d, remote: str | None = None) -> subprocess.CompletedProcess[bytes]:
                command = [str(cli), *args]
                if remote:
                    command += ['--remote', remote]
                return subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                                      timeout=60)
            for command in (['init'], ['snapshot', '--agent', 'setup', 'source']):
                r = run(command)
                if r.returncode: raise RuntimeError(r.stderr.decode(errors='replace'))
            with socket.socket() as s:
                s.bind(('127.0.0.1', 0)); port = s.getsockname()[1]
            url = f'http://127.0.0.1:{port}'
            (d/'token').write_text('private-cli-check\n')
            log = d/'daemon.log'
            with log.open('wb') as stream:
                proc = subprocess.Popen([str(daemon), 'serve', '--no-mapped', '--hot',
                                         '--port', str(port), '--plan-pool', '1',
                                         '--token-file', str(d/'token')], cwd=d, env=env,
                                        stdout=stream, stderr=stream, start_new_session=True)
                try:
                    start = time.monotonic()
                    while 'ready on' not in log.read_text():
                        if proc.poll() is not None or time.monotonic()-start > 20:
                            raise RuntimeError('check daemon did not boot')
                        time.sleep(.05)
                    commands = [['show', 'a.txt'], ['show', 'bin.dat'], ['show', './123'],
                                ['show', 'missing'], ['show', '999'], ['show', '1'],
                                ['show', 'bin.dat', '--json'], ['show', '1', '--json'],
                                ['log'], ['log', '-n', '0'], ['log', '-n', '1'],
                                ['log', '-n', '20', '--json']]
                    for command in commands:
                        start = time.perf_counter()
                        r = run(command, d/'client', url)
                        if arm == 'new':
                            new_read_seconds.append(time.perf_counter()-start)
                        answers.append((command, r.returncode, r.stdout, r.stderr))
                    if answers[1][2] != b'\x00\xff\xfe\r\n':
                        raise RuntimeError('binary show changed bytes')
                    if arm == 'new':
                        # More requests than LEAN_NUM_THREADS, all before the old
                        # 30s deadline: blocking sleep timers used to starve reads.
                        for _ in range(15):
                            start = time.perf_counter()
                            r = run(['log', '-n', '0'], d/'client', url)
                            new_read_seconds.append(time.perf_counter()-start)
                            if r.returncode or r.stdout != b'no changes\n':
                                raise RuntimeError('small-read burst changed the answer')
                        if max(new_read_seconds) >= 5:
                            raise RuntimeError('small-read burst stalled behind deadline timers')
                    r = run(['workspace', 'new', 'edit', '--base', 'head', '--json'], d/'client', url)
                    if r.returncode: raise RuntimeError('workspace setup')
                    ws = d/'client/ws/edit'
                    if arm == 'new':
                        try:
                            with urlopen(Request(url+'/api/cli/status', data=b'', method='POST'), timeout=5):
                                raise RuntimeError('compact status bypassed agent authentication')
                        except HTTPError as error:
                            if error.code != 401:
                                raise RuntimeError('compact status authentication changed') from error
                    def status(label: str) -> None:
                        for suffix in ([], ['--json']):
                            command = ['workspace', 'status', 'edit', *suffix]
                            r = run(command, d/'client', url)
                            answers.append((command + [label], r.returncode, r.stdout, r.stderr))
                    status('new workspace')
                    status('repeat')
                    (ws/'a.txt').write_bytes(b'updated\n')
                    (ws/'added.dat').write_bytes(b'\x00\xff\n')
                    (ws/'123').unlink()
                    status('changed added removed binary')
                    r = run(['land', '--agent', 'cli-check', '--intent', 'advance generation', 'edit', '--json'], d/'client', url)
                    if r.returncode: raise RuntimeError('land generation advance: '+r.stderr.decode(errors='replace'))
                    status('after land with old cached dictionary')
                    (ws/'.mochi/status-tip').write_bytes(b'\xffmalformed-overlay')
                    status('corrupt overlay fallback')
                    (ws/'.mochi/status-basis').write_bytes(b'\xffmalformed-helper')
                    status('corrupt helper fallback')
                    original = (ws/'.mochi/base').read_bytes()
                    (ws/'.mochi/base').write_bytes(b'999999\n')
                    status('missing base fallback')
                    (ws/'.mochi/base').write_bytes(b'malformed-base\n')
                    status('malformed base fallback')
                    (ws/'.mochi/base').write_bytes(original)
                    status('restored base')
                    r = run(['workspace', 'new', 'peer', '--base', 'head', '--json'], d/'client', url)
                    if r.returncode: raise RuntimeError('peer setup')
                    (d/'client/ws/peer/bin.dat').write_bytes(b'\x00\xfe\xfd\n')
                    r = run(['land', '--agent', 'peer', '--intent', 'refresh baseline', 'peer', '--json'], d/'client', url)
                    if r.returncode: raise RuntimeError('peer land')
                    r = run(['refresh', 'edit', '--json'], d/'client', url)
                    if r.returncode: raise RuntimeError('refresh')
                    status('after refresh with old dictionary')
                    r = run(['show', 'a.txt'], d/'client', url)
                    if r.returncode or r.stdout != b'updated\n':
                        raise RuntimeError('generation cache served old bytes')
                    answers.append((['show', 'a.txt', 'after land'], r.returncode, r.stdout, r.stderr))
                finally:
                    try: os.killpg(proc.pid, signal.SIGTERM)
                    except ProcessLookupError: pass
                    try: proc.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL); proc.wait()
            all_answers.append(answers)
        for arm, answers in zip(('new', 'fallback', 'old-client'), all_answers[1:], strict=True):
            if answers != all_answers[0]:
                for left, right in zip(all_answers[0], answers, strict=True):
                    if left != right:
                        print('different command', left[0], 'arm', arm, 'old/new exits', left[1], right[1])
                        print('old stderr', left[3].decode(errors='replace'))
                        print('new stderr', right[3].decode(errors='replace'))
                raise RuntimeError('old/new outputs differ')
        print(json.dumps({'cases': len(all_answers[0]), 'arms': 4, 'new_read_max_s': max(new_read_seconds), 'burst_reads': 15, 'old_server_fallback_preserved': True, 'mismatches': 0,
                          'binary_bytes_preserved': True, 'json_preserved': True,
                          'error_codes_stdout_stderr_preserved': True,
                          'generation_cache_invalidated': True}))


if __name__ == '__main__':
    main()
