#!/usr/bin/env python3
"""Mapped boot serves before flags recovery and rejects an obsolete warmup."""
import argparse
import hashlib
import http.client
import os
from pathlib import Path
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis, commit_file, serving


def wait_for(check, message, seconds=30):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        if check():
            return
        time.sleep(.002)
    raise AssertionError(message)


def children(pid):
    result = set()
    for path in Path(f'/proc/{pid}/task').glob('*/children'):
        try:
            result.update(map(int, path.read_text().split()))
        except OSError:
            pass
    return result


def hashes(store):
    return {name: hashlib.sha256((store/'.mochi'/name).read_bytes()).hexdigest()
            for name in ('objects', 'log')}


def main():
    repo = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mochi', type=Path, default=repo/'spec/.lake/build/bin/mochi')
    parser.add_argument('--mochid', type=Path, default=repo/'spec/.lake/build/bin/mochid')
    args = parser.parse_args()
    if sys.platform != 'linux':
        print('SKIP boot flags regression requires Linux /proc')
        return
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(LEAN_NUM_THREADS='2', MOCHI_DISK_FLOOR='0',
               MOCHI_NO_MIRROR='1', MOCHI_AUTO_UPGRADE='0')
    checks = 0

    def cli(words, directory, url=None):
        command = [str(args.mochi), *words]
        if url:
            command += ['--remote', url]
        result = subprocess.run(command, cwd=directory, env=env,
                                capture_output=True, timeout=90)
        assert result.returncode == 0, (words, result.returncode)
        return result.stdout

    with tempfile.TemporaryDirectory(prefix='mochi-boot-flags-') as temporary:
        root = Path(temporary)
        source, seed = root/'source', root/'seed'
        source.mkdir()
        seed.mkdir()
        for index in range(128):
            (source/f'f{index}.txt').write_text(''.join(
                f'file {index} line {line}\n' for line in range(512)))
        env.update(genesis(args.mochi, args.mochid, seed, source))
        result = subprocess.run([str(args.mochid), 'flags-table'], cwd=seed,
                                env=env, capture_output=True, timeout=90)
        assert result.returncode == 0
        prefix = (seed/'.mochi-flags').read_bytes()
        with serving(args.mochid, seed, env) as url:
            for text in (b'first\n', b'second\n'):
                commit_file(args.mochi, seed, env, 'marker.txt', text, url)
        # The landings kept the table current. Put back the one from before them.
        (seed/'.mochi-flags').write_bytes(prefix)

        for mode in ('stale', 'missing'):
            store = root/mode
            shutil.copytree(seed, store)
            if mode == 'missing':
                (store/'.mochi-flags').unlink()
            else:
                assert (store/'.mochi-flags').read_bytes() == prefix
            cli(['workspace', 'new', 'writer', '--base', 'head'], store)
            before = hashes(store)
            with socket.socket() as reserve:
                reserve.bind(('127.0.0.1', 0))
                port = reserve.getsockname()[1]
            url = f'http://127.0.0.1:{port}'
            logpath = root/f'{mode}.log'
            stopped = None
            with logpath.open('wb') as log:
                daemon = subprocess.Popen(
                    [str(args.mochid), 'serve', 
                     '--plan-pool', '2', '--port', str(port)],
                    cwd=store, env=env, stdout=log, stderr=log)
            try:
                wait_for(lambda: 'footprint phase machine:' in logpath.read_text(),
                         'mapped machine reached')
                wait_for(lambda: children(daemon.pid), 'flags recovery child observed')
                stopped = min(children(daemon.pid))
                os.kill(stopped, signal.SIGSTOP)
                wait_for(lambda: 'ready on' in logpath.read_text(),
                         'readiness must precede a stopped recovery child', seconds=5)
                connection = http.client.HTTPConnection('127.0.0.1', port, timeout=5)
                try:
                    connection.request('GET', '/api/project')
                    response = connection.getresponse()
                    assert response.status == 200
                    assert response.read().strip()
                finally:
                    connection.close()
                checks += 3
                if mode == 'missing':
                    (store/'ws/writer/marker.txt').write_text('landed during warmup\n')
                    cli(['land', '--agent', 'writer', '--intent', 'warmup race', 'writer'],
                        store, url)
                    after_land = hashes(store)
                    assert after_land != before
                    kept_after_land = (store/'.mochi-flags').read_bytes()
                    checks += 1
                os.kill(stopped, signal.SIGCONT)
                stopped = None
                wait_for(lambda: 'flags table: warmup gen=' in logpath.read_text(),
                         'flags warmup finished', seconds=90)
                text = logpath.read_text()
                if mode == 'missing':
                    assert 'installed=false' in text
                    assert hashes(store) == after_land
                    assert (store/'.mochi-flags').read_bytes() == kept_after_land
                    checks += 3
                else:
                    assert 'installed=true' in text
                    assert hashes(store) == before
                    checks += 2
                cli(['log', '--json'], store, url)
                checks += 1
            finally:
                if stopped is not None:
                    try:
                        os.kill(stopped, signal.SIGCONT)
                    except ProcessLookupError:
                        pass
                daemon.terminate()
                try:
                    daemon.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    daemon.kill()
                    daemon.wait()
            reference = root/f'{mode}-reference'
            shutil.copytree(store, reference)
            result = subprocess.run([str(args.mochid), 'flags-table'], cwd=reference,
                                    env=env, capture_output=True, timeout=90)
            assert result.returncode == 0
            assert (store/'.mochi-flags').read_bytes() == (reference/'.mochi-flags').read_bytes()
            checks += 1
    print(f'checks {checks} mismatches 0')


if __name__ == '__main__':
    main()
