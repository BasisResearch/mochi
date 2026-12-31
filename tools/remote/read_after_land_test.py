#!/usr/bin/env python3
"""An acknowledged land is visible immediately, including while caches update.

Linux regression: a FIFO stalls the private daemon's existing flags-cache write.
The store is already durable at that point. An acknowledgement must wait for
publication; after release, every read must see the change without retries.
No production requests, injected daemon code, or changed request expectations.
"""
import argparse
import http.client
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import time
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis


def wait_for(test, description, timeout=30):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if test():
            return
        time.sleep(.02)
    raise AssertionError(f'timed out: {description}')


def main():
    repo = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mochi', type=Path, default=repo / 'spec/.lake/build/bin/mochi')
    parser.add_argument('--mochid', type=Path, default=repo / 'spec/.lake/build/bin/mochid')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    mochi, mochid = args.mochi.resolve(), args.mochid.resolve()
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHID_FOOTPRINT',
                'MOCHI_AUTO_UPGRADE', 'MOCHI_LEANFACTS'):
        env.pop(key, None)
    temporary = tempfile.TemporaryDirectory(prefix='mochi-read-after-land-') if args.out is None else None
    root = Path(temporary.name) if temporary else args.out.resolve()
    if not temporary:
        root.mkdir(parents=True, exist_ok=False)
    source, store, client = [root / n for n in ('source', 'store', 'client')]
    for path in (source, store, client):
        path.mkdir()
    (source / 'f.txt').write_text('initial content\n')
    checks = 0

    def cli(words, cwd, remote=None, expected=0):
        nonlocal checks
        command = [str(mochi), *words] + (['--remote', remote] if remote else [])
        result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=45)
        assert result.returncode == expected, (words, result.returncode, result.stdout, result.stderr)
        checks += 1
        return result.stdout

    def get(target):
        connection = http.client.HTTPConnection('127.0.0.1', port, timeout=5)
        try:
            connection.request('GET', target)
            reply = connection.getresponse()
            body = reply.read()
            assert reply.status == 200, (target, reply.status, body)
            return body
        finally:
            connection.close()

    env.update(genesis(mochi, mochid, store, source))
    with socket.socket() as reserve:
        reserve.bind(('127.0.0.1', 0))
        port = reserve.getsockname()[1]
    url = f'http://127.0.0.1:{port}'
    logpath = root / 'daemon.log'
    daemon = None
    landing = None
    fifo = store / '.mochi-flags.tmp'
    reader = None
    try:
        with logpath.open('wb') as log:
            daemon = subprocess.Popen([str(mochid), 'serve',
                                       '--plan-pool', '1', '--port', str(port)],
                                      cwd=store, env=env, stdout=log, stderr=log)
        wait_for(lambda: 'ready on' in logpath.read_text(), 'daemon ready')
        cli(['workspace', 'new', 'writer', '--base', 'head'], client, url)
        # Warm the path and numbered-baseline caches before changing the snapshot.
        assert b'initial content' in get('/api/cli/raw/f.txt')
        cli(['workspace', 'status', 'writer'], client, url)
        (client / 'ws/writer/f.txt').write_text('committed content\n')
        os.mkfifo(fifo)
        with (root / 'land.out').open('wb') as out, (root / 'land.err').open('wb') as err:
            landing = subprocess.Popen([str(mochi), 'land', '--agent', 'freshness',
                                        '--intent', 'read after committed land', 'writer',
                                        '--remote', url], cwd=client, env=env, stdout=out, stderr=err)
        # Linux exposes the blocked FIFO open. This is a synchronization point,
        # not a guessed cache-update duration or a sleep racing the reader.
        def writer_blocked():
            assert daemon.poll() is None, logpath.read_text()
            for task in Path(f'/proc/{daemon.pid}/task').iterdir():
                try:
                    if 'wait_for_partner' in (task / 'wchan').read_text():
                        return True
                except FileNotFoundError:
                    pass
            return False
        wait_for(writer_blocked, 'flags writer blocked at FIFO')
        assert b'read after committed land' not in get('/api/cli/log/1')
        try:
            landing.wait(timeout=1)
        except subprocess.TimeoutExpired:
            pass
        assert landing.poll() is None, (
            'land acknowledged before publishing its read bundle',
            (root / 'land.out').read_bytes(), (root / 'land.err').read_bytes())
        checks += 2
        # Opening the reader releases the existing cache writer. Its small write
        # fits in the FIFO; it closes and renames before publication and reply.
        reader = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
        assert landing.wait(timeout=30) == 0, (root / 'land.err').read_bytes()
        checks += 1
        assert b'read after committed land' in get('/api/cli/log/1')
        assert b'committed content' in get('/api/cli/raw/f.txt')
        assert b'committed content' in cli(['show', 'f.txt'], client, url)
        assert b'read after committed land' in cli(['log', '-n', '1'], client, url)
        assert b'no edits on change 2' in cli(['workspace', 'status', 'writer'], client, url)
        cli(['conflicts', '--json'], client, url)
        # A batchless reply retains its generation and cannot need a publication.
        cli(['refresh', 'writer'], client, url)
        assert b'no edits on change 2' in cli(['workspace', 'status', 'writer'], client, url)
        checks += 5
        print(f'checks {checks} mismatches 0: publish before acknowledgement; immediate log/show/status/conflicts')
    finally:
        if daemon is not None:
            daemon.terminate()
            try:
                daemon.wait(timeout=5)
            except subprocess.TimeoutExpired:
                daemon.kill()
                daemon.wait()
        if landing is not None and landing.poll() is None:
            landing.terminate()
            landing.wait(timeout=5)
        if reader is not None:
            os.close(reader)
        if temporary:
            temporary.cleanup()


if __name__ == '__main__':
    main()
