#!/usr/bin/env python3
"""A stalled mapped basis child must not take down its parent (macOS or Linux)."""
import argparse
import hashlib
import http.client
import os
from pathlib import Path
import re
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time


def main():
    repo = Path(__file__).resolve().parents[2]
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mochi', type=Path, default=repo/'spec/.lake/build/bin/mochi')
    p.add_argument('--mochid', type=Path, default=repo/'spec/.lake/build/bin/mochid')
    a = p.parse_args()
    if sys.platform not in ('linux','darwin'):
        print('SKIP: read-child SIGSTOP regression needs libproc or Linux /proc')
        return
    from mapped_writer_test import children
    env = {k: v for k, v in os.environ.items() if not k.startswith(('MOCHI_', 'MOCHID_'))}
    env.update(LEAN_NUM_THREADS='6', MOCHI_LEAN_THREADS='6', MOCHI_DISK_FLOOR='0',
               MOCHI_AUTO_UPGRADE='0', MOCHI_NO_MIRROR='1')
    with tempfile.TemporaryDirectory(prefix='mochi-read-cap-') as tmp:
        root = Path(tmp)
        store, src = root/'store', root/'source'
        store.mkdir(); src.mkdir()
        # Long enough to stop the fork before its reply, without replaying a
        # production store. This is process scheduling, not a speed assertion.
        for n in range(96):
            (src/f'f{n}.txt').write_text(f'file {n}\n' + 'x'*32768)
        for args in (['init'], ['snapshot', '--agent', 'fixture', str(src)]):
            subprocess.run([str(a.mochi.resolve()), *args], cwd=store, env=env,
                           check=True, capture_output=True, timeout=60)
        before = {n: hashlib.sha256((store/'.mochi'/n).read_bytes()).hexdigest()
                  for n in ('objects', 'log')}
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0)); port = s.getsockname()[1]
        logpath = root/'daemon.log'
        with logpath.open('wb') as log:
            daemon = subprocess.Popen([str(a.mochid.resolve()), 'serve', '--hot',
                '--footprint', '--plan-pool', '1', '--port', str(port),
                '--read-hard-ms', '250', '--read-soft-ms', '5000',
                '--land-hard-ms', '5000'], cwd=store, env=env, stdout=log, stderr=log)
        stopped = set()
        try:
            deadline = time.monotonic()+30
            while 'ready' not in logpath.read_text():
                assert daemon.poll() is None and time.monotonic() < deadline, logpath.read_text()
                time.sleep(.01)
            # Boot recovery has its own child after readiness. Finish that
            # fixture setup before stopping the requested basis-read child.
            while not (store/'.mochi-flags').exists():
                assert daemon.poll() is None and time.monotonic() < deadline, 'flags fixture setup'
                time.sleep(.01)
            while children(daemon.pid):
                assert daemon.poll() is None and time.monotonic() < deadline, 'boot child remained'
                time.sleep(.002)
            result = []

            def request():
                try:
                    c = http.client.HTTPConnection('127.0.0.1', port, timeout=10)
                    c.request('GET', '/api/cli/diff-basis/1')
                    r = c.getresponse(); result.append((r.status, r.read()))
                    c.close()
                except Exception as e:
                    result.append(repr(e))

            thread = threading.Thread(target=request, daemon=True)
            thread.start()
            deadline = time.monotonic()+3
            while thread.is_alive() and time.monotonic() < deadline and not stopped:
                for pid in children(daemon.pid):
                    try:
                        os.kill(pid, signal.SIGSTOP)
                        stopped.add(pid)
                    except ProcessLookupError:
                        pass
                time.sleep(.0001)
            assert stopped, ('fixture failed to stop its own planning child', str(result)[:140], logpath.read_text()[-1200:])
            # Old binary exits 75 here: its anonymous parent timer beats the
            # child's unrelated 5 s landing budget. The stopped fork inherits
            # the socket, so parent death need not produce EOF for the client.
            time.sleep(.7)
            assert daemon.poll() is None, ('REPRODUCED: read killed daemon',
                                           daemon.returncode, result, logpath.read_text())
            thread.join(8)
            assert not thread.is_alive(), 'capped read did not return'
            assert result and isinstance(result[0], tuple) and result[0][0] == 503, result
            assert b'time cap' in result[0][1], result
            assert 'id=' in logpath.read_text() and 'ws=' in logpath.read_text(), logpath.read_text()
            c = http.client.HTTPConnection('127.0.0.1', port, timeout=3)
            c.request('GET', '/api/project'); r = c.getresponse()
            assert r.status == 200 and r.read(), 'daemon did not serve after refusal'
            c.close()
            assert before == {n: hashlib.sha256((store/'.mochi'/n).read_bytes()).hexdigest()
                              for n in before}, 'read changed store bytes'
            assert re.search(r'kind=diff-basis .*outcome=refused:time', logpath.read_text()), logpath.read_text()
            print('read cap: stalled child refused, parent and next request survive; mismatches 0')
        finally:
            for pid in stopped & children(daemon.pid):
                try: os.kill(pid, signal.SIGKILL)
                except ProcessLookupError: pass
            daemon.terminate()
            try: daemon.wait(timeout=5)
            except subprocess.TimeoutExpired: daemon.kill(); daemon.wait()

        # The explicitly requested in-process mode still has the parent's
        # safety watchdog. A receiver that stops draining its large reply
        # keeps that tracked read live; verify its exit identifies the actual
        # request, rather than allocating a second anonymous watchdog id.
        with logpath.open('wb') as log:
            daemon = subprocess.Popen([str(a.mochid.resolve()), 'serve', '--hot',
                '--footprint', '--plan-in-process', '--port', str(port),
                '--read-hard-ms', '250'], cwd=store, env=env, stdout=log, stderr=log)
        try:
            deadline = time.monotonic()+30
            while 'ready' not in logpath.read_text():
                assert daemon.poll() is None and time.monotonic() < deadline, logpath.read_text()
                time.sleep(.01)
            with socket.socket() as blocked:
                blocked.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
                blocked.connect(('127.0.0.1', port))
                blocked.sendall(b'GET /api/cli/diff-basis/1 HTTP/1.1\r\nHost: localhost\r\n\r\n')
                deadline = time.monotonic()+5
                while daemon.poll() is None and time.monotonic() < deadline:
                    time.sleep(.01)
                assert daemon.poll() == 75, ('parent diagnostic fixture did not hit cap', logpath.read_text())
            assert re.search(r'a read exceeded the hard time cap; exiting request id=\d+ '
                             r'kind=diff-basis ws= elapsed_ms=\d+ budget_ms=250', logpath.read_text()), logpath.read_text()
            print('parent watchdog diagnostic: real request id, kind and ws present')
        finally:
            daemon.terminate()
            try: daemon.wait(timeout=5)
            except subprocess.TimeoutExpired: daemon.kill(); daemon.wait()


if __name__ == '__main__':
    main()
