"""Run against a disposable copy of a release backup. Never opens the live port."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from http.client import HTTPConnection
from pathlib import Path
from time import monotonic as now, sleep
import os, secrets, socket, subprocess as sp, sys, tempfile, threading

HOST = '127.0.0.1'
DROPIN = Path(__file__).with_name('handoff.conf')


def port():
    with socket.socket() as s:
        s.bind((HOST, 0))
        return s.getsockname()[1]


def request(p):
    t = now()
    c = HTTPConnection(HOST, p, timeout=180)
    try:
        c.request('GET', '/api/project', headers={'Connection': 'close'})
        r = c.getresponse()
        return t, r.status, r.read(), now()
    except OSError as e:
        return t, type(e).__name__, b'', now()
    finally:
        c.close()


def wait_ready(p):
    end = now() + 180
    while now() < end:
        _, status, body, _ = request(p)
        if status == 200 and body:
            return body
        sleep(.05)
    raise RuntimeError('no project response')


def run(root, store, binary, managed):
    base = 'handoff-test-' + secrets.token_hex(6)
    unit = base + '.service'
    listen, front = port(), port()
    assert listen != front
    db = root / 'store'
    sp.run(['cp', '-a', '--reflink=auto', store, db], check=True)
    token = root / 'token'
    token.write_text(secrets.token_hex())
    config = root / 'Caddyfile'
    config.write_text('{\n admin off\n auto_https off\n}\nhttp://%s:%s {\n reverse_proxy %s:%s\n}\n'
                      % (HOST, front, HOST, listen))
    ctl = ['systemctl', '--user']
    props = ['-p' + line for line in DROPIN.read_text().splitlines() if '=' in line] if managed else []
    cmd = ['systemd-run', '--user', '--quiet', '--working-directory=' + str(db),
           *props, '--unit', unit, binary, 'serve', '--port', str(listen),
           '--token-file', token, '--hot', '--land-hard-ms', '1800000', '--footprint',
           '--land-mem-mb', '14000', '--plan-pool', '8']
    with (root / 'caddy.log').open('w') as log:
        proxy = sp.Popen(['caddy', 'run', '--config', config], cwd=root,
                         env=dict(os.environ, XDG_CONFIG_HOME=str(root), XDG_DATA_HOME=str(root)),
                         stdout=log, stderr=log)
    print(base, listen, front, flush=True)
    stop = threading.Event()
    results = []
    def hammer():
        with ThreadPoolExecutor(max_workers=128) as pool:
            while not stop.wait(.25):
                results.append(pool.submit(request, front))
    thread = threading.Thread(target=hammer)
    try:
        sp.run(cmd, check=True)
        expected = wait_ready(front)
        if managed:
            def stored():
                return sp.check_output(ctl + ['show', '-p', 'NFileDescriptorStore', '--value', unit]).strip()
            assert stored() == b'1', 'no stored listener'
        thread.start()
        sleep(1)
        # This connection must be owned by the old server when SIGTERM arrives.
        with socket.create_connection((HOST, listen), timeout=5) as slow:
            slow.sendall(b'GET /api/project HTTP/1.1\r\nHost: localhost\r\n')
            sleep(.3)
            t0 = now()
            stopping = sp.Popen(ctl + ['stop', unit])
            sleep(.5)
            try:
                slow.sendall(b'Connection: close\r\n\r\n')
                reply = slow.makefile('rb').read()
            except OSError:
                reply = b''
            drained = b' 200 ' in reply and reply.endswith(expected)
            stopping.wait(timeout=20)
            assert stopping.returncode == 0
        if managed:
            assert stored() == b'1' and drained, 'handoff did not drain'
        t1 = now()
        sp.run(['cp', '-a', '--reflink=auto', db, root / 'backup'], check=True)
        if managed:
            sp.run(ctl + ['start', unit], check=True)
        else:
            sp.run(cmd, check=True)
        assert wait_ready(front) == expected
        t2 = now()
        sleep(1)
    finally:
        stop.set()
        if thread.is_alive():
            thread.join()
        proxy.terminate()
        proxy.wait()
        sp.run(ctl + ['stop', unit], timeout=30)
        if managed:
            sp.run(ctl + ['clean', '--what=fdstore', unit])
    rs = [x.result() for x in results]
    good = sorted(t for _, code, b, t in rs if code == 200 and b == expected)
    bad = [s for s, code, b, _ in rs if code != 200 or b != expected]
    during = [r for r in rs if t1 <= r[0] <= t2]
    print('managed', managed, 'status', Counter(r[1] for r in rs), 'old drained', drained,
          'during backup/boot', len(during), 'stop to ready', round(t2-t0, 3),
          'first to last failure', round(max(bad)-min(bad), 3) if bad else 0,
          'max response gap', round(max(b-a for a, b in zip(good, good[1:])), 3),
          'max latency', round(max(t-s for s, _, _, t in rs), 3), flush=True)
    if managed:
        assert during and not bad


if __name__ == '__main__':
    _, backup, before, after = sys.argv
    for i, exe in enumerate([before, after]):
        with tempfile.TemporaryDirectory() as scratch:
            run(Path(scratch), Path(backup).resolve(), Path(exe).resolve(), bool(i))
