#!/usr/bin/env python3
"""A land whose connection the server drops must FAIL, not hang.

C31-R-client-hang. A deploy restarted mochid mid-land and the client never noticed:
`mochi land` sat for 2 h 23 min blocked on a futex with no reply, and three agents lost
about two hours each the same way. The message the agent needs already exists --
`unreachableHint` in spec/Main.lean tells them to run `mochi log` first and only re-send
once the first attempt has finished -- so this is not a wording bug. The client simply
never reaches it, because `httpPost` spawns curl with NO timeout of any kind (no
--max-time, no --connect-timeout) and then blocks reading its output.

Two ways a server stops answering, and the client must end with a usable message for both:

  A. RESET. The server accepts the request and then closes with a TCP reset, which is what
     a SIGKILLed daemon looks like to the client.
  B. SILENT. The server accepts the whole request and then never replies and never closes.
     This is the production shape -- a request in flight when a deploy stops the box
     answering -- and it is the one that hung for 2 h 23 min, because nothing bounds the wait.

Both are driven by a stand-in server in this file rather than by killing a real daemon,
because racing a real plan is not a test: the first version of this gate interrupted a
landing that had already finished in under a second, and then reported the resulting
success as the bug. The stand-in makes the moment the reply is withheld exact. The
workspace is still made against a real daemon; only the landing is pointed at the stand-in.

For both the client must, within the budget:
  1. exit non-zero,
  2. say the outcome is UNKNOWN -- never claim nothing was applied, which is false on a
     loaded box (changes 1887 and 1895 are the same landing sent twice), and
  3. tell the agent to check `mochi log` before sending it again.

Usage: land_connection_lost_test.py --mochi PATH --mochid PATH [--budget-s N]
"""
import argparse
import os
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path


def die_with_parent():
    """Make a spawned daemon die if this test does, even if the test is SIGKILLed.

    C31-R-client-hang: `child_cap_probe_cost.sh` left a mochid listening on port 36187
    after a cut-off run, and the lead spent time working out whose it was. A `finally`
    that kills the daemon cannot help when the test itself is killed outright, and
    `start_new_session` actively detaches the daemon from the group that would have
    caught it. PR_SET_PDEATHSIG is the kernel asking to do it for us. setsid still
    happens here so the test can signal the daemon's whole group.
    """
    import ctypes
    os.setsid()
    PR_SET_PDEATHSIG = 1
    ctypes.CDLL('libc.so.6', use_errno=True).prctl(PR_SET_PDEATHSIG, signal.SIGKILL, 0, 0, 0)
    if os.getppid() == 1:        # the parent died during the fork; do not outlive it
        os._exit(0)


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def children_of(pid):
    out = set()
    try:
        for task in Path(f'/proc/{pid}/task').iterdir():
            out.update(int(x) for x in (task / 'children').read_text().split())
    except OSError:
        pass
    return out


def wait_ready(daemon, logpath, budget=300):
    for _ in range(budget * 10):
        if daemon.poll() is not None:
            return f'the daemon exited during boot: {logpath.read_text(errors="replace")[-400:]}'
        if 'ready on' in logpath.read_text(errors='replace'):
            return None
        time.sleep(0.1)
    return 'the daemon never became ready'


def stand_in_server(mode, ready, port_out, project_body):
    """Answer the client's preflight honestly; withhold only the landing's reply.

    The client checks the project id first (GET /api/project, C27-R-project-id) and
    refuses outright if it does not match the workspace, so a stand-in that stalls
    EVERY request tests that guard instead of the hang. Only the POST is withheld.
    """
    import struct
    srv = socket.socket()
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(('127.0.0.1', 0))
    port_out.append(srv.getsockname()[1])
    srv.listen(16)
    ready.set()
    held = []
    while True:
        try:
            conn, _ = srv.accept()
        except OSError:
            return
        conn.settimeout(30)
        head = b''
        try:
            while b'\r\n\r\n' not in head:
                chunk = conn.recv(65536)
                if not chunk:
                    break
                head += chunk
        except (socket.timeout, OSError):
            pass
        line = head.split(b'\r\n', 1)[0].decode('latin1')
        if line.startswith('GET'):
            body = project_body.encode()
            conn.sendall(b'HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: '
                         + str(len(body)).encode() + b'\r\n\r\n' + body)
            conn.close()
            continue
        # The landing. Drain its body, then stop answering.
        try:
            want = 0
            for h in head.split(b'\r\n'):
                if h.lower().startswith(b'content-length:'):
                    want = int(h.split(b':', 1)[1])
            got = len(head.split(b'\r\n\r\n', 1)[1]) if b'\r\n\r\n' in head else 0
            while got < want:
                chunk = conn.recv(1 << 20)
                if not chunk:
                    break
                got += len(chunk)
        except (socket.timeout, OSError):
            pass
        if mode == 'reset':
            conn.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack('ii', 1, 0))
            conn.close()
        else:
            held.append(conn)      # never reply, never close


def run_case(name, mode, mochi, mochid, root, files, budget_s):
    """Make a workspace against a real daemon, then land at the stand-in server."""
    env = dict(os.environ)
    for k in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_READS_LOG'):
        env.pop(k, None)
    env['MOCHI_DISK_FLOOR'] = '0'
    work = root / name
    store, client, src = work / 'store', work / 'client', work / 'src'
    for d in (store, client, src):
        d.mkdir(parents=True)
    for i in range(files):
        (src / f'f{i:04d}.txt').write_text(f'line one of {i}\nline two of {i}\n')
    subprocess.run([str(mochi), 'init'], cwd=store, env=env, check=True, capture_output=True)
    subprocess.run([str(mochi), 'snapshot', '--agent', 'gate', '--intent', 'the fixture',
                    str(src)], cwd=store, env=env, check=True, capture_output=True)

    port = free_port()
    url = f'http://127.0.0.1:{port}'
    logpath = work / 'daemon.log'
    log = logpath.open('w')
    daemon = subprocess.Popen(
        [str(mochid), 'serve', '--hot', '--port', str(port), '--plan-pool', '1', '--footprint'],
        cwd=store, env=env, stdout=log, stderr=log, preexec_fn=die_with_parent)
    try:
        err = wait_ready(daemon, logpath)
        if err:
            return None, f'setup: {err}'
        subprocess.run([str(mochi), 'workspace', 'new', 'w', '--base', 'head', '--remote', url],
                       cwd=client, env=env, check=True, capture_output=True, timeout=900)
        ws = client / 'ws/w'
        (ws / 'f0000.txt').write_text('an edit the landing carries\n')
        proj = subprocess.run(['curl', '-sS', url + '/api/project'],
                             capture_output=True, text=True, timeout=120).stdout
    finally:
        try:
            os.killpg(os.getpgid(daemon.pid), signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        daemon.wait()
        log.close()

    ready, port_out = threading.Event(), []
    t = threading.Thread(target=stand_in_server, args=(mode, ready, port_out, proj), daemon=True)
    t.start()
    if not ready.wait(30):
        return None, 'setup: the stand-in server did not start'
    stall_url = f'http://127.0.0.1:{port_out[0]}'

    # The shipped deadline is the largest server hard cap plus a margin (2,400 s), which is
    # right in production and useless in a gate, so drive the same mechanism at 20 s. A
    # client that does not honour this -- every build before the fix -- still hangs, which
    # is exactly the before/after this gate is for.
    land_env = dict(env, MOCHI_MAX_TIME_S='20')
    t0 = time.monotonic()
    land = subprocess.Popen(
        [str(mochi), 'land', '--agent', 'gate', '--intent',
         'a landing whose server stops answering', 'w', '--remote', stall_url],
        cwd=client, env=land_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        reply = land.communicate(timeout=budget_s)[0].decode('utf-8', 'replace')
        return (land.returncode, reply, time.monotonic() - t0), None
    except subprocess.TimeoutExpired:
        took = time.monotonic() - t0
        state = wchan = ''
        try:
            state = Path(f'/proc/{land.pid}/stat').read_text().split()[2]
            wchan = Path(f'/proc/{land.pid}/wchan').read_text()
        except OSError:
            pass
        kids = children_of(land.pid)
        curl = any('curl' in Path(f'/proc/{k}/comm').read_text(errors="replace")
                   for k in kids if Path(f'/proc/{k}/comm').exists())
        land.kill()
        land.communicate()
        return (None, f'HUNG past {took:.0f}s state={state} wchan={wchan.strip()} '
                      f'curl_still_running={curl}', took), None


def judge(name, code, reply, took, budget_s, failures):
    low = reply.lower()
    print(f'{name}: exit={code} after {took:.0f}s')
    print(f'{name}: reply: {reply.strip()[:300]!r}')
    if code is None:
        failures.append(f'{name}: the client HUNG past {budget_s}s instead of failing '
                        f'({reply.strip()[:160]})')
        return
    if code == 0:
        failures.append(f'{name}: the client reported SUCCESS although the server never replied')
        return
    if 'mochi log' not in low:
        failures.append(f'{name}: exits {code} but does not tell the agent to check `mochi log`: '
                        f'{reply.strip()[:200]!r}')
    for claim in ('nothing was landed', 'was not landed', 'nothing of it was written'):
        if claim in low:
            failures.append(f'{name}: claims "{claim}" when the outcome is NOT known -- a landing '
                            f'has been applied after the client gave up (1887/1895)')
            break


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mochi', required=True)
    ap.add_argument('--mochid', required=True)
    ap.add_argument('--files', type=int, default=800)
    ap.add_argument('--budget-s', type=int, default=120,
                    help='how long the client may take to give up before this is a hang')
    args = ap.parse_args()
    if sys.platform != 'linux':
        print('skip: /proc and process groups are Linux-only')
        return 0
    mochi, mochid = Path(args.mochi).resolve(), Path(args.mochid).resolve()
    for p in (mochi, mochid):
        if not p.exists():
            print(f'setup: {p} does not exist', file=sys.stderr)
            return 2

    failures = []
    root = Path(tempfile.mkdtemp(prefix='land-conn-lost-'))
    try:
        for name, mode in (('A-reset', 'reset'), ('B-silent', 'silent')):
            got, err = run_case(name, mode, mochi, mochid, root, args.files, args.budget_s)
            if err:
                print(err, file=sys.stderr)
                return 2
            judge(name, *got, args.budget_s, failures)
    finally:
        shutil.rmtree(root, ignore_errors=True)

    if failures:
        print('REPRODUCED: ' + '; '.join(failures))
        return 1
    print('ok: a lost connection makes land fail with a message that says to check mochi log')
    return 0


if __name__ == '__main__':
    sys.exit(main())
