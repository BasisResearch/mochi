#!/bin/sh
# Exercise the real listener without needing a running systemd user instance.
# Hold a duplicate like the service manager, queue more requests than slots,
# then pass exactly that descriptor to a fresh daemon.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir store src
echo hi >src/hello
(cd store && "$1" init >/dev/null && "$1" snapshot --agent seed ../src >/dev/null)
python3 - "$2" <<'PY'
import os, socket, subprocess, sys
from contextlib import ExitStack

with socket.socket() as s:
    s.bind(('127.0.0.1', 0))
    addr = s.getsockname()

request = b'GET /api/project HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n'
with ExitStack() as stack:
    notice = stack.enter_context(socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM))
    notice.bind(os.path.abspath('notify'))
    notice.settimeout(30)
    args = [sys.argv[1], 'serve', '--port', str(addr[1]), '--reads', '1', '--conns', '2']
    env = dict(os.environ, MOCHID_HANDOFF='1', FDSTORE='1', NOTIFY_SOCKET=notice.getsockname())

    def launch(cmd, fds=()):
        p = subprocess.Popen(cmd, cwd='store', env=env, pass_fds=fds)
        def cleanup():
            if p.poll() is None:
                p.kill()
                p.wait()
        stack.callback(cleanup)
        return p

    def connect():
        c = stack.enter_context(socket.create_connection(addr, timeout=20))
        c.sendall(request)
        return c

    def answer(c):
        with c.makefile('rb') as f:
            data = f.read()
        assert data.count(b'HTTP/1.1 200') == 1, data[:160]
        return data.split(b'\r\n\r\n', 1)[1]

    p = launch(args)
    msg, fds, _, _ = socket.recv_fds(notice, 256, 1)
    assert b'FDSTORE=1' in msg and b'READY=1' in msg and len(fds) == 1
    listener = stack.enter_context(socket.socket(fileno=fds[0]))
    assert listener.getsockname() == addr
    expected = answer(connect())
    p.terminate()
    assert p.wait(timeout=15) == 0
    queued = [connect() for _ in range(12)]
    fd = listener.fileno()
    env.update(LISTEN_FDS='1', LISTEN_FDNAMES='mochid')
    # Set LISTEN_PID in the child, just before exec.
    activate = 'import os,sys; os.dup2(int(sys.argv[1]),3); os.environ["LISTEN_PID"]=str(os.getpid()); os.execv(sys.argv[2],sys.argv[2:])'
    p = launch([sys.executable, '-c', activate, str(fd), *args], (fd,))
    assert notice.recv(256) == b'READY=1'
    for c in queued:
        assert answer(c) == expected
    assert answer(connect()) == expected
    p.terminate()
    assert p.wait(timeout=15) == 0
PY
