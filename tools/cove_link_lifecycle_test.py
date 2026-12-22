"""Local regression for the daemon, launcher and policy cache. No real links."""

import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import select
import socket
import subprocess
import tempfile
import time


def require(ok, message):
    if not ok:
        raise AssertionError(message)


@contextmanager
def running(argv, env, cwd, **kw):
    child = subprocess.Popen(argv, env=env, cwd=cwd, **kw)
    try:
        yield child
    finally:
        if child.poll() is None:
            child.terminate()
            try:
                child.wait(timeout=3)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait()
        if child.stdin:
            child.stdin.close()
        if child.stdout:
            child.stdout.close()


def zombies(parent):
    table = subprocess.check_output(["ps", "-axo", "ppid=,stat="], text=True)
    return sum(int(p) == parent and s.startswith("Z") for p, s in
               (line.split() for line in table.splitlines() if line.strip()))


def session(binpath, common, name, env, tmp):
    cmd = [binpath, "attach", *common, "--predict", "off", "--create", name,
           "--", "/bin/sh", "-c", 'echo ready; read answer; echo "got-$answer"']
    with running(cmd, env, tmp, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                 stderr=subprocess.STDOUT) as client:
        output = b""
        sent = False
        end = time.monotonic() + 12
        while time.monotonic() < end:
            if not select.select([client.stdout], [], [], .1)[0]:
                continue
            part = os.read(client.stdout.fileno(), 8192)
            if not part:
                break
            output += part
            if not sent and b"ready" in output:
                client.stdin.write(b"ok\r")
                client.stdin.flush()
                sent = True
            if (name + " exited (0)").encode() in output:
                break
        require(sent and output.count(b"got-ok") == 1 and
                (name + " exited (0)").encode() in output, repr(output[-300:]))


def check(binpath, client_bin, tmp, count, mode):
    host = f"reap-{os.getpid()}"
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
        sock.bind(("127.0.0.1", 0))
        port = str(sock.getsockname()[1])
    addr = ["--addr", "127.0.0.1", "--port", port]
    common = ["--host", host, *addr]
    config = tmp / ".config/cove-link"
    config.mkdir(parents=True)
    (config / "allow").write_text("node fixture\n")
    standin = tmp / "tailscale"
    standin.write_text("""#!/bin/sh
[ "$1" = whois ] && [ "$3" = 127.0.0.1 ] || exit 1
echo call >> "$HOME/lookups"
if test -f "$HOME/unavailable"; then exit 1; fi
if test -f "$HOME/deny"; then
  echo '{"Node":{"ComputedName":"other"}}'
else
  echo '{"Node":{"ComputedName":"fixture"}}'
fi
""")
    standin.chmod(0o700)
    env = dict(PATH=os.environ["PATH"], HOME=str(tmp), TERM="dumb",
               COVE_LINK_TEST="1", COVE_LINK_TAILSCALE=str(standin),
               COVE_LINK_DIR=str(tmp / "holders"))
    daemon = [binpath, "daemon", "--bind", "127.0.0.1", "--port", port]
    link = [client_bin, "linkd", host, *addr]

    def reachable(ms):
        probe = subprocess.run([binpath, "reach", *common, "--ms", str(ms)],
                               cwd=tmp, env=env, timeout=ms / 1000 + 3)
        require(probe.returncode in (0, 1), "probe command failed")
        return probe.returncode == 0

    with running(daemon, env, tmp) as service:
        if mode != "sessions":
            flag = tmp / mode
            flag.touch()
            require(not reachable(1300), "premature admission")
            flag.unlink()
            require((tmp / "lookups").read_text().splitlines() == ["call"],
                    "lookup missing or repeated before its expiry")
            require(reachable(6300) == (mode == "unavailable"), "wrong cache lifetime")
            expected = 2 if mode == "unavailable" else 1
            require(len((tmp / "lookups").read_text().splitlines()) == expected,
                    "unexpected lookup count")
            print(mode, "checked")
            return
        require(reachable(3000), "test daemon not reachable")
        with running(link, env, tmp) as client:
            # Older clients use l/. Both create a fresh, per-host socket.
            sockets = [tmp / ".cache/cove-link" / name / (host + ".sock")
                       for name in ("l2", "l")]
            end = time.monotonic() + 5
            while client.poll() is None and time.monotonic() < end:
                if any(path.is_socket() for path in sockets):
                    break
                time.sleep(.025)
            require(any(path.is_socket() for path in sockets), "test link not ready")
            for i in range(count):
                session(client_bin, common, f"s{i}", env, tmp)
            require(client.poll() is None and service.poll() is None, "child exited")
            n = zombies(service.pid)
            print(count, "interactive sessions,", n, "zombies under daemon")
            require(n == 0, "unreaped shell")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, default=Path(__file__).resolve().parents[1]
                        / "spec/.lake/build/bin/cove-link")
    parser.add_argument("--client", type=Path, help="client binary for compatibility checks")
    parser.add_argument("--sessions", type=int, default=8)
    parser.add_argument("--sessions-only", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.sessions <= 100:
        parser.error("expected 1 to 100 sessions")
    client = str((args.client or args.bin).resolve())
    for mode in (["sessions"] if args.sessions_only else ["sessions", "unavailable", "deny"]):
        with tempfile.TemporaryDirectory(prefix="reap-", dir="/tmp") as path:
            check(str(args.bin.resolve()), client, Path(path), args.sessions, mode)


if __name__ == "__main__":
    main()
