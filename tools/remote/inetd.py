#!/usr/bin/env python3
"""Test harness (not shipped): serve `mochid` on 127.0.0.1:PORT the way systemd's
socket activation with Accept=yes does on the box: one process per connection,
the connection as its stdin and stdout, the store directory as its cwd.
Usage: inetd.py MOCHID STORE-DIR PORT [KILL-PROBABILITY MAX-DELAY-SECONDS]
With a kill probability, each process is killed (SIGKILL) with that
probability after a random delay: the crash test (tools/remote/crash_test.sh)."""
import os, random, socket, subprocess, sys

mochid, store, port = sys.argv[1], sys.argv[2], int(sys.argv[3])
pk, dmax = (float(sys.argv[4]), float(sys.argv[5])) if len(sys.argv) > 5 else (0.0, 0.0)
s = socket.socket(); s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s.bind(("127.0.0.1", port)); s.listen(64)
print("ready", flush=True)
while True:
    c, _ = s.accept()
    # sequential like the store lock; each request is its own process
    p = subprocess.Popen([mochid], stdin=c.fileno(), stdout=c.fileno(), cwd=store)
    if random.random() < pk:
        try:
            p.wait(timeout=random.uniform(0, dmax))
        except subprocess.TimeoutExpired:
            p.kill()
            print("killed", flush=True)
    p.wait()
    c.close()
