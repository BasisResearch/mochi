#!/usr/bin/env python3
"""Print N consecutive free TCP ports on 127.0.0.1, one per line.

Why this exists (C27-R-daemon-crash-flake): the suites derived their port from
`$$ % 20000`, so two runs whose PIDs happened to line up -- or any other process
holding that number -- took the same port. A suite whose daemon then failed to bind
did not notice: its client reached whatever else was listening, and the run failed
later with something unrelated, which is what a flake looks like. Reproduced on
demand by occupying the port `retry_test.sh`'s second daemon wants: the suite failed
with `FileNotFoundError: 'C2/ws/q/D.lean'`, exactly the reported flake, because
`workspace new` had succeeded against a FOREIGN store that has no D.lean.

Ports are chosen by binding port 0 and reading back what the kernel gave, which is
the only way to ask "what is free" without a race against the answer. The sockets are
held open until every port is chosen, so the N ports cannot be the same one twice,
then closed; a caller that waits before binding can still lose the port to someone
else, which is why the suites also check that the daemon they reach is serving their
own store.

Production's ports are never returned (7878 mochi, 7879 cove, 7880 kensa).

Usage: free_port.py [N]      (default 1)
"""
import socket
import sys

RESERVED = {7878, 7879, 7880}


def main() -> int:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    held, ports = [], []
    try:
        while len(ports) < n:
            s = socket.socket()
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
            if port in RESERVED:
                s.close()
                continue
            held.append(s)
            ports.append(port)
    finally:
        for s in held:
            s.close()
    print("\n".join(str(p) for p in ports))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
