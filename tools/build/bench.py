"""Benchmark an isolated authority and worker services. Discovery, capacity
and transport are fixtures. Every module returns the real worker timings.
"""
import argparse
import json
import secrets
import tempfile
import threading
import time
from pathlib import Path
from unittest.mock import patch

import driver
import fleet
import scheduler
import worker
from capacity import Capacity, GiB
from store import Layer, Store, identity, server
from transfer import Workspace


def measure(root, targets, workers, slots):
    token = secrets.token_hex(32)
    reader = secrets.token_hex(32)
    with tempfile.TemporaryDirectory() as d:
        home = Path(d)
        srv = server(Layer(home/'shared', 16*GiB), token, 0, reader=reader)
        threading.Thread(target=srv.serve_forever, daemon=True).start()

        def client(name, secret):
            return Store(f'http://127.0.0.1:{srv.server_port}', secret, Layer(home/name, 8*GiB))

        services = {str(i): worker.Service(home, Workspace(client(str(i), reader), home))
                    for i in range(workers)}
        calls = []

        def route(endpoint, msg, timeout):
            if msg['op'] == 'build':
                calls.append(endpoint.name)
                print('start', len(calls), endpoint.name, msg['targets'], flush=True)
            return services[endpoint.name].handle(json.loads(json.dumps(msg)))

        def discover():
            return [fleet.Endpoint(n, n, '/unused', False) for n in services]

        capacity = Capacity(slots+1, 0, (slots+1)*2*GiB, (slots+8)*2*GiB, 128*GiB, True)
        try:
            with patch.object(fleet, 'discover', discover), patch.object(fleet.Endpoint, 'request', route), \
                    patch.object(worker, 'sample', return_value=capacity):
                for phase in ['cold', 'warm']:
                    calls.clear()
                    start = time.monotonic()
                    actions = driver.build_package(root, targets, [], client('coordinator', token),
                                                   identity(str(root)), scheduler.run)
                    seconds = time.monotonic()-start
                    for a in actions:
                        print('ROW', json.dumps(dict(phase=phase, module=a['module'],
                              deps=len(a['deps']), **a.get('worker', {}), **a['coordinator'])))
                    print(phase, seconds, len(calls), 'workers', workers, 'slots', slots, flush=True)
                    assert phase == 'cold' or not calls
        finally:
            srv.shutdown()
            srv.server_close()


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--workers', type=int, default=2)
    cli.add_argument('--slots', type=int, default=1)
    cli.add_argument('root', type=Path)
    cli.add_argument('targets', nargs='*')
    args = cli.parse_args()
    measure(args.root.resolve(), args.targets, args.workers, args.slots)
