"""Benchmark the driver with private HTTP store and two isolated worker services.
Only Dango discovery, capacity and wire are replaced in the sandbox.
"""
import json
import secrets
import sys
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

root = Path(sys.argv[1]).resolve()
token = secrets.token_hex(32)
with tempfile.TemporaryDirectory() as d:
    home = Path(d)
    srv = server(Layer(home/'shared', 16*GiB), token, 0)
    threading.Thread(target=srv.serve_forever, daemon=True).start()

    def client(name):
        return Store(f'http://127.0.0.1:{srv.server_port}', token, Layer(home/name, 8*GiB))

    services = {n: worker.Service(home, Workspace(client(n), home)) for n in ['a','b']}
    calls = []

    def route(endpoint, msg, timeout):
        if msg['op'] == 'build':
            calls.append(endpoint.name)
            print(len(calls), endpoint.name, msg['targets'], flush=True)
        return services[endpoint.name].handle(json.loads(json.dumps(msg)))

    def discover():
        return [fleet.Endpoint(n, n, '/unused', False) for n in services]

    try:
        with patch.object(fleet, 'discover', discover), patch.object(fleet.Endpoint, 'request', route), \
                patch.object(worker, 'sample', return_value=Capacity(2, 0, 8*GiB, 32*GiB, 128*GiB, True)):
            for phase in ['cold', 'warm']:
                calls.clear()
                start = time.monotonic()
                driver.build_package(root, sys.argv[2:], [], client('coordinator'), identity(str(root)), scheduler.run)
                print(phase, time.monotonic()-start, len(calls), flush=True)
                assert phase == 'cold' or not calls
    finally:
        srv.shutdown()
        srv.server_close()
