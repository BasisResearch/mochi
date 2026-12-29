"""Integration with B. Replace discovery and the wire, keep worker isolation."""
from pathlib import Path
import json
import secrets
import tempfile
import threading
from unittest.mock import patch

from capacity import Capacity, GiB
import driver
import fleet
import scheduler
from store import Layer, Store, identity, server
from transfer import Workspace
import worker


def check(pin):
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp).resolve()
        root = home/'project'
        (root/'.mochi').mkdir(parents=True)
        (root/'.mochi/base').touch()
        (root/'lean-toolchain').write_text(pin)
        (root/'lakefile.toml').write_text('name = "trial"\ndefaultTargets = ["Q"]\n'
                                          '[[lean_lib]]\nname = "Q"\n')
        (root/'Q').mkdir()
        for n in ('A', 'B'):
            (root/'Q'/f'{n}.lean').write_text(f'def value{n} := 1\n')
        (root/'Q.lean').write_text('import Q.A\nimport Q.B\ndef n := valueA + valueB\n')
        token = secrets.token_hex(32)
        srv = server(Layer(home/'db', GiB), token, 0)
        threading.Thread(target=srv.serve_forever, daemon=True).start()

        def client(name):
            return Store(f'http://127.0.0.1:{srv.server_port}', token, Layer(home/name, GiB))

        coord = client('coordinator')
        services = {i: worker.Service(home, Workspace(client(i), home)) for i in ('w1', 'w2')}
        calls = []

        def route(endpoint, msg, seconds):
            if msg['op'] == 'build':
                calls.append((endpoint.name, msg['targets']))
            return services[endpoint.name].handle(json.loads(json.dumps(msg)))

        def discover():
            return [fleet.Endpoint(n, n, '/unused', False) for n in services]

        try:
            with patch.object(fleet, 'discover', discover), patch.object(fleet.Endpoint, 'request', route), \
                    patch.object(worker, 'sample', return_value=Capacity(2, 0, 8*GiB, 32*GiB, 128*GiB, True)):
                driver.build_package(root, [], [], coord, identity('test'), scheduler.run)
                print(calls)
                assert len(calls) == 3 and len({n for n, _ in calls}) == 2
                assert calls[-1][1] == ['+Q:leanArts']
                calls.clear()
                driver.build_package(root, [], [], coord, identity('test'), scheduler.run)
                assert not calls
        finally:
            srv.shutdown()
            srv.server_close()


if __name__ == '__main__':
    import sys
    check(sys.argv[1]+'\n')
