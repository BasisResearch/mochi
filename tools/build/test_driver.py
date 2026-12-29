"""Use two installed Lean versions in one authority. No live workspace or profile."""
from pathlib import Path
import sys
import json
from tempfile import TemporaryDirectory
from threading import Thread

import driver
import fixture
from store import Layer, Store, server, identity


def test(pins):
    with TemporaryDirectory() as d:
        home = Path(d).resolve()
        token = 'test'*10
        authority = Layer(home/'db', 1 << 28)
        srv = server(authority, token, 0)
        Thread(target=srv.serve_forever, daemon=True).start()

        def client(name):
            return Store(f'http://127.0.0.1:{srv.server_port}', token, Layer(home/name, 1 << 28))

        def package(name, pin):
            p = home/name
            (p/'.mochi').mkdir(parents=True)
            (p/'.mochi/base').touch()
            (p/'lean-toolchain').write_text(pin+'\n')
            (p/'lakefile.toml').write_text('name = "trial"\ndefaultTargets = ["Q"]\n'
                                          '[[lean_lib]]\nname = "Q"\n')
            (p/'Q').mkdir()
            (p/'Q/A.lean').write_text('def a : Nat := 1\n')
            (p/'Q/B.lean').write_text('import Q.A\ndef b := a\n')
            (p/'Q.lean').write_text('import Q.B\n')
            return p

        calls = []
        class Record(fixture.Worker):
            def build(self, path, targets, options):
                calls.extend(targets)
                super().build(path, targets, options)

        def schedule(actions, execute):
            for action in actions:
                execute(action, Record())
                assert action['key'] == identity(action['descriptor'])

        def run(root, cache, count, options=None):
            calls.clear()
            driver.build_package(root, ['Q:static'], options or [], cache, identity(str(root)), schedule)
            assert len(calls) == count, calls
            assert (root/'.lake/build/ir/Q/A.c.o.export').is_file()
            return list(calls)

        try:
            a, b = client('one'), client('two')
            p, q = package('p', pins[0]), package('q', pins[0])
            class WrongClosure(fixture.Worker):
                def build(self, root, targets, options):
                    super().build(root, targets, options)
                    path = Path(root)/'.lake/build/ir/Q/A.setup.json'
                    setup = json.loads(path.read_bytes())
                    setup['importArts'] = {'Undeclared': []}
                    path.write_text(json.dumps(setup))

            def wrong(actions, execute):
                execute(actions[0], WrongClosure())

            try:
                driver.build_package(p, ['Q:static'], [], a, identity(str(p)), wrong)
            except ValueError:
                assert not a.index(driver.inputs(p), identity(str(p)))
            else:
                raise AssertionError('incorrect closure published')
            run(p, a, 3)
            run(q, b, 0)
            unrelated = q/'.lake/build/bin/other'
            unrelated.parent.mkdir(exist_ok=True)
            unrelated.write_text('unrelated')
            run(q, b, 0)
            assert unrelated.read_text() == 'unrelated'
            (q/'Q/B.lean').write_text('import Q.A\ndef b := a+1\n')
            assert run(q, b, 2) == ['+Q.B:o', '+Q:o']
            run(q, b, 3, ['-Kflavor=fresh'])
            with (q/'lakefile.toml').open('a') as f:
                f.write('# changed configuration\n')
            run(q, b, 3)
            other = package('other', pins[1])
            run(other, b, 3)
            run(other, b, 0)
            run(p, a, 0)
            old = (p/'.lake/build/lib/lean/Q.olean').read_bytes()
            def lost(actions, execute):
                raise RuntimeError('worker lost')
            try:
                driver.build_package(p, [], [], a, identity(str(p)), lost)
            except RuntimeError as e:
                assert str(e) == 'worker lost'
            else:
                raise AssertionError('worker loss ignored')
            assert (p/'.lake/build/lib/lean/Q.olean').read_bytes() == old
            print('cross-toolchain, fresh checkout, import closure, config, options and worker loss passed')
        finally:
            srv.shutdown()
            srv.server_close()


if __name__ == '__main__':
    test(sys.argv[1:])
