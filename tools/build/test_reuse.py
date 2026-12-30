"""Store admission, Lake inventory and path projection regression tests."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import driver
from store import Layer, Store
from test_store import DESC, FILES, A, B


class Reuse(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.ws = Path(tmp.name).resolve()/'checkout'
        self.root = self.ws/'project'
        (self.root/'.lake').mkdir(parents=True)

    def test_batch(self):
        shared = Layer(self.ws/'shared', 1)
        store = Store('http://127.0.0.1:1', '', Layer(self.ws/'local', 1))
        store.rpc = shared.request
        a = store.publish(DESC, FILES, A)
        b = store.publish(dict(DESC, source='other'), FILES, B)
        keys = store.digests('test', A)
        store.release(B)
        pins = store.reserve(keys, B)
        self.assertEqual(pins, {a: keys[a]})
        store.release(A)
        self.assertIsNone(store.fetch(b, B, reserved=pins))
        self.assertEqual(store.fetch(a, B, reserved=pins), FILES)
        out = self.root/'.lake/build'
        driver.install(self.root, out, FILES)
        with patch('store.decode', side_effect=AssertionError('full decompression')):
            manifest = dict(store.manifests(pins))[a]
        self.assertEqual(driver.inventory(out, 'P', {}), manifest.keys())
        self.assertEqual(driver.resident(out, manifest, self.root),
                         driver.installed_hashes(self.root, FILES))
        (out/'lib/lean/P.olean.private').touch()
        self.assertNotEqual(driver.inventory(out, 'P', {}), manifest.keys())
        (out/'lib/lean/P.olean').write_bytes(b'forged!!')
        self.assertIsNone(driver.resident(out, manifest, self.root))
        store.release(B)
        self.assertFalse(store.digests('test', A))

    def test_build_repair(self):
        shared = Layer(self.ws/'shared', 1)
        store = Store('http://127.0.0.1:1', '', Layer(self.ws/'local', 1))
        store.rpc = shared.request
        root = self.root
        out = root/'.lake/build'
        graph = {'P': ['P.lean', [], [], []], 'Q': ['Q.lean', ['P'], ['P'], []]}
        for name in graph:
            (root/(name+'.lean')).touch()
        jobs = []
        class Worker:
            def build(self, directory, targets, options):
                name = targets[0][1:].partition(':')[0]
                jobs.append(name)
                data = {k.replace('P.', name+'.'): v for k, v in FILES.items()}
                data['ir/'+name+'.setup.json'] = driver.canonical(dict(
                    name=name, isModule=False, importArts=dict.fromkeys(graph[name][1])))
                data['lib/lean/'+name+'.trace'] = driver.canonical(dict(
                    depHash='1', outputs={}, inputs=[[name+'.lean', '1']]))
                data['lib/lean/'+name+'.olean'] = bytes([len(jobs)])
                driver.install(root, out, data)

        def schedule(actions, execute):
            for action in actions:
                execute(action, Worker())

        def run():
            with patch.object(driver, 'toolchain', return_value='fingerprint'), \
                 patch.object(driver, 'workspace', return_value=self.ws), \
                 patch.object(driver, 'graph', return_value=(graph, [])), \
                 patch.object(driver, 'lake_env', return_value={}), \
                 patch.object(driver.subprocess, 'run'):
                return driver.build_package(root, [], [], store, A, schedule)

        actions = run()
        self.assertEqual(jobs, ['P', 'Q'])
        p = out/'lib/lean/P.olean'
        q = out/'lib/lean/Q.olean'
        old = q.stat().st_ino
        p.write_bytes(b'x')
        extra = out/'lib/lean/P.olean.private'
        extra.touch()
        run()
        self.assertFalse(extra.exists())
        self.assertEqual(p.read_bytes(), bytes([1]))
        self.assertEqual(q.stat().st_ino, old)
        self.assertEqual(jobs, ['P', 'Q'])
        reserve = store.reserve
        def collect(keys, owner):
            store.release(A, keep=[actions[1]['key']])
            return reserve(keys, owner)
        with patch.object(store, 'reserve', collect):
            run()
        self.assertEqual(jobs, ['P', 'Q', 'P', 'Q'])
        self.assertEqual(q.read_bytes(), bytes([4]))

    def test_inventory(self):
        ctx = dict(config='x', options=[])
        def plan():
            driver.plan_graph(self.root, self.ws, driver.layout(self.root), [], ctx)
        with patch.object(driver, 'graph', return_value=({}, set())) as graph:
            plan()
            plan()
            self.assertEqual(graph.call_count, 1)
            path = self.root/'New.lean'
            path.touch()
            plan()
            path.write_text('def x := 1')
            plan()
            ctx['options'] = ['-Kopt']
            plan()
            (self.root/'.lake/mochi-graph').write_text('partial')
            plan()
            self.assertEqual(graph.call_count, 5)

    def test_private_closure(self):
        d = dict(module='P', source='P.lean', deps=[['D', A, B], ['T', B, A]], direct=['D'])
        files = {'lib/lean/P.trace': b'{"inputs":[["P.lean","abc"]],"depHash":"1"}'}
        for visible in [['D'], ['T'], ['D', 'Unknown']]:
            files['ir/P.setup.json'] = json.dumps(dict(name='P', isModule=True,
                                                       importArts=dict.fromkeys(visible)))
            if visible == ['D']:
                driver.verify(self.root, d, files)
            else:
                with self.assertRaises(ValueError):
                    driver.verify(self.root, d, files)

    def test_plugin_paths(self):
        (self.root/'lean-toolchain').write_text('pin')
        files = dict(FILES)
        path = 'ir/P.setup.json'
        files[path] = driver.canonical(dict(name='P', plugins=[dict(path='/build/lean/lib/share.so')]))
        with patch.object(driver, 'trace_prefix', return_value='/build/lean'):
            files[path] = driver.canonical_log(self.root, files[path])
        self.assertIn(driver.TOOL_MARK, files[path])
        out = self.root/'.lake/build'
        with patch.object(driver, 'trace_prefix', return_value='/other-prefix'):
            driver.install(self.root, out, files)
            self.assertIn(b'/other-prefix/lib/share.so', (out/path).read_bytes())
            manifest = {p: [len(b), driver.sha(b)] for p, b in files.items()}
            self.assertEqual(driver.resident(out, manifest, self.root),
                             driver.installed_hashes(self.root, files))
            self.assertEqual(driver.output(self.root, out, 'P'), files)

    def test_project(self):
        sibling = self.ws.parent/'sibling'
        config = sibling/'Sub'
        config.mkdir(parents=True)
        (config/'lakefile.toml').write_text('name="lib"\nsrcDir=".."')
        (sibling/'A.lean').write_text('def a := 1')
        entry = dict(name='lib', type='path', dir='../../sibling/Sub', configFile='lakefile.toml')
        lock = self.root/'lake-manifest.json'
        lock.write_text(json.dumps(dict(packages=[entry], version='1.2.0')))
        driver.layout(self.root).project(self.ws)
        rel = '.lake/mochi-deps/lib/A.lean'
        self.assertEqual(driver.layout(self.root).owner(rel), '.lake/mochi-deps/lib/Sub')
        self.assertEqual((self.root/rel).read_text(), 'def a := 1')
        (sibling/'A.lean').unlink()
        driver.layout(self.root).project(self.ws)
        self.assertFalse((self.root/rel).exists())
        (self.root/rel).symlink_to(config/'lakefile.toml')
        (sibling/'A.lean').touch()
        with self.assertRaises(ValueError):
            driver.layout(self.root).project(self.ws)
        entry['name'] = '..'
        lock.write_text(json.dumps(dict(packages=[entry], version='1.2.0')))
        with self.assertRaises(ValueError):
            driver.layout(self.root)
