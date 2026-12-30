"""Exercise the worker pipe with real Lake jobs and an open stdin."""
import json
from pathlib import Path
import queue
import subprocess
from tempfile import TemporaryDirectory
from threading import Thread
import unittest

import driver


class Session(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        pin = Path(__file__).resolve().parents[2]/'spec/lean-toolchain'
        (self.root/'lean-toolchain').write_bytes(pin.read_bytes())
        (self.root/'Q').mkdir()
        (self.root/'Q/A.lean').write_text('def a := 1\n')
        (self.root/'Q/B.lean').write_text('import Q.A\ndef b := a + 1\n')

    def start(self, options):
        cmd, env = driver.session_command(self.root, options)
        proc = subprocess.Popen(cmd, cwd=self.root, env=dict(env, LEAN_NUM_THREADS='1'),
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                text=True)
        replies = queue.Queue()

        def read():
            for line in proc.stdout:
                if line.startswith('MOCHI_LAKE '):
                    replies.put(line.strip().removeprefix('MOCHI_LAKE '))
            replies.put('EOF')

        reader = Thread(target=read)
        reader.start()

        def close():
            if proc.poll() is None:
                proc.kill()
            proc.wait(timeout=10)
            reader.join(timeout=10)
            proc.stdout.close()
            proc.stdin.close()

        self.addCleanup(close)
        self.proc = proc
        self.reply = lambda: replies.get(timeout=120)
        self.assertEqual(self.reply(), 'ready')

    def send(self, i, target):
        self.proc.stdin.write(json.dumps([i, [target]])+'\n')
        self.proc.stdin.flush()

    def test_pipeline(self):
        (self.root/'lakefile.lean').write_text('''import Lake
open Lake DSL
package probe
lean_lib Q where
  srcDir := if get_config? flavor == some "normal" then "." else "wrong"
''')
        self.start(['-Kflavor=normal'])
        self.send(1, '+Q.A:leanArts')
        self.assertEqual(self.reply(), 'ok 1')
        build = self.root/'.lake/build'
        trace = build/'lib/lean/Q/A.trace'
        stamp = trace.stat().st_mtime_ns
        self.send(2, '+Q.B:o')
        # This source only arrives with the next request.
        (self.root/'Q/C.lean').write_text('import Q.A\ndef c := a + 2\n')
        self.send(3, '+Q.C:leanArts')
        self.proc.stdin.close()
        self.assertCountEqual([self.reply(), self.reply()], ['ok 2', 'ok 3'])
        self.assertEqual(self.proc.wait(timeout=15), 0)
        self.assertTrue((build/'ir/Q/B.c.o.export.trace').is_file())
        self.assertTrue((build/'lib/lean/Q/C.trace').is_file())
        self.assertEqual(trace.stat().st_mtime_ns, stamp)

    def test_package_override(self):
        # The original path is unavailable on the worker.
        (self.root/'lakefile.toml').write_text(
            'name = "probe"\n[[require]]\nname = "dep"\npath = "../missing"\n'
            '[[lean_lib]]\nname = "Q"\n')
        entry = dict(name='dep', scope='', type='path', dir='../missing',
                     configFile='lakefile.toml', manifestFile='lake-manifest.json',
                     inherited=False)
        (self.root/'lake-manifest.json').write_text(json.dumps(dict(
            version='1.2.0', packagesDir='.lake/packages', name='probe',
            lakeDir='.lake', packages=[entry])))
        dep = self.root/'.lake/mochi-deps/dep'
        dep.mkdir(parents=True)
        (dep/'lakefile.toml').write_text('name = "dep"\n[[lean_lib]]\nname = "D"\n')
        (dep/'D.lean').write_text('def d := 42\n')
        (self.root/'Q/P.lean').write_text('import D\ndef p := d\n')
        self.start([])
        self.send(1, '+D:leanArts')
        self.assertEqual(self.reply(), 'ok 1')
        trace = dep/'.lake/build/lib/lean/D.trace'
        stamp = trace.stat().st_mtime_ns
        self.send(2, '+Q.P:leanArts')
        self.assertEqual(self.reply(), 'ok 2')
        self.assertEqual(trace.stat().st_mtime_ns, stamp)
        self.proc.stdin.close()
        self.assertEqual(self.proc.wait(timeout=15), 0)

    def test_failed_job(self):
        (self.root/'lakefile.toml').write_text('name = "probe"\n[[lean_lib]]\nname = "Q"\n')
        (self.root/'Q/Bad.lean').write_text('def bad := unknownName\n')
        self.start([])
        self.send(8, '+Q.Bad:leanArts')
        self.assertEqual(self.reply(), 'failed 8')
        self.proc.stdin.close()
        self.assertNotEqual(self.proc.wait(timeout=15), 0)

    def test_duplicate(self):
        (self.root/'lakefile.toml').write_text('name = "probe"\n[[lean_lib]]\nname = "Q"\n')
        self.start([])
        self.send(1, '+Q.A:leanArts')
        self.assertEqual(self.reply(), 'ok 1')
        self.send(1, '+Q.B:leanArts')
        self.assertEqual(self.reply(), 'EOF')
        self.assertNotEqual(self.proc.wait(timeout=15), 0)
