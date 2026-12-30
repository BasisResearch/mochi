"""Check executable output paths with real pinned Lake, across unrelated roots."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import driver


class Portable(unittest.TestCase):
    def test_worker_roots(self):
        # Ask the compiler to persist the input file name. A log-only
        # substitution cannot make these oleans agree.
        pin = (Path(__file__).resolve().parents[2]/'spec/lean-toolchain').read_text()
        with TemporaryDirectory() as directory:
            bundles = []
            for name in ['one', 'different-length']:
                root = Path(directory).resolve()/name
                (root/'Lib').mkdir(parents=True)
                (root/'lean-toolchain').write_text(pin)
                (root/'lakefile.toml').write_text('name = "portable"\n[[lean_lib]]\nname = "Lib"\n')
                (root/'Lib/Probe.lean').write_text('''import Lean
open Lean Elab Term
elab "captureInput" : term => do
  return mkStrLit (← getFileName)
def probe := captureInput
''')
                env = dict(driver.lake_env(root), LEAN_NUM_THREADS='1')
                command = ['lake', '--rehash', 'build', '+Lib.Probe:o']
                subprocess.run(command, cwd=root, env=env, check=True)
                build = root/'.lake/build'
                files = driver.output(root, build, 'Lib/Probe')
                obj = files['lib/lean/Lib/Probe.olean']
                self.assertIn(b'Lib/Probe.lean', obj)
                self.assertNotIn(os.fsencode(root), obj)
                subprocess.run(command, cwd=root, check=True)
                self.assertEqual(driver.output(root, build, 'Lib/Probe'), files)
                bundles.append(files)
            self.assertEqual(bundles[0], bundles[1])

    def test_precompiled_library(self):
        pin = (Path(__file__).resolve().parents[2]/'spec/lean-toolchain').read_text()
        with TemporaryDirectory() as directory:
            ws = Path(directory).resolve()
            root, dep = ws/'app', ws/'dep'
            root.mkdir()
            (dep/'Ext').mkdir(parents=True)
            for package in (root, dep):
                (package/'lean-toolchain').write_text(pin)
            (dep/'lakefile.toml').write_text('''name = "dep"
[[lean_lib]]
name = "Ext"
globs = ["Ext.*"]
precompileModules = true
''')
            (dep/'Ext.lean').write_text('import Ext.A\nimport Ext.B\n')
            (dep/'Ext/A.lean').write_text('def a := 1\n')
            (dep/'Ext/B.lean').write_text('def b := 2\n')
            (root/'lakefile.toml').write_text('''name = "app"
[[require]]
name = "dep"
path = "../dep"
[[lean_lib]]
name = "App"
''')
            (root/'App.lean').write_text('import Ext.A\ndef app := a\n')
            subprocess.run(['lake', 'update'], cwd=root, check=True)
            driver.layout(root).project(ws)
            graph, native = driver.graph(root, [], ['+App:leanArts'])
            self.assertEqual(set(native), {'Ext', 'Ext.A', 'Ext.B'})
            source, deps, direct, linked = graph['App']
            self.assertEqual(linked, ['Ext', 'Ext.B'])
            subprocess.run(['lake', *driver.lake_args(root), 'build', '+App:leanArts'],
                           cwd=root, env=driver.lake_env(root), check=True)
            files = driver.output(root, root/'.lake/build', 'App')
            desc = dict(source=source, module='App', deps=[[d, '', ''] for d in deps],
                        direct=direct, linkOnly=linked)
            driver.verify(root, desc, files)
