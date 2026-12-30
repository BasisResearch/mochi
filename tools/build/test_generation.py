"""The real pipe, generation lifetime and ordering, without a daemon."""
from contextlib import contextmanager
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import driver
import lake_session
from fleet import Lost


class Replies(unittest.TestCase):
    @contextmanager
    def process(self, script):
        with TemporaryDirectory() as root:
            command = [sys.executable, "-u", "-c", "import sys, json\n" + script]
            with patch.object(driver, "session_command", return_value=(command, os.environ)):
                lake = lake_session.Lake(Path(root), [], 2)
            try:
                yield lake
            finally:
                self.diagnostics = lake.close()
            self.assertIsNotNone(lake.proc.returncode)
            self.assertFalse(lake.reader.is_alive())

    def test_reverse_order_and_eof(self):
        with self.process("""
print('MOCHI_LAKE ready')
a, b = [json.loads(input()) for _ in range(2)]
assert a == [1, ['+X:o']] and b == [2, ['+Y:o']]
print('MOCHI_LAKE ok 2')
print('diagnostic')
print('MOCHI_LAKE failed 1')
assert sys.stdin.read() == ''
""") as lake:
            lake.ready.result(5)
            a = lake.submit(["+X:o"])
            b = lake.submit(["+Y:o"])
            self.assertIsNone(b.result(5))
            with self.assertRaisesRegex(RuntimeError, "failed"):
                a.result(5)
        self.assertEqual(lake.proc.returncode, 0)

    def test_loss_rejects_every_pending_job(self):
        for reply in ("", "MOCHI_LAKE ok 99", "MOCHI_LAKE ready"):
            with self.subTest(reply=reply), self.process(f"""
print('MOCHI_LAKE ready')
input()
input()
print({reply!r})
""") as lake:
                lake.ready.result(5)
                a = lake.submit(["+X:o"])
                b = lake.submit(["+Y:o"])
                for job in (a, b):
                    with self.assertRaises(Lost):
                        job.result(5)
                with self.assertRaises(Lost):
                    lake.submit(["+Z:o"])

    def test_diagnostic_after_eof(self):
        with self.process("""
print('MOCHI_LAKE ready')
input()
print('MOCHI_LAKE failed 1')
sys.stdin.read()
sys.exit('compiler diagnostic')
""") as lake:
            lake.ready.result(5)
            with self.assertRaisesRegex(RuntimeError, "failed"):
                lake.submit(["+X:o"]).result(5)
        self.assertIn("compiler diagnostic", self.diagnostics)

    def test_duplicate_ack(self):
        with self.process("""
print('MOCHI_LAKE ready')
input()
input()
print('MOCHI_LAKE ok 1')
print('MOCHI_LAKE ok 1')
""") as lake:
            lake.ready.result(5)
            a = lake.submit(["+X:o"])
            b = lake.submit(["+Y:o"])
            a.result(5)
            with self.assertRaises(Lost):
                b.result(5)

    def test_startup_loss(self):
        with self.process("sys.exit(1)") as lake, self.assertRaises(Lost):
            lake.ready.result(5)


class Snapshot(unittest.TestCase):
    def test_delta_and_immutable_inputs(self):
        import transfer
        from store import identity, sha
        with TemporaryDirectory() as tmp:
            parent = Path(tmp).resolve()
            root = parent / "pkg"
            root.mkdir()
            (root / "lean-toolchain").write_text("pin")
            for name in "XY":
                (root / (name + ".lean")).write_text("def value" + name + " := 0")
            context = dict(config=driver.inputs(root), platform="p", toolchain="tc",
                           options=[], env={k: os.getenv(k) for k in driver.ENV})
            a, b = [dict(context, module=n, source=n + ".lean", deps=[],
                         sha256=sha((root / (n + ".lean")).read_bytes())) for n in "XY"]
            digest = sha(b"committed bundle")
            b["deps"] = [["X", identity(a), digest]]
            with patch.object(driver, "workspace", return_value=root):
                first = transfer.Inputs(a, {}).inputs(root)
                later = transfer.Inputs(b, {}, known=frozenset([identity(a)])).inputs(root)
            self.assertEqual(list(later["files"]), ["Y.lean"])
            self.assertEqual(later["records"], [None])
            tree = parent / "private"
            tree.mkdir()
            snapshot = transfer.Workspace(None, parent)
            project = snapshot.fetch(tree, identity(a), first)
            snapshot.installed["X"] = identity(a), digest
            source = project / "X.lean"
            stamp = source.stat().st_mtime_ns
            self.assertEqual(snapshot.fetch(tree, identity(b), later), project)
            for changed in [dict(b, deps=[["X", identity(a), sha(b"different")]]),
                            dict(b, config=sha(b"new config")), dict(b, options=["-Kfoo"])]:
                with self.assertRaises(ValueError):
                    snapshot.fetch(tree, identity(changed), dict(later, descriptor=changed))
            with self.assertRaises(ValueError):
                snapshot.fetch(tree, identity(b), dict(later, files={"X.lean": "AA=="}))
            self.assertEqual(source.stat().st_mtime_ns, stamp)
            self.assertEqual(source.read_bytes(), (root / "X.lean").read_bytes())
