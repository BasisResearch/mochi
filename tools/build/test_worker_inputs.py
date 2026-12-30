"""Exercise transfer independently of a live Dango deployment."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from types import SimpleNamespace

import driver
import transfer
from store import Layer, Store, identity, sha


class WorkerInputs(unittest.TestCase):
    def test_elan_pin(self):
        requested = "leanprover/lean4:nightly-2026-09-21"
        resolved = "leanprover/lean4-nightly:nightly-2026-09-21"
        state = dict(installed=[dict(resolved_name=resolved)],
                     resolved_active=dict(live=dict(Ok=resolved)))
        with TemporaryDirectory() as tmp:
            w = transfer.Workspace(SimpleNamespace(local=SimpleNamespace(budget=1024)), Path(tmp))
            with patch.object(transfer.subprocess, "check_output") as elan, \
                 patch.object(driver, "toolchain", return_value="fingerprint") as fingerprint:
                elan.return_value = json.dumps(dict(toolchains=state))
                self.assertEqual(w.identity(requested)[1], "fingerprint")
                self.assertEqual(elan.call_args.args[0], ["elan", "dump-state", "--no-net"])
                state["installed"].clear()
                elan.return_value = json.dumps(dict(toolchains=state))
                self.assertEqual(w.identity(requested), ("", ""))
                fingerprint.assert_called_once()

    def test_eviction(self):
        memo = transfer.Memo(6)
        memo.put("a", {"x": b"12"})
        memo.put("b", {"y": b"34"})
        held = memo.get("b")
        memo.get("a")
        memo.put("c", {"z": b"56"})
        self.assertIsNone(memo.get("b"))
        self.assertEqual(held, {"y": b"34"})
        memo.put("d", {"big": b"oversize"})
        self.assertIsNone(memo.get("d"))
        self.assertEqual(memo.used, 6)

    def test_source_bytes_follow_digest(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "lean-toolchain").write_text("pin")
            source = root / "Example.lean"
            source.write_bytes(b"def answer := 1")
            msg = dict(deps=[], source=source.name, sha256=sha(source.read_bytes()),
                       config=driver.inputs(root))
            memo = transfer.Memo(1024)
            with patch.object(driver, "workspace", return_value=root):
                first = transfer.Inputs(msg, {}, memo).inputs(root)
                source.write_bytes(b"def answer := 2")
                changed = dict(msg, sha256=sha(source.read_bytes()))
                second = transfer.Inputs(changed, {}, memo).inputs(root)
                self.assertNotEqual(first["files"], second["files"])
                self.assertEqual(transfer.Inputs(msg, {}, memo).inputs(root), first)
                with self.assertRaises(ValueError):
                    transfer.Inputs(dict(msg, sha256=sha(b"wrong")), {}, memo).inputs(root)
                with self.assertRaises(ValueError):
                    transfer.Inputs(dict(msg, config=sha(b"wrong")), {}, memo).inputs(root)

    def test_locked_packages(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            ws = base / "checkout"
            root = ws / "lean"
            root.mkdir(parents=True)
            path = "../../sibling"
            locked = ".lake/packages/upstream/Inner"
            for package in [".", path, locked]:
                directory = root / package
                directory.mkdir(parents=True, exist_ok=True)
                (directory / "lakefile.toml").write_text('name = "example"\n')
            (root / "lean-toolchain").write_text("pin")
            (root / "lake-manifest.json").write_text(json.dumps(dict(
                version="1.2.0", packagesDir=".lake/packages", packages=[
                    dict(name="sibling", type="path", dir=path),
                    dict(name="upstream", type="git", subDir="Inner", configFile="lakefile.toml")])))
            (root / path / "D.lean").write_text("def d := 0\n")
            driver.layout(root).project(ws)
            path = ".lake/mochi-deps/sibling"
            src = path + "/D.lean"
            desc = dict(source=src, module="D", package=path, deps=[], config=driver.inputs(root),
                        sha256=sha((root / src).read_bytes()), toolchain="tc", platform="p",
                        env={k: os.getenv(k) for k in driver.ENV}, options=[])
            with patch.object(driver, "workspace", return_value=ws):
                msg = transfer.Inputs(desc, {}).inputs(root)
            dest = base / "scratch"
            dest.mkdir()
            workspace = transfer.Workspace(Store("http://127.0.0.1:1", "reader",
                                                Layer(base / "db", 1 << 20)), base)
            project = workspace.fetch(dest, identity(desc), msg)
            self.assertEqual(driver.inputs(project), desc["config"])
            self.assertEqual((project / src).read_bytes(), (root / src).read_bytes())
            self.assertTrue((project / locked / "lakefile.toml").is_file())
            self.assertEqual(driver.layout(project).build(desc), project / path / ".lake/build")
            for bad in ["../../../escape", ".lake/build/x", ".lake/packages/pkg/.mochi/base",
                        ".lake/config/0/lakefile.olean", "x/../D.lean"]:
                with self.assertRaises(ValueError):
                    transfer.member(dest, project, bad)

    def test_config_boundary(self):
        desc = dict(config="a", platform="p", toolchain="tc", options=[], env={})
        for key in desc:
            self.assertNotEqual(transfer.config_key(desc), transfer.config_key(dict(desc, **{key: "b"})))

    def test_sibling_build(self):
        from bench import measure
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            checkout = base / "checkout"
            root = checkout / "lean"
            root.mkdir(parents=True)
            dep = base / "sibling"
            dep.mkdir()
            (dep / "lakefile.toml").write_text('name = "dep"\n[[lean_lib]]\nname = "D"\n')
            (dep / "D.lean").write_text("def d : Nat := 21\n")
            (root / "lakefile.toml").write_text(
                'name = "application"\n[[require]]\nname = "dep"\npath = "../../sibling"\n'
                '[[lean_lib]]\nname = "Main"\n')
            (root / "Main.lean").write_text("import D\ndef answer := d + d\n")
            pin = Path(__file__).resolve().parents[2] / "spec/lean-toolchain"
            (root / "lean-toolchain").write_bytes(pin.read_bytes())
            (root / "lake-manifest.json").write_text(json.dumps(dict(
                version="1.2.0", packagesDir=".lake/packages", name="application",
                lakeDir=".lake", packages=[dict(name="dep", type="path", scope="",
                    dir="../../sibling", configFile="lakefile.toml", inherited=False,
                    manifestFile="lake-manifest.json")])))
            with patch.object(driver, "workspace", return_value=checkout):
                measure(root, ["Main"], workers=2, slots=1)
            self.assertTrue((root / ".lake/build/lib/lean/Main.olean").is_file())
            self.assertTrue((root / ".lake/mochi-deps/dep/.lake/build/lib/lean/D.olean").is_file())
            self.assertFalse((dep / ".lake").exists())

    def test_precompiled_library(self):
        """A consumer needs native objects outside its Lean import closure."""
        from bench import measure
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            pin = Path(__file__).resolve().parents[2] / "spec/lean-toolchain"
            (root / "lean-toolchain").write_bytes(pin.read_bytes())
            (root / "lakefile.toml").write_text(
                'name = "plugins"\n[[lean_lib]]\nname = "Plugin"\nglobs = ["Plugin", "Plugin.+"]\n'
                'precompileModules = true\n[[lean_lib]]\nname = "Consumer"\n')
            (root / "Plugin").mkdir()
            (root / "Plugin.lean").write_text("import Plugin.Visible\n")
            (root / "Plugin/Visible.lean").write_text("def visible := 7\n")
            (root / "Plugin/Extra.lean").write_text("def extra := 8\n")
            (root / "Consumer.lean").write_text("import Plugin\ndef answer := visible\n")
            with patch.object(driver, "workspace", return_value=root):
                measure(root, ["Consumer"], workers=2, slots=1)
            self.assertTrue((root / ".lake/build/lib/lean/Consumer.olean").is_file())
            self.assertTrue(list((root / ".lake/build/ir/Plugin").glob("Extra.c.o*")))
