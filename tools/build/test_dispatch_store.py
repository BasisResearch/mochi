"""Exercise a real Lean import across isolated workers and a private store.
Run beside A's driver.py and store.py. No persistent service or real Dango targets.
"""
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import tempfile
import threading
import unittest
from unittest.mock import patch

import driver
from store import Layer, Store, server, identity, encode
import fleet
import scheduler
import worker
from transfer import Workspace, member
from capacity import Capacity, GiB


class DispatchStore(unittest.TestCase):
    def test_two_roots(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name).resolve()
        pin = (Path(__file__).resolve().parents[2] / "spec/lean-toolchain").read_text()
        token = secrets.token_hex(32)
        reader = secrets.token_hex(32)
        srv = server(Layer(base / "shared", GiB), token, 0, reader=reader)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.server_close)
        self.addCleanup(srv.shutdown)

        def client(name, secret):
            return Store(f"http://127.0.0.1:{srv.server_port}", secret, Layer(base / name, GiB))

        source = base / "source"
        ref = source / "lean-core"
        ref.mkdir(parents=True)
        (source / "Ext").mkdir()
        (source / "Ext/Input.lean").write_text("def value : Nat := 41\n")
        (ref / "lean-toolchain").write_text(pin)
        (ref / "lakefile.toml").write_text(
            'name = "trial"\n[[lean_lib]]\nname = "Ext"\nsrcDir = ".."\n'
            '[[lean_lib]]\nname = "Q"\n')
        (ref / "Q.lean").write_text("import Ext.Input\ndef nextValue := value + 1\n")
        workspace = base / "workspace"
        shutil.copytree(source, workspace)
        project = workspace / "lean-core"
        targets = ["+Q:o", "+Ext.Input:o"]
        subprocess.run(["lake", "--rehash", "build", *targets], cwd=ref,
                       env=dict(os.environ, LEAN_NUM_THREADS="1"), check=True)
        store = client("coordinator", token)
        owner = identity("coordinator")
        devices = {n: worker.Service(base, Workspace(client(n, reader), base)) for n in ("a", "b")}
        issued = []

        def route(endpoint, msg, seconds):
            if msg["op"] == "build":
                issued.append(endpoint.name)
            return devices[endpoint.name].handle(json.loads(json.dumps(msg)))

        def discover():
            name = "b" if issued else "a"
            return [fleet.Endpoint(name, name, "/unused", False)]

        with patch.object(driver, "workspace", return_value=workspace), \
             patch.object(fleet, "discover", discover), patch.object(fleet.Endpoint, "request", route), \
             patch.object(fleet, "REPORT_TTL", 0), \
             patch.object(worker, "sample", return_value=Capacity(4, 0, 8*GiB, 32*GiB, 128*GiB, True)):
            driver.build_package(project, targets, [], store, owner, scheduler.run)
        self.assertEqual(issued, ["a", "b"])
        with patch.object(driver, "workspace", return_value=workspace), \
             patch.object(fleet, "discover", side_effect=AssertionError):
            driver.build_package(project, targets, [], store, owner, scheduler.run)
        for stem in ["Ext/Input", "Q"]:
            out = driver.output(project, project / ".lake/build", stem)
            expected = driver.output(ref, ref / ".lake/build", stem)
            self.assertEqual(encode(out), encode(expected), stem)
        self.assertEqual(len(store.index(driver.inputs(project), owner)), 2)
        store.release(owner)

    def test_checkout_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp).resolve()
            root = ws / "lean-core"
            root.mkdir()
            (root / "link").symlink_to(ws.parent)
            self.assertEqual(member(ws, root, "../Kensa/A.lean"), ws / "Kensa/A.lean")
            for path in ["link/x", "../../x", "/x", "../.mochi/base", "link/../x"]:
                with self.assertRaises(ValueError):
                    member(ws, root, path)
