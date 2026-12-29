"""Move a module between A's store and a private Lake snapshot.

The coordinator supplies only the package inputs, never its store credentials.
Dependencies come from the shared store. A single staged module travels back
over the requesting connection. There is no worker-side publish operation.
"""

from base64 import b64decode, b64encode
from pathlib import Path
import os
import platform
import subprocess
from tempfile import TemporaryDirectory

import driver
from store import decode, encode, identity, require, sha


def member(workspace, root, name):
    # Kensa uses sibling source roots. Reject aliases and escape above the
    # checkout, even when an intermediate path component is a symlink.
    path = root / name
    require(name and not Path(name).is_absolute())
    current = root
    for part in Path(name).parts:
        require(part not in (".mochi", ".lake"))
        current = current.parent if part == ".." else current / part
        require(current.is_relative_to(workspace) and not current.is_symlink())
    require(current == path.resolve())
    return current


class Inputs:
    def __init__(self, descriptor, records):
        self.descriptor = descriptor
        self.records = records

    def inputs(self, directory):
        root = Path(directory).resolve()
        ws = driver.workspace(root)
        desc = self.descriptor
        names = {p for p in driver.CONFIG if (root / p).is_file()}
        names.update(str(p.relative_to(root)) for p in (root / "c").rglob("*") if p.is_file())
        names.add(desc["source"])
        for module, key, digest in desc["deps"]:
            dep, expected = self.records[key]
            require(identity(dep) == key and digest == expected and dep["module"] == module)
            names.add(dep["source"])
        files = {p: b64encode(member(ws, root, p).read_bytes()).decode() for p in sorted(names)}
        return dict(descriptor=desc, files=files, package=str(root.relative_to(ws)))

    def install(self, directory, outputs):
        root = Path(directory).resolve()
        files = decode(b64decode(outputs, validate=True), self.descriptor["module"])
        if self.descriptor["facet"] == "o":
            require(any(p.startswith("ir/") and p.endswith((".o", ".o.export", ".o.noexport"))
                        for p in files))
        driver.install(root, root / ".lake/build", files)


class Workspace:
    def __init__(self, store, directory):
        self.store = store
        self.directory = directory

    def identity(self, pin):
        installed = subprocess.check_output(["elan", "toolchain", "list"], text=True, timeout=5)
        if pin.strip() not in {s.split()[0] for s in installed.splitlines() if s.split()}:
            return "", ""
        with TemporaryDirectory(dir=self.directory) as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text(pin)
            return platform.system() + "-" + platform.machine(), driver.toolchain(root)

    def fetch(self, ws, key, inputs):
        root = member(ws, ws, inputs["package"])
        root.mkdir(parents=True, exist_ok=True)
        desc = inputs["descriptor"]
        require(identity(desc) == key)
        for name, data in inputs["files"].items():
            path = member(ws, root, name)
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as out:
                out.write(b64decode(data, validate=True))
        require(driver.inputs(root) == desc["config"])
        require(sha(member(ws, root, desc["source"]).read_bytes()) == desc["sha256"])
        require(driver.toolchain(root) == desc["toolchain"])
        require(desc["env"] == {k: os.getenv(k) for k in driver.ENV})
        if not desc["deps"]:
            return root
        # A distinct owner prevents releasing a coordinator or sibling's pins.
        owner = identity([key, str(root)])
        try:
            if any(key not in self.store.records for _, key, _ in desc["deps"]):
                self.store.index(desc["config"], owner)
            for module, dep_key, digest in desc["deps"]:
                dep, expected = self.store.records[dep_key]
                require(dep["config"] == desc["config"] and dep["module"] == module and expected == digest)
                require(sha(member(ws, root, dep["source"]).read_bytes()) == dep["sha256"])
                files = self.store.fetch(dep_key, owner)
                require(files is not None)
                driver.install(root, root / ".lake/build", files)
        finally:
            self.store.release(owner)
        return root

    def stage(self, root, descriptor):
        module = descriptor["module"]
        files = driver.output(root, root / ".lake/build", module.replace(".", "/"))
        payload = encode(files)
        decode(payload, module)
        return b64encode(payload).decode()
