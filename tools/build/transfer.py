"""Move a module between A's store and a private Lake snapshot.

The coordinator supplies only the package inputs, never its store credentials.
Dependencies come from the shared store. A single staged module travels back
over the requesting connection. There is no worker-side publish operation.
"""

from base64 import b64decode, b64encode
from collections import OrderedDict
from copy import copy
from dataclasses import dataclass, field
from pathlib import Path
from threading import Lock
from types import MappingProxyType
import json
import os
import platform
import subprocess
from tempfile import TemporaryDirectory

import driver
from store import canonical, decode, encode, identity, require, sha


def member(workspace, root, name):
    # Kensa uses sibling source roots. Reject aliases and escape above the
    # checkout, even when an intermediate path component is a symlink.
    path = root / name
    require(name and not Path(name).is_absolute())
    current = root
    parts = Path(name).parts
    require(os.path.normpath(name) == name)
    for i, part in enumerate(parts):
        require(part not in (".mochi", ".git"))
        if part == ".lake":
            require(len(parts) > i+2 and parts[i+1] in ("packages", "mochi-deps"))
        current = current.parent if part == ".." else current / part
        require(current.is_relative_to(workspace) and not current.is_symlink())
    require(current == path.resolve())
    return current


class Memo:
    """Immutable verified bytes. No IO, pin or wait under the table lock."""

    def __init__(self, budget):
        self.budget = budget
        self.used = 0
        self.entries = OrderedDict()
        self.lock = Lock()

    def get(self, key):
        with self.lock:
            if key in self.entries:
                self.entries.move_to_end(key)
                return self.entries[key][1]

    def put(self, key, files):
        size = sum(len(p) + len(b) for p, b in files.items())
        if not size or size > self.budget:
            return
        with self.lock:
            if key in self.entries:
                return
            while self.used + size > self.budget:
                self.used -= self.entries.popitem(last=False)[1][0]
            self.entries[key] = size, MappingProxyType(dict(files))
            self.used += size


def config_key(desc):
    return identity([desc[k] for k in ("config", "platform", "toolchain", "options", "env")])


@dataclass
class Inputs:
    descriptor: dict
    records: dict
    sources: Memo = field(default_factory=lambda: Memo(32 << 20))

    def inputs(self, directory):
        root = Path(directory).resolve()
        ws = driver.workspace(root)
        desc = self.descriptor
        names = {desc["source"]: desc["sha256"]}
        # Send just the records for this closure. Encode internal edges by
        # index into the ordered triples already present in the action.
        records = []
        positions = {key: i for i, (_, key, _) in enumerate(desc["deps"])}
        for module, key, digest in desc["deps"]:
            dep, expected = self.records[key]
            require(digest == expected and dep["module"] == module)
            records.append(dict(dep, deps=[positions[k] for _, k, _ in dep["deps"]]))
            names[dep["source"]] = dep["sha256"]

        def read(name):
            path = (root / name).resolve()
            if not path.is_relative_to(ws):
                # Only the driver's declared sibling Lean sources can leave
                # the checkout. Materialise source links as regular files.
                require(name.endswith(".lean") and driver.source(root, ws, name) is not None)
            safe = member(ws.parent, ws.parent, str(path.relative_to(ws.parent)))
            return safe.read_bytes()

        # A build reuses the same source in every downstream closure.
        # Cache only bytes checked against the driver's content keys.
        config = (root, desc["config"])
        cached = self.sources.get(config)
        if cached is None:
            raw = {n: read(n) for n in driver.layout(root).config_files()}
            require(identity({n: sha(b) for n, b in raw.items()}) == desc["config"])
            cached = {n: b64encode(b).decode() for n, b in raw.items()}
            self.sources.put(config, cached)
        files = dict(cached)
        for name, digest in names.items():
            key = (root, name, digest)
            source = self.sources.get(key)
            if source is None:
                data = read(name)
                require(sha(data) == digest)
                source = {name: b64encode(data).decode()}
                self.sources.put(key, source)
            files.update(source)
        return dict(descriptor=desc, records=records, files=files,
                    package=str(root.relative_to(ws.parent)))

    def install(self, directory, outputs):
        root = Path(directory).resolve()
        files = decode(b64decode(outputs, validate=True), self.descriptor["module"])
        if self.descriptor["facet"] == "o":
            require(any(p.startswith("ir/") and p.endswith((".o", ".o.export", ".o.noexport"))
                        for p in files))
        driver.install(root, driver.layout(root).build(self.descriptor), files)


class Workspace:
    def __init__(self, store, directory):
        self.store = store
        self.directory = directory
        self.configs = Memo(32 << 20)
        self.imports = Memo(min(1 << 30, store.local.budget // 4))

    def identity(self, pin):
        # Elan normalizes e.g. lean4:nightly-* to lean4-nightly:nightly-*.
        # Resolve the exact pin offline before running any toolchain shim.
        with TemporaryDirectory(dir=self.directory) as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text(pin)
            state = json.loads(subprocess.check_output(
                ["elan", "dump-state", "--no-net"], cwd=root, timeout=5))["toolchains"]
            active = state["resolved_active"]["live"].get("Ok")
            if active not in {entry["resolved_name"] for entry in state["installed"]}:
                return "", ""
            return platform.system() + "-" + platform.machine(), driver.toolchain(root)

    def fetch(self, ws, key, inputs):
        root = member(ws, ws, inputs["package"])
        root.mkdir(parents=True, exist_ok=True)
        desc = inputs["descriptor"]
        require(identity(desc) == key)
        sources = {}
        for name, data in inputs["files"].items():
            path = member(ws, root, name)
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as out:
                raw = b64decode(data, validate=True)
                out.write(raw)
                sources[name] = sha(raw)
        layout = driver.layout(root)
        for name in layout.packages:
            member(ws, root, name)
        require(driver.inputs(root) == desc["config"])
        require(sources[desc["source"]] == desc["sha256"])
        require(desc["env"] == {k: os.getenv(k) for k in driver.ENV})
        for name, data in (self.configs.get(config_key(desc)) or {}).items():
            path = root / ".lake/config" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)

        if not desc["deps"]:
            require(not inputs["records"])
            return root

        # This is a new private directory containing only regular files
        # we created above. Store.decode checked each module-relative path.
        # No other process sees these inputs before the compiler starts.
        prefix = canonical(str(root))[1:-1]
        builds = {name: layout.build({"package": name}) for name in layout.packages}
        def materialize(dep, files):
            build = builds[dep.get("package", ".")]
            for name, data in files.items():
                path = build / name
                if name.endswith((".trace", ".setup.json")):
                    data = driver.localize(root, data, prefix)
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as out:
                    out.write(data)

        # Only this attempt owns the records and pins. A memo hit is a
        # strong reference to a verified copy, independent of store GC.
        store = copy(self.store)
        store.records = {}
        for (module, dep_key, digest), record in zip(desc["deps"], inputs["records"], strict=True):
            dep = dict(record, deps=[desc["deps"][i] for i in record["deps"]])
            require(dep["module"] == module and dep["config"] == desc["config"])
            require(sources[dep["source"]] == dep["sha256"])
            require(identity(dep) == dep_key)
            files = self.imports.get((dep_key, digest))
            if files is None:
                store.records[dep_key] = dep, digest
            else:
                materialize(dep, files)
        if store.records:
            owner = identity([key, str(root)])
            try:
                pins = store.reserve(store.records, owner)
                require(pins.keys() == store.records.keys())
                for dep_key, (dep, digest) in store.records.items():
                    files = store.fetch(dep_key, owner, reserved=pins)
                    require(files is not None)
                    self.imports.put((dep_key, digest), files)
                    materialize(dep, files)
            finally:
                store.release(owner)
        return root

    def stage(self, root, descriptor):
        module = descriptor["module"]
        files = driver.output(root, driver.layout(root).build(descriptor), module.replace(".", "/"))
        payload = encode(files)
        decode(payload, module)
        # Only Lake's compiled configuration is reusable. Keep generated
        # module outputs private and let Lake validate the config trace.
        key = config_key(descriptor)
        if self.configs.get(key) is None:
            config = root / ".lake/config"
            compiled = {}
            for path in config.rglob("lakefile.olean"):
                trace = path.with_suffix(".olean.trace")
                for item in (path, trace):
                    require(item.resolve() == item and item.is_file())
                    compiled[str(item.relative_to(config))] = item.read_bytes()
            if compiled:
                require(driver.inputs(root) == descriptor["config"])
                self.configs.put(key, compiled)
        return b64encode(payload).decode()
