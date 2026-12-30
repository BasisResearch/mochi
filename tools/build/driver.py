"""Lake supplies the module graph. Only a scheduled miss produces an artifact."""
import fcntl
import json
import os
import platform
import socket
import subprocess
import sys
import tempfile
import tomllib
import threading
import time
from functools import lru_cache
from pathlib import Path

from store import Layer, Store, canonical, identity, sha, require

CONFIG = ['lakefile.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json']
SCHEMA = 2
ENV = ['LEAN_CC', 'LEAN_CFLAGS', 'LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT',
       'LAKE_EXTRA_ARGS', 'CC', 'CFLAGS', 'CXXFLAGS', 'LDFLAGS']
MARK = b'@MOCHI_PACKAGE_ROOT@'
TOOL_MARK = b'@MOCHI_LEAN_PREFIX@'


def workspace(path):
    for p in (path, *path.parents):
        if (p/'.mochi/base').is_file():
            return p
    raise ValueError('run mochi build inside a Mochi workspace')


class Layout:
    """Resolve Lake's locked dependency directories without fetching anything."""

    def __init__(self, root):
        self.root = Path(root)
        self.packages = {'.': self.root}
        self.overrides = []
        self.projections = {}
        lock = self.root/'lake-manifest.json'
        if not lock.is_file():
            return
        manifest = json.loads(lock.read_bytes())
        self.version = manifest['version']
        for entry in manifest.get('packages', []):
            name = entry['name']
            require(name and Path(name).name == name and not name.startswith('.'))
            require(entry.get('configFile', 'lakefile.lean') in ('lakefile.lean', 'lakefile.toml'))
            if entry['type'] == 'path':
                src = Path(entry['dir'])
                require(not src.is_absolute() and not any(
                    part.startswith('.') and part != '..' for part in src.parts))
                # Give path dependencies private build roots too. A build
                # must never replace a sibling checkout's .lake/build.
                rel = '.lake/mochi-deps/' + entry['name']
                origin = (self.root/src).resolve()
                self.projections[rel] = origin
                # A package can place its lakefile below its source root.
                # A worker sees the projected config, never the live sibling.
                nested = Path(rel)/origin.name
                if (self.root/nested/'lakefile.toml').is_file() and not (self.root/rel/'lakefile.toml').is_file():
                    rel = str(nested)
            else:
                require(entry['type'] == 'git')
                rel = str(Path(manifest['packagesDir'])/entry['name']/(entry.get('subDir') or ''))
            require(not Path(rel).is_absolute() and '.mochi' not in Path(rel).parts
                    and '..' not in Path(rel).parts and rel != '.')
            self.overrides.append(dict(entry, type='path', dir=rel))
            path = self.root/rel
            require(path.resolve() == path and rel not in self.packages)
            self.packages[rel] = path

    def project(self, ws):
        """Materialise only declared source files. No VCS metadata or outputs."""
        for rel, origin in self.projections.items():
            require(origin.is_dir() and origin.is_relative_to(ws.parent) and
                    origin != ws.parent and not self.root.is_relative_to(origin))
            require(not any(p.startswith('.') for p in origin.relative_to(ws.parent).parts))
            target = self.root/rel
            config = origin/'lakefile.toml'
            require(config.resolve() == config)
            if config.is_file() and tomllib.loads(config.read_text()).get('srcDir') == '..':
                origin = origin.parent
                require(origin != ws.parent and not self.root.is_relative_to(origin))
            require(target.resolve() == target)
            target.mkdir(parents=True, exist_ok=True)
            seen = set()
            for directory, dirs, files in os.walk(origin):
                dirs[:] = [d for d in dirs if not d.startswith('.')]
                for f in files:
                    if f not in CONFIG and not f.endswith(('.lean', '.c', '.h')):
                        continue
                    path = Path(directory)/f
                    dest = target/path.relative_to(origin)
                    require(dest.resolve() == dest and path.resolve().is_relative_to(origin))
                    seen.add(dest)
                    data = path.read_bytes()
                    if not dest.exists() or dest.read_bytes() != data:
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        with tempfile.NamedTemporaryFile(dir=dest.parent, delete=False) as tmp:
                            tmp.write(data)
                        os.replace(tmp.name, dest)
            for directory, dirs, files in os.walk(target):
                dirs[:] = [d for d in dirs if not d.startswith('.')]
                for f in files:
                    path = Path(directory)/f
                    if path not in seen and (f in CONFIG or f.endswith(('.lean', '.c', '.h'))):
                        path.unlink()

    def config_files(self):
        names = []
        for pkg in self.packages.values():
            files = [pkg/f for f in CONFIG]
            if (pkg/'c').is_dir():
                files.extend(sorted((pkg/'c').rglob('*')))
            for p in files:
                if p.is_file():
                    require(p.resolve().is_relative_to(pkg))
                    names.append(os.path.relpath(p, self.root))
        return names

    def owner(self, src):
        p = Path(src)
        owners = [(len(Path(name).parts), name) for name in self.packages
                  if p.is_relative_to(name) or any(
                      Path(name).is_relative_to(rel) and p.is_relative_to(rel)
                      for rel in self.projections)]
        return max(owners)[1] if owners else '.'

    def build(self, desc):
        path = self.packages[desc.get('package', '.')]/'.lake/build'
        require(path == path.resolve())
        return path


def layout(root):
    return Layout(root)


# Lake invokes Lean with absolute source paths. Lean serialises some of
# those names into the olean. Make the compiler input spelling independent
# of the private worker directory, before compilation. Keep every option
# and use the actual pinned compiler for all requests, including probes.
LEAN_ARGV = r"""
import os, sys
argv = sys.argv[1:]
for i, arg in enumerate(argv):
    if arg.endswith('.lean') and os.path.isabs(arg):
        name = os.path.relpath(arg)
        argv[i] = name if os.path.dirname(name) else './' + name
# LEAN_NUM_THREADS alone still allowed asynchronous elaboration to
# produce different serialized environments with identical inputs.
if '--setup' in argv:
    argv.insert(0, '-j1')
os.execv(lean, [lean, *argv])
"""


# Darwin otherwise records the absolute output filename as LC_ID_DYLIB.
CLANG_ARGV = r"""
import os, sys
args = sys.argv[1:]
if '-shared' in args and '-o' in args:
    output = args[args.index('-o')+1]
    if output.endswith('.dylib') and '-install_name' not in args:
        args.extend(['-install_name', '@rpath/'+os.path.basename(output)])
os.execv(clang, [clang, *args])
"""


def lake_env(root, directory=None):
    """Prepare a private Lake sysroot once per worker attempt."""
    root = Path(root).resolve()
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=root,
                                          text=True).strip())
    shim = (directory or root/'.lake')/'mochi-toolchain'
    require(shim.resolve() == shim)
    (shim/'bin').mkdir(parents=True)
    wrappers = {'lean': LEAN_ARGV}
    if sys.platform == 'darwin':
        wrappers['clang'] = CLANG_ARGV
    for parent in [prefix, prefix/'bin']:
        for src in parent.iterdir():
            dst = shim/src.relative_to(prefix)
            if dst == shim/'bin':
                continue
            if parent == prefix/'bin' and src.name in wrappers:
                dst.write_text(f'#!{sys.executable} -I\n{src.name} = {str(src)!r}\n'+wrappers[src.name])
                dst.chmod(0o700)
            else:
                dst.symlink_to(src)
    # An absolute -L path into this attempt can become a permanent RPATH
    # in a precompiled plugin. Lake and its compiler run from the root.
    return dict(os.environ, LEAN_SYSROOT=str(shim.relative_to(root)), LAKE_OVERRIDE_LEAN='1')


def lake_args(root):
    project = layout(root)
    if not project.overrides:
        return []
    # Use the pinned local sources on both ends. Lake must not perform a
    # checkout or invoke a network client when opening a worker snapshot.
    for entry in project.overrides:
        require((root/entry['dir']/entry.get('configFile', 'lakefile.lean')).is_file())
    path = root/'.lake/mochi-packages.json'
    require(path.resolve() == path)
    raw = canonical(dict(schemaVersion=project.version, packages=project.overrides))
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp.write(raw)
    os.replace(tmp.name, path)
    return ['--packages=.lake/mochi-packages.json']


@lru_cache(maxsize=1)
def session_source():
    # SourceFileLoader and zipimporter both read trusted resources from
    # the same location as this driver, including the Dango zipapp.
    return __loader__.get_data(str(Path(__file__).with_name('Session.lean')))


def session_command(root, options):
    """Start once per worker snapshot, after staging its package configs."""
    env = lake_env(root)
    shim = root/env['LEAN_SYSROOT']
    # The pinned Lake launcher on Nix supplies the matching C compiler.
    # Preserve the same choice for the session's native targets.
    cc = shim/'bin/cc'
    if cc.is_symlink():
        env.setdefault('LEAN_CC', str(cc.readlink()))
    script = shim/'Session.lean'
    script.write_bytes(session_source())
    flags = []
    args = iter(options)
    for arg in args:
        if arg in ('-v', '--verbose', '-q', '--quiet'):
            continue
        require(arg.startswith('-K'))
        setting = next(args, '') if arg == '-K' else arg[2:]
        name, _, value = setting.partition('=')
        require(name and not name.startswith('-'))
        flags.append([name, value])
    packages = lake_args(root)
    overrides = packages[0].partition('=')[2] if packages else None
    # Build one native entry point with the pinned compiler. Like LakeMain,
    # this initializes Lake's builtin extensions before elaborating the DSL.
    prefix = (shim/'lib').readlink().parent
    source, exe = shim/'Session.c', shim/'bin/session'
    subprocess.run([prefix/'bin/lean', '-c', source, script], cwd=root, check=True, timeout=120)
    subprocess.run([prefix/'bin/leanc', '-o', exe, source, '-leanshared',
                    '-lLake_shared', '-lleanshared', '-Xlinker', '-rpath',
                    '-Xlinker', prefix/'lib/lean'], cwd=root, check=True, timeout=120)
    env['LAKE_HOME'] = str(prefix)
    return [str(exe), canonical([flags, overrides]).decode()], env


def inputs(root):
    return identity({name: sha((root/name).read_bytes()) for name in layout(root).config_files()})


def toolchain(root):
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=root,
                                         text=True).strip())
    bins = {p: sha((prefix/'bin'/p).read_bytes())
            for p in ('lean', 'lake', 'lake.orig', 'clang', 'leanc', 'cc')
            if (prefix/'bin'/p).is_file()}
    require('lean' in bins and 'lake' in bins)
    bins['compiler_argv'] = identity([LEAN_ARGV, CLANG_ARGV])
    bins['pin'] = sha((root/'lean-toolchain').read_bytes())
    bins['version'] = subprocess.check_output(['lean', '--version'], cwd=root, text=True)
    return identity(bins)


@lru_cache(maxsize=16)
def library_dirs(contents):
    # One package config is consulted for every external source in every
    # closure. Cache only the parse, keyed by the actual config bytes.
    return tuple(lib['srcDir'] for lib in tomllib.loads(contents).get('lean_lib', [])
                 if 'srcDir' in lib and not Path(lib['srcDir']).is_absolute())


def source(root, ws, rel):
    p = (root/rel).resolve()
    require(not Path(rel).is_absolute() and '.mochi' not in p.parts and '.git' not in p.parts)
    if not p.is_relative_to(ws):
        # The CLI includes source libraries from sibling checkouts. Accept
        # only source paths beneath explicitly declared sibling srcDirs.
        require(p.is_relative_to(ws.parent) and p.suffix == '.lean')
        declared = root/rel
        if declared.is_symlink() and declared.parent.resolve().is_relative_to(ws):
            require(not any(part.startswith('.') for part in p.relative_to(ws.parent).parts))
            return sha(p.read_bytes()) if p.is_file() else None
        roots = (Path(os.path.abspath(root/name)) for name in
                 library_dirs((root/'lakefile.toml').read_text()))
        require(any(d != ws.parent and d.is_relative_to(ws.parent)
                    and p.is_relative_to(d) and d.resolve() == d for d in roots))
    return sha(p.read_bytes()) if p.is_file() else None


def prefix_bytes(root):
    return canonical(trace_prefix(root, (root/'lean-toolchain').read_bytes()))[1:-1]


def localize(root, data, prefix):
    if TOOL_MARK in data:
        data = data.replace(TOOL_MARK, prefix_bytes(root))
    return data.replace(MARK, prefix)


def install(root, build, files):
    # Invalidate the Lake commit marker before replacing any member.
    traces = [p for p in files if p.endswith('.trace')]
    for name in files:
        dst = build/name
        require(dst.resolve() == dst and dst.is_relative_to(root))
    for name in traces:
        (build/name).unlink(missing_ok=True)
    for name in sorted(files, key=lambda p: p in traces):
        dst = build/name
        dst.parent.mkdir(parents=True, exist_ok=True)
        data = files[name]
        if name.endswith(('.trace', '.setup.json')):
            data = localize(root, data, canonical(str(root))[1:-1])
        with tempfile.NamedTemporaryFile(dir=dst.parent, delete=False) as tmp:
            tmp.write(data)
        os.replace(tmp.name, dst)


@lru_cache(maxsize=32)
def trace_prefix(root, pin):
    # A worker already resolved the compiler when creating its private tree.
    link = root/'.lake/mochi-toolchain/bin/lake'
    if link.is_symlink():
        return str(link.readlink().parent.parent)
    return subprocess.check_output(['lean', '--print-prefix'], cwd=root, text=True).strip()


def canonical_log(root, raw):
    value = json.loads(raw)
    # Lake logs full compiler commands. Normalise only diagnostic messages.
    # Preserve the inputs, outputs, depHash, warnings and every binary byte.
    for item in value.get('log', []):
        msg = item.get('message', '')
        if isinstance(msg, str) and msg.startswith('.> '):
            prefix = trace_prefix(root, (root/'lean-toolchain').read_bytes())
            msg = msg.replace(str(root/'.lake/mochi-toolchain'), '$LEAN_SYSROOT')
            msg = msg.replace('.lake/mochi-toolchain', '$LEAN_SYSROOT')
            item['message'] = msg.replace(prefix, '$LEAN_SYSROOT')
    data = canonical(value)
    if value.get('plugins') or value.get('dynlibs'):
        # A precompiled library can reference libLake_shared by its full
        # path. The toolchain identity fixes the binary, not its location.
        data = data.replace(prefix_bytes(root)+b'/', TOOL_MARK+b'/')
    return data


def output(root, build, stem):
    files = {}
    for d in ('ir', 'lib/lean'):
        base = build/d/stem
        for p in base.parent.iterdir():
            if p.name.startswith(base.name+'.') and p.is_file():
                require(not p.is_symlink())
                data = p.read_bytes()
                if p.name.endswith(('.trace', '.setup.json')):
                    require(MARK not in data and TOOL_MARK not in data)
                    # Path length changes the line wrapping chosen by Lean's JSON pretty-printer.
                    data = canonical_log(root, data).replace(canonical(str(root))[1:-1], MARK)
                files[p.relative_to(build).as_posix()] = data
    return files


def verify(root, desc, files, direct=None):
    """Compare Lake's observed source and closure to the scheduled action."""
    name = desc['module']
    stem = name.replace('.', '/')
    setup = json.loads(files['ir/'+stem+'.setup.json'])
    require(setup['name'] == name)
    closure = {n for n, _, _ in desc['deps']} - set(desc.get('linkOnly', []))
    visible = set(setup['importArts'])
    # Lake's module system omits private, non-meta transitive imports
    # from the setup. Keep their hashes in the key nevertheless.
    if setup['isModule']:
        require(set(desc['direct'] if direct is None else direct) <= visible <= closure)
    else:
        require(visible == closure)
    trace = json.loads(files['lib/lean/'+stem+'.trace'])
    paths = [label for label, _ in trace['inputs'] if label.endswith('.lean')]
    require(len(paths) == 1 and trace['depHash'])
    src = (root/paths[0].replace(MARK.decode(), str(root))).resolve()
    require(src == (root/desc['source']).resolve())


def plan(store, ws, root, owner, config, context):
    valid = {}
    rows = sorted(store.index(config, owner), key=lambda r: len(r[1]['deps']))
    for key, desc, digest in rows:
        if any(desc.get(k) != v for k, v in context.items()):
            continue
        if desc['module'] in valid:
            continue
        if source(root, ws, desc['source']) != desc['sha256']:
            continue
        if any(valid.get(name) != [k, h] for name, k, h in desc['deps']):
            continue
        valid[desc['module']] = [key, digest]
    reserved = store.reserve([key for key, _ in valid.values()], owner)
    for key in reserved:
        yield store.records[key][0], store.fetch(key, owner, reserved=reserved)


def installed_hashes(root, files):
    # Lake replays the installed files. Check their actual bytes after replay,
    # without recanonicalising each log and recompressing the whole bundle.
    prefix = canonical(str(root))[1:-1]
    return {name: sha(localize(root, data, prefix)
                      if name.endswith(('.trace', '.setup.json')) else data)
            for name, data in files.items()}


def query(root, options, facets):
    """Lake JSON writes one value per requested facet in input order."""
    result = []
    for start in range(0, len(facets), 4096):
        output = subprocess.check_output(['lake', '-q', *options, '-J', 'query',
                                          *facets[start:start+4096]], cwd=root, text=True)
        result.extend(json.loads(line) for line in output.splitlines())
    require(len(result) == len(facets))
    return result


def graph(root, options, targets):
    # Translate only for the evaluated names and defaults. Lake runs the real
    # configuration for queries and build, including non-declarative targets.
    options = lake_args(root) + options
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'targets.toml'
        subprocess.run(['lake', *options, 'translate-config', 'toml', str(path)],
                       cwd=root, check=True)
        meta = tomllib.loads(path.read_text())
    libs = {lib['name'] for lib in meta.get('lean_lib', [])}
    exes = {exe['name']: exe.get('root', exe['name']) for exe in meta.get('lean_exe', [])}
    selected, native = set(), set()
    requested = targets or meta.get('defaultTargets', [])
    roots = [t.split(':', 1)[0] for t in requested if t.split(':', 1)[0] in libs]
    contents = dict(zip(roots, query(root, options, [n+':modules' for n in roots]), strict=True))
    for target in requested:
        name, _, facet = target.partition(':')
        if name in libs:
            names = contents[name]
        elif name in exes:
            names = [exes[name]]
        else:
            names = [name.removeprefix('+').removesuffix('.lean').replace('/', '.')]
        selected.update(names)
        if name in exes or facet in ('static', 'shared', 'o', 'c.o', 'bc.o'):
            native.update(names)
    # A precompiled dependency outside the current library links the
    # whole library. Lean's import closure alone omits some of its objects.
    # Ask Lake for library membership, including glob expansion.
    project = layout(root)
    precompiled = {}
    for directory in project.packages.values():
        config = directory/'lakefile.toml'
        if directory == root:
            cfg = meta
        elif config.is_file():
            cfg = tomllib.loads(config.read_text())
        else:
            continue
        for lib in cfg.get('lean_lib', []):
            if lib.get('precompileModules', cfg.get('precompileModules', False)):
                roots = lib.get('roots', [lib['name']])
                precompiled[lib['name']] = tuple(roots)
    libraries = {}
    runtime = {}
    pending = selected
    info = {}
    while pending:
        names = sorted(pending)
        facets = ['+'+n+':'+f for n in names
                  for f in ['lean', 'transImports', 'imports', 'precompileImports']]
        values = query(root, options, facets)
        imported = set()
        for n, src, deps, direct, linked in zip(names, values[::4], values[1::4],
                                                 values[2::4], values[3::4], strict=True):
            require(isinstance(src, str) and isinstance(deps, list))
            info[n] = [os.path.relpath(root/src, root), sorted(deps), sorted(direct), []]
            imported.update(deps)
            if linked:
                native.update(linked)
                # A sparse checkout need not contain unrelated libraries.
                for lib, roots in precompiled.items():
                    if not any(m == r or m.startswith(r+'.') for r in roots for m in linked):
                        continue
                    if lib not in libraries:
                        libraries[lib] = set(query(root, options, [lib+':modules'])[0])
                    members = libraries[lib]
                    if n not in members and members.intersection(linked):
                        runtime.setdefault(n, set()).update(members)
                        imported.update(members)
                        native.update(members)
        pending = imported - info.keys()
    for n, members in runtime.items():
        # Every member and every import it brings must travel to a worker.
        extra = members.copy()
        pending = members.copy()
        while pending:
            m = pending.pop()
            added = (set(info[m][1]) | runtime.get(m, set())) - extra
            extra.update(added)
            pending.update(added)
        require(n not in extra)
        imports = set(info[n][1])
        info[n][3] = sorted(extra - imports)
        info[n][1] = sorted(imports | extra)
    for n in list(native):
        native.update(info[n][1])
    return info, native


def graph_inputs(root, ws, project):
    # Inclusion in a library can change when a file is added. Key the graph
    # memo on the source inventory too, not just files in the last closure.
    directories = {ws, *(root/rel for rel in project.projections)}
    directories.update(p for p in project.packages.values()
                       if p != root and not p.is_relative_to(root/'.lake/mochi-deps'))
    config = root/'lakefile.toml'
    if config.is_file():
        for name in library_dirs(config.read_text()):
            src = (root/name).resolve()
            if not src.is_relative_to(ws):
                require(src != ws.parent and src.is_relative_to(ws.parent))
                directories.add(src)
    files = {}
    for directory in directories:
        for parent, dirs, names in os.walk(directory):
            dirs[:] = [d for d in dirs if not d.startswith('.')]
            if any((Path(parent)/d).is_symlink() for d in dirs):
                # os.walk skips linked subtrees. Ask Lake again when our
                # inventory cannot witness the entire source tree.
                return None
            for name in names:
                if name.endswith('.lean'):
                    path = Path(parent)/name
                    if path.is_symlink() and not path.resolve().is_relative_to(ws):
                        files[str(path)] = source(root, ws, os.path.relpath(path, root))
                    else:
                        files[str(path)] = sha(path.read_bytes())
    return identity(files)


def plan_graph(root, ws, project, targets, context):
    inventory_key = graph_inputs(root, ws, project)
    if inventory_key is None:
        return graph(root, context['options'], targets)
    key = identity([3, context, targets, inventory_key])
    memo = root/'.lake/mochi-graph'
    require(memo.resolve() == memo)
    if memo.is_file():
        check, _, data = memo.read_bytes().partition(b'\n')
        if check == sha(key.encode()+data).encode():
            return json.loads(data)
    info, native = graph(root, context['options'], targets)
    data = canonical([info, sorted(native)])
    with tempfile.NamedTemporaryFile(dir=memo.parent, delete=False) as tmp:
        tmp.write(sha(key.encode()+data).encode()+b'\n'+data)
    os.replace(tmp.name, memo)
    return info, native


def inventory(out, module, cache):
    # Index each directory once. A stale .olean.private can affect imports
    # even if every member of the current bundle is present and correct.
    stem = module.replace('.', '/')
    paths = set()
    for directory in ('lib/lean', 'ir'):
        base = out/directory/stem
        parent = base.parent
        if parent not in cache:
            require(parent.resolve() == parent)
            groups = {}
            if parent.is_dir():
                relative = str(parent.relative_to(out))
                for name in os.listdir(parent):
                    prefix, dot, _ = name.partition('.')
                    if dot:
                        groups.setdefault(prefix, set()).add(relative+'/'+name)
            cache[parent] = groups
        paths.update(cache[parent].get(base.name, ()))
    return paths


def resident(out, manifest, root):
    """The workspace is another byte layer under the pinned manifest."""
    hashes = {}
    prefix = canonical(str(root))[1:-1]
    for path, (size, expected) in manifest.items():
        p = out/path
        if not p.is_file() or p.is_symlink():
            return None
        raw = p.read_bytes()
        digest = sha(raw)
        if path.endswith(('.trace', '.setup.json')):
            data = raw.replace(prefix, MARK)
            if len(data) != size or sha(data) != expected:
                if not path.endswith('.setup.json') or not (root/'lean-toolchain').is_file():
                    return None
                data = data.replace(prefix_bytes(root)+b'/', TOOL_MARK+b'/')
                if len(data) != size or sha(data) != expected:
                    return None
        elif len(raw) != size or digest != expected:
            return None
        hashes[path] = digest
    return hashes


def build_package(root, targets, options, store, owner, schedule):
    ws = workspace(root)
    lake = root/'.lake'
    lake.mkdir(exist_ok=True)
    require(lake.resolve() == lake)
    with (lake/'mochi.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        project = layout(root)
        project.project(ws)
        project = layout(root)
        before = inputs(root)
        had_manifest = (root/'lake-manifest.json').exists()
        ctx = dict(v=SCHEMA, toolchain=toolchain(root), platform=platform.system()+'-'+platform.machine(),
                   options=options, config=before, env={k: os.getenv(k) for k in ENV})
        info, native = plan_graph(root, ws, project, targets, ctx)
        config = inputs(root)
        require(not had_manifest or before == config)
        ctx['config'] = config
        index = store.digests(config, owner)
        actions = []
        for name in sorted(info, key=lambda n: len(info[n][1])):
            require(name and '/' not in name and '\\' not in name and all(name.split('.')))
            rel, imports, direct, link_only = info[name]
            digest = source(root, ws, rel)
            require(digest is not None)
            facet = 'o' if name in native else 'leanArts'
            actions.append(dict(id=rel, deps=[info[n][0] for n in imports],
                                target='+'+name+':'+facet, root=str(root),
                                module=name, facet=facet, sha256=digest, **ctx))
        def describe(action, outputs):
            name = action['module']
            rel, imports, direct, link_only = info[name]
            deps = [[n, *outputs[n]] for n in imports]
            desc = dict(ctx, module=name, source=rel, sha256=action['sha256'],
                        deps=deps, facet=action['facet'])
            if link_only:
                desc['linkOnly'] = link_only
            if project.overrides:
                desc['direct'] = direct
            package = project.owner(rel)
            if package != '.':
                desc['package'] = package
            return desc

        # A pin protects precisely the dependency-closed candidate set for
        # this request. Discovery never substitutes for checking the bytes.
        possible = {}
        for a in actions:
            if all(d in possible for d in info[a['module']][1]):
                desc = describe(a, possible)
                key = identity(desc)
                if key in index:
                    possible[a['module']] = [key, index[key]]
                    store.records[key] = desc, index[key]
        reserved = store.reserve([key for key, _ in possible.values()], owner)
        # GC may have removed an import between discovery and reservation.
        # Admit only the dependency-closed subset. Never use an old parent's
        # bytes while a dependency is being rebuilt under a new digest.
        for name, (key, _) in list(possible.items()):
            if key not in reserved or any(d not in possible for d in info[name][1]):
                del possible[name]
                reserved.pop(key, None)
        keys = {}
        expected = {}
        directories = {}
        for key, manifest in store.manifests(reserved):
            desc, digest = store.records[key]
            out = project.build(desc)
            if inventory(out, desc['module'], directories) != manifest.keys():
                continue
            hashes = resident(out, manifest, root)
            if hashes is not None:
                expected[desc['module']] = out, hashes
        hits = set()
        mutex = threading.Lock()

        def execute(action, worker):
            name = action['module']
            start = time.monotonic()
            if name in possible:
                key = possible[name][0]
                desc = store.records[key][0]
            else:
                with mutex:
                    desc = describe(action, keys)
                key = identity(desc)
            action.update(descriptor=desc, key=key, store=store)
            if name in expected:
                with mutex:
                    hits.add(name)
                    keys[name] = possible[name]
                action['coordinator'] = dict(hit=True, lookup=time.monotonic()-start, dispatch=0,
                                             verify=0, publish=0)
                return
            out = project.build(desc)
            files = store.fetch(key, owner, reserved=reserved) if key in reserved else None
            after_read = time.monotonic()
            hit = files is not None
            if not hit:
                worker.build(str(root), [action['target']], options)
            built = time.monotonic()
            if hit:
                verify(root, desc, files, info[name][2])
                install(root, out, files)
            else:
                files = output(root, out, name.replace('.', '/'))
                require(source(root, ws, action['id']) == desc['sha256'])
                verify(root, desc, files, info[name][2])
            hashes = installed_hashes(root, files)
            verified = time.monotonic()
            if not hit:
                require(store.publish(desc, files, owner) == key)
            action['coordinator'] = dict(hit=hit, lookup=after_read-start, dispatch=built-after_read,
                                         verify=verified-built, publish=time.monotonic()-verified)
            with mutex:
                if hit:
                    hits.add(name)
                keys[name] = [key, store.records[key][1]]
                expected[name] = out, hashes

        def members(base):
            return (p for p in base.parent.iterdir() if p.name.startswith(base.name+'.'))

        # Quarantine only modules without an exact match. Unrelated targets
        # remain untouched, and an interrupted build restores old members.
        with tempfile.TemporaryDirectory(dir=lake) as scratch:
            saved = {}
            changed = set()
            try:
                for a in actions:
                    name = a['module']
                    if name in expected:
                        continue
                    out = project.build({'package': project.owner(a['id'])})
                    stem = name.replace('.', '/')
                    for directory in ('lib/lean', 'ir'):
                        base = out/directory/stem
                        require(base.resolve() == base)
                        base.parent.mkdir(parents=True, exist_ok=True)
                        for old in members(base):
                            require(old.is_file() and not old.is_symlink())
                            backup = Path(scratch)/str(len(saved))
                            old.rename(backup)
                            saved[old] = backup
                        changed.add(base)
                schedule(actions, execute)
                require(len(keys) == len(actions))
                require(config == inputs(root) and all(
                    source(root, ws, a['id']) == a['sha256'] for a in actions))
                subprocess.run(['lake', '--rehash', *lake_args(root), *options, 'build', *targets],
                               cwd=root, env=lake_env(root, Path(scratch)), check=True)
                directories.clear()
                for module, (out, hashes) in expected.items():
                    require(inventory(out, module, directories) == hashes.keys())
                    for path, digest in hashes.items():
                        require(not (out/path).is_symlink())
                        data = (out/path).read_bytes()
                        if sha(data) != digest:
                            require(path.endswith(('.trace', '.setup.json')) and
                                    sha(localize(root, canonical_log(root, data), canonical(str(root))[1:-1])) == digest)
                store.release(owner, keep=[key for key, _ in keys.values()])
                print(f'mochi build: {len(hits)} restored, {len(keys)} modules', file=sys.stderr)
            except BaseException:
                for base in changed:
                    for path in members(base):
                        if path.is_file() and not path.is_symlink():
                            path.unlink()
                for path, backup in saved.items():
                    backup.rename(path)
                raise
        return actions


def main(argv):
    root = Path.cwd().resolve()
    cfg = json.loads(Path(os.environ['MOCHI_BUILD_PROFILE']).read_text())
    store = Store(cfg['url'], Path(cfg['token']).read_text().strip(),
                  Layer(cfg['cache'], cfg['budget']))
    ws = (root/argv[1]).resolve() if argv[0] in ('release', 'prefetch') else workspace(root)
    owner = identity([socket.gethostname(), str(ws)])
    def package_owner(package):
        return owner + identity(str(package.relative_to(ws)))
    if argv[0] == 'release':
        store.release(owner)
    elif argv[0] == 'prefetch':
        # Never execute a newly checked out Lake configuration during checkout.
        for pin in ws.rglob('lean-toolchain'):
            if '.lake' in pin.parts or '.mochi' in pin.parts or not pin.is_file():
                continue
            for _ in plan(store, ws, pin.parent, package_owner(pin.parent), inputs(pin.parent),
                          {'v': SCHEMA, 'platform': platform.system()+'-'+platform.machine()}):
                pass
    else:
        import scheduler
        opts, targets = [], []
        args = iter(argv[1:])
        for arg in args:
            if arg == '-K':
                setting = next(args, None)
                require(setting and not setting.startswith('-'))
                opts.extend([arg, setting])
            elif arg.startswith('-K') or arg in ('-v', '--verbose', '-q', '--quiet'):
                opts.append(arg)
            else:
                require(not arg.startswith('-'))
                targets.append(arg)
        build_package(root, targets, opts, store, package_owner(root), scheduler.run)


if __name__ == '__main__':
    try:
        main(sys.argv[1:])
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as e:
        sys.exit(f'mochi build: {e}')
