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
from pathlib import Path

from store import Layer, Store, canonical, encode, identity, sha, require

CONFIG = ['lakefile.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json']
ENV = ['LEAN_CC', 'LEAN_CFLAGS', 'LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT',
       'LAKE_EXTRA_ARGS', 'CC', 'CFLAGS', 'CXXFLAGS', 'LDFLAGS']
MARK = b'@MOCHI_PACKAGE_ROOT@'


def workspace(path):
    for p in (path, *path.parents):
        if (p/'.mochi/base').is_file():
            return p
    raise ValueError('run mochi build inside a Mochi workspace')


def inputs(root):
    files = [root/p for p in CONFIG]
    if (root/'c').is_dir():
        files.extend(sorted((root/'c').rglob('*')))
    return identity({str(p.relative_to(root)): sha(p.read_bytes())
                     for p in files if p.is_file()})


def toolchain(root):
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=root,
                                         text=True).strip())
    bins = {p: sha((prefix/'bin'/p).read_bytes())
            for p in ('lean', 'lake', 'lake.orig', 'clang', 'leanc')
            if (prefix/'bin'/p).is_file()}
    require('lean' in bins and 'lake' in bins)
    bins['pin'] = sha((root/'lean-toolchain').read_bytes())
    bins['version'] = subprocess.check_output(['lean', '--version'], cwd=root, text=True)
    return identity(bins)


def source(root, ws, rel):
    p = (root/rel).resolve()
    require(p.is_relative_to(ws) and '.mochi' not in p.relative_to(ws).parts)
    return sha(p.read_bytes()) if p.is_file() else None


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
            data = data.replace(MARK, canonical(str(root))[1:-1])
        with tempfile.NamedTemporaryFile(dir=dst.parent, delete=False) as tmp:
            tmp.write(data)
        os.replace(tmp.name, dst)


def output(root, build, stem):
    files = {}
    for d in ('ir', 'lib/lean'):
        base = build/d/stem
        for p in base.parent.iterdir():
            if p.is_file() and p.name.startswith(base.name+'.'):
                require(not p.is_symlink())
                data = p.read_bytes()
                if p.name.endswith(('.trace', '.setup.json')):
                    require(MARK not in data)
                    # Path length changes the line wrapping chosen by Lean's JSON pretty-printer.
                    data = canonical(json.loads(data)).replace(canonical(str(root))[1:-1], MARK)
                files[p.relative_to(build).as_posix()] = data
    return files


def verify(root, desc, files):
    """Compare Lake's observed source and closure to the scheduled action."""
    name = desc['module']
    stem = name.replace('.', '/')
    setup = json.loads(files['ir/'+stem+'.setup.json'])
    require(setup['name'] == name)
    require(sorted(setup['importArts']) == [n for n, _, _ in desc['deps']])
    trace = json.loads(files['lib/lean/'+stem+'.trace'])
    paths = [label for label, _ in trace['inputs'] if label.endswith('.lean')]
    require(len(paths) == 1 and trace['depHash'])
    src = (root/paths[0].replace(MARK.decode(), str(root))).resolve()
    require(os.path.relpath(src, root) == desc['source'])


def plan(store, ws, root, owner, config, context):
    valid = {}
    for key, desc, digest in sorted(store.index(config, owner),
                                    key=lambda r: len(r[1]['deps'])):
        if any(desc.get(k) != v for k, v in context.items()):
            continue
        if desc['module'] in valid:
            continue
        if source(root, ws, desc['source']) != desc['sha256']:
            continue
        if any(valid.get(name) != [k, h] for name, k, h in desc['deps']):
            continue
        files = store.fetch(key, owner)
        if files is None:
            continue
        valid[desc['module']] = [key, digest]
        yield desc, files


def query(root, options, facets):
    """Lake JSON writes one value per requested facet in input order."""
    result = []
    for start in range(0, len(facets), 512):
        output = subprocess.check_output(['lake', '-q', *options, '-J', 'query',
                                          *facets[start:start+512]], cwd=root, text=True)
        result.extend(json.loads(line) for line in output.splitlines())
    require(len(result) == len(facets))
    return result


def graph(root, options, targets):
    # Translate only for the evaluated names and defaults. Lake runs the real
    # configuration for queries and build, including non-declarative targets.
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'targets.toml'
        subprocess.run(['lake', *options, 'translate-config', 'toml', str(path)],
                       cwd=root, check=True)
        meta = tomllib.loads(path.read_text())
    libs = {lib['name'] for lib in meta.get('lean_lib', [])}
    exes = {exe['name']: exe.get('root', exe['name']) for exe in meta.get('lean_exe', [])}
    selected, native = set(), set()
    for target in targets or meta.get('defaultTargets', []):
        name, _, facet = target.partition(':')
        if name in libs:
            names, = query(root, options, [name+':modules'])
        elif name in exes:
            names = [exes[name]]
        else:
            names = [name.removeprefix('+').removesuffix('.lean').replace('/', '.')]
        selected.update(names)
        if name in exes or facet in ('static', 'shared', 'o', 'c.o', 'bc.o'):
            native.update(names)
    pending = selected
    info = {}
    while pending:
        names = sorted(pending)
        facets = ['+'+n+':'+f for n in names for f in ['lean', 'transImports']]
        values = query(root, options, facets)
        imported = set()
        for n, src, deps in zip(names, values[::2], values[1::2], strict=True):
            require(isinstance(src, str) and isinstance(deps, list))
            info[n] = (os.path.relpath((root/src).resolve(), root), sorted(deps))
            imported.update(deps)
        pending = imported - info.keys()
    for n in list(native):
        native.update(info[n][1])
    return info, native


def build_package(root, targets, options, store, owner, schedule):
    ws = workspace(root)
    lake = root/'.lake'
    lake.mkdir(exist_ok=True)
    require(lake.resolve() == lake)
    with (lake/'mochi.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        out = lake/'build'
        require(out.resolve() == out)
        before = inputs(root)
        had_manifest = (root/'lake-manifest.json').exists()
        info, native = graph(root, options, targets)
        config = inputs(root)
        require(not had_manifest or before == config)
        ctx = dict(v=1, toolchain=toolchain(root), platform=platform.system()+'-'+platform.machine(),
                   options=options, config=config, env={k: os.getenv(k) for k in ENV})
        store.index(config, owner)
        actions = []
        for name in sorted(info, key=lambda n: len(info[n][1])):
            rel, imports = info[name]
            digest = source(root, ws, rel)
            require(digest is not None)
            facet = 'o' if name in native else 'leanArts'
            actions.append(dict(id=rel, deps=[info[n][0] for n in imports],
                                target='+'+name+':'+facet, root=str(root),
                                module=name, facet=facet, sha256=digest, **ctx))
        keys = {}
        hits = set()
        mutex = threading.Lock()

        def execute(action, worker):
            name = action['module']
            rel, imports = info[name]
            with mutex:
                deps = [[n, *keys[n]] for n in imports]
            desc = dict(ctx, module=name, source=rel, sha256=action['sha256'],
                        deps=deps, facet=action['facet'])
            key = identity(desc)
            action.update(descriptor=desc, key=key, store=store)
            files = store.fetch(key, owner) if key in store.records else None
            if files is None:
                worker.build(str(root), [action['target']], options)
                files = output(root, out, name.replace('.', '/'))
                require(inputs(root) == config and source(root, ws, rel) == desc['sha256'])
                verify(root, desc, files)
                require(store.publish(desc, files, owner) == key)
            else:
                verify(root, desc, files)
                install(root, out, files)
                with mutex:
                    hits.add(name)
            with mutex:
                keys[name] = [key, store.records[key][1]]

        # An unrelated, stale workspace trace must never certify a new key.
        with tempfile.TemporaryDirectory(dir=lake) as scratch:
            backup = Path(scratch)/'previous'
            if out.exists():
                out.rename(backup)
            out.mkdir()
            try:
                schedule(actions, execute)
                require(len(keys) == len(actions))
                require(config == inputs(root) and all(
                    source(root, ws, a['id']) == a['sha256'] for a in actions))
                # Lake remains responsible for final link targets and trace replay.
                subprocess.run(['lake', '--rehash', *options, 'build', *targets],
                               cwd=root, check=True)
                stems = {p.relative_to(out/'ir').as_posix().removesuffix('.setup.json')
                         for p in (out/'ir').rglob('*.setup.json')}
                require(stems == {n.replace('.', '/') for n in keys})
                for name, (_, digest) in keys.items():
                    require(sha(encode(output(root, out, name.replace('.', '/')))) == digest)
                # Preserve other targets from prior invocations. They were never
                # consulted for this build or used to certify new records.
                if backup.exists():
                    for old in backup.rglob('*'):
                        dest = out/old.relative_to(backup)
                        if old.is_file() and not old.is_symlink() and not dest.exists():
                            require(dest.resolve() == dest)
                            dest.parent.mkdir(parents=True, exist_ok=True)
                            os.link(old, dest)
                store.release(owner, keep=[key for key, _ in keys.values()])
                print(f'mochi build: {len(hits)} restored, {len(keys)} modules', file=sys.stderr)
            except BaseException:
                out.rename(Path(scratch)/'failed')
                if backup.exists():
                    backup.rename(out)
                raise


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
                          {'v': 1, 'platform': platform.system()+'-'+platform.machine()}):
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
