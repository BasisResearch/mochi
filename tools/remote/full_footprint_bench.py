#!/usr/bin/env python3
"""Serial, same-binary loaded/on-disk Cove comparison of every request family.

Copies only objects/log from an immutable fixture. Run each arm with --out NEW;
use --compare LOADED for exact stdout, body, final store and workspace checks.
All requests target the new loopback daemon. Never changes the fixture/default.
"""
import argparse
import fcntl
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import signal
import socket
import subprocess
import threading
import time
from urllib.parse import quote


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def proc_memory(pid, pss=False):
    fields = {}
    try:
        for line in Path(f'/proc/{pid}/status').read_text().splitlines():
            if line.startswith(('VmRSS:', 'VmHWM:')):
                k, v, *_ = line.split()
                fields[k[:-1]] = int(v)
        if pss:
            for line in Path(f'/proc/{pid}/smaps_rollup').read_text().splitlines():
                if line.startswith('Pss:'):
                    fields['Pss'] = int(line.split()[1])
    except (OSError, ProcessLookupError):
        pass
    return fields


class Sampler:
    def __init__(self, proc, out):
        self.proc, self.out = proc, out
        self.stop = threading.Event()
        self.lock = threading.Lock()
        self.whole, self.phase = {}, {}
        self.thread = threading.Thread(target=self.run, daemon=True)
        self.thread.start()

    def reset(self):
        with self.lock:
            self.phase = {}

    def measure(self):
        ids, todo = {self.proc.pid}, [self.proc.pid]
        for pid in todo:
            try:
                for task in Path(f'/proc/{pid}/task').iterdir():
                    for raw in (task / 'children').read_text().split():
                        child = int(raw)
                        if child not in ids:
                            ids.add(child)
                            todo.append(child)
            except OSError:
                pass
        total, pss_total, row = 0, 0, {}
        for pid in ids:
            mem = proc_memory(pid, pss=True)
            total += mem.get('VmRSS', 0)
            pss_total += mem.get('Pss', 0)
            role = 'parent' if pid == self.proc.pid else 'child'
            for name in ['VmRSS', 'VmHWM', 'Pss']:
                key = role + '_' + name + '_kB'
                row[key] = max(row.get(key, 0), mem.get(name, 0))
        row.update(aggregate_RSS_kB=total, aggregate_PSS_kB=pss_total)
        with self.lock:
            for target in [self.whole, self.phase]:
                for key, value in row.items():
                    target[key] = max(target.get(key, 0), value)

    def run(self):
        while not self.stop.is_set():
            self.measure()
            with self.lock:
                write_json(self.out / 'memory.json', self.whole)
            if (self.out / 'STOP').exists():
                try:
                    os.killpg(self.proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
            self.stop.wait(.2)

    def current(self):
        self.measure()
        with self.lock:
            return dict(self.phase)


def split_url(data):
    value, shift, pos = 0, 0, 0
    while True:
        c = data[pos]
        pos += 1
        value |= (c & 127) << shift
        if c < 128:
            break
        shift += 7
    return data[pos:pos + value].decode(), data[pos + value:]


def equal_files(a, b):
    if not a.is_file() or not b.is_file():
        return False
    with a.open('rb') as x, b.open('rb') as y:
        while True:
            aa, bb = x.read(1024 * 1024), y.read(1024 * 1024)
            if aa != bb:
                return False
            if not aa:
                return True


def cap_refusal(row, stdout, stderr):
    """An exit-1 resource refusal is not the expected unknown-obligation error."""
    if row.get('exit') != 1 and row.get('http_status') != 503:
        return None
    data = stdout + b'\n' + stderr
    for marker in (b"exceeded the server's memory cap", b"exceeded the server's time cap",
                   b'the read exceeded its', b'the read took too long'):
        if marker in data:
            return marker.decode()
    return None


def reference_geometry(reference, report):
    """Keep timed failures; use the matching fixture's inode only as test input."""
    prior = json.loads((reference / 'report.json').read_text())
    for field in ('head', 'fixture', 'binaries', 'edit'):
        if prior[field] != report[field]:
            raise ValueError('geometry reference differs in ' + field)
    row = next(x for x in prior['requests'] if x['label'] == 'forge-files')
    if not row['expected_result']:
        raise ValueError('geometry reference has no successful files reply')
    reply = json.loads((reference / row['out']).read_bytes())
    if not any('/'.join(f['path']) == report['edit'] for f in reply['files']):
        raise ValueError('geometry reference lacks the unchanged file identity')
    return reply


def compare(reference, out, result_name='differential.json'):
    a = json.loads((reference / 'report.json').read_text())
    b = json.loads((out / 'report.json').read_text())
    checks, bad, metadata = 0, [], []

    def check(label, passed):
        nonlocal checks
        checks += 1
        if not passed:
            bad.append(label)

    check('binary hashes', a['binaries'] == b['binaries'])
    check('request count', len(a['requests']) == len(b['requests']))
    for x, y in zip(a['requests'], b['requests']):
        label = x['label']
        check(label + '/shape', (x['label'], x['kind']) == (y['label'], y['kind']))
        check(label + '/result', (x.get('exit'), x.get('http_status'), x.get('error')) ==
              (y.get('exit'), y.get('http_status'), y.get('error')))
        for suffix in ['out', 'err']:
            check(label + '/' + suffix,
                  equal_files(reference / x[suffix], out / y[suffix]))
    def workspace_files(root):
        return {str(p.relative_to(root)): p for p in root.rglob('*') if p.is_file()}
    aa = workspace_files(reference / 'client/ws')
    bb = workspace_files(out / 'client/ws')
    for name in sorted(aa.keys() | bb.keys()):
        if name.endswith('/.mochi/remote'):
            check(name, name in aa and name in bb and aa[name].read_text().strip() == a['url']
                  and bb[name].read_text().strip() == b['url'])
        elif name.endswith(('/.mochi/status-basis', '/.mochi/status-tip')):
            if name not in aa or name not in bb:
                check(name, False)
                continue
            ua, va = split_url(aa[name].read_bytes())
            ub, vb = split_url(bb[name].read_bytes())
            check(name + '/endpoint', ua == a['url'] and ub == b['url'])
            check(name + '/every-other-byte', va == vb)
            metadata.append(dict(file=name, canonical_bytes=len(va)))
        else:
            check(name, name in aa and name in bb and equal_files(aa[name], bb[name]))
    for name in ['objects', 'log']:
        check('store/' + name, equal_files(reference / 'store/.mochi' / name,
                                          out / 'store/.mochi' / name))
    result = dict(checks=checks, mismatches=len(bad), differences=bad,
                  metadata_rule='Only decode/validate loopback URL; compare every remaining byte.',
                  metadata=metadata)
    write_json(out / result_name, result)
    print(f'checks {checks} mismatches {len(bad)}', flush=True)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin', type=Path, required=True)
    ap.add_argument('--fixture', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--mode', choices=['loaded', 'footprint'], required=True)
    ap.add_argument('--legacy-client', type=Path)
    ap.add_argument('--flags-cache', type=Path,
                    help='optional checked loaded boot cache; never changes objects/log')
    ap.add_argument('--compare', type=Path)
    ap.add_argument('--head', required=True)
    args = ap.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    with open('/tmp/mochi-footcheck.lock', 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        bins = out / 'bin'
        bins.mkdir()
        for name in ['mochi', 'mochid']:
            shutil.copy2(args.bin.resolve() / name, bins / name)
        if args.legacy_client:
            shutil.copy2(args.legacy_client.resolve(), bins / 'mochi-legacy')
        store, client = out / 'store', out / 'client'
        (store / '.mochi').mkdir(parents=True)
        client.mkdir()
        for name in ['objects', 'log']:
            # New writable copy; completed fixtures may have hardlinked files.
            subprocess.run(['cp', '--reflink=auto', str(args.fixture.resolve() / '.mochi' / name),
                            str(store / '.mochi' / name)], check=True)
        if args.flags_cache:
            shutil.copy2(args.flags_cache.resolve(), store / '.mochi-flags')
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            port = s.getsockname()[1]
        url = f'http://127.0.0.1:{port}'
        env = dict(os.environ)
        for key in ['MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_LEANFACTS', 'MOCHID_FOOTPRINT']:
            env.pop(key, None)
        env.update(MOCHI_TYPED_RESOLVE='0', MOCHI_DISK_FLOOR='1G')
        flag = '--no-mapped' if args.mode == 'loaded' else '--footprint'
        serve = [str(bins / 'mochid'), 'serve', '--hot', '--plan-pool', '1',
                 '--port', str(port), flag]
        report = dict(head=args.head, mode=args.mode, url=url, serve_args=serve[1:],
                      fixture=str(args.fixture.resolve()),
                      flags_cache=str(args.flags_cache.resolve()) if args.flags_cache else None,
                      binaries={p.name: sha(p) for p in bins.iterdir()}, requests=[], passed=False)
        write_json(out / 'report.json', report)
        with (out / 'daemon.log').open('w') as log:
            start = time.monotonic()
            proc = subprocess.Popen(serve, cwd=store, env=env, stdout=log, stderr=log,
                                    start_new_session=True)
            sampler = Sampler(proc, out)

            def request(label, kind, command=None, target=None, body=None, expected=0,
                        legacy=False):
                index = len(report['requests'])
                op, ep = f'{index:02d}-{label}.out', f'{index:02d}-{label}.err'
                row = dict(label=label, kind=kind, out=op, err=ep,
                           client='legacy-f782' if legacy else 'current',
                           expected=expected if command is not None else expected or 200)
                sampler.reset()
                timer = time.monotonic()
                try:
                    if command is not None:
                        row['args'] = command
                        exe = bins / ('mochi-legacy' if legacy else 'mochi')
                        with (out / op).open('wb') as stdout, (out / ep).open('wb') as stderr:
                            r = subprocess.run([str(exe), *command, '--remote', url],
                                               cwd=client, env=env, stdout=stdout, stderr=stderr,
                                               timeout=1800)
                        row['exit'] = r.returncode
                        row['expected'] = expected
                        row['expected_result'] = r.returncode == expected
                    else:
                        row['target'] = target
                        conn = http.client.HTTPConnection('127.0.0.1', port, timeout=1800)
                        try:
                            conn.request('POST' if body is not None else 'GET', target, body=body)
                            r = conn.getresponse()
                            row['http_status'] = r.status
                            row['expected'] = expected or 200
                            row['expected_result'] = r.status == row['expected']
                            with (out / op).open('wb') as f:
                                while chunk := r.read(1024 * 1024):
                                    f.write(chunk)
                            (out / ep).write_bytes(b'')
                        finally:
                            conn.close()
                except Exception as exc:
                    row['error'] = type(exc).__name__ + ': ' + str(exc)
                    row['expected_result'] = False
                    for path in [out / op, out / ep]:
                        if not path.exists():
                            path.write_bytes(b'')
                row['seconds'] = round(time.monotonic() - timer, 3)
                row['memory_kB'] = sampler.current()
                row['output_bytes'] = (out / op).stat().st_size
                row['status_matches'] = row['expected_result']
                cap = cap_refusal(row, (out / op).read_bytes() if row.get('exit') == 1 else b'',
                                  (out / ep).read_bytes())
                if row.get('http_status') == 503:
                    cap = cap_refusal(row, (out / op).read_bytes(), b'')
                if cap is not None:
                    row['cap_refusal'] = cap
                    row['expected_result'] = False
                report['requests'].append(row)
                write_json(out / 'report.json', report)
                print(json.dumps(row), flush=True)
                return row

            def cli(label, cmd, kind, expected=0, legacy=False):
                row = request(label, kind, command=cmd, expected=expected, legacy=legacy)
                if not row['expected_result']:
                    raise AssertionError(f'{label} did not complete as expected: {row}')
                return (out / row['out']).read_bytes()

            try:
                for _ in range(12000):
                    if proc.poll() is not None:
                        raise RuntimeError('daemon exited before ready')
                    if 'ready on' in (out / 'daemon.log').read_text():
                        break
                    time.sleep(.2)
                else:
                    raise RuntimeError('boot timed out at 2400 seconds')
                assert ('(footprint;' in (out / 'daemon.log').read_text()) == (args.mode == 'footprint')
                report['boot_seconds'] = round(time.monotonic() - start, 3)
                report['boot_memory_kB'] = sampler.current()
                print(json.dumps({'boot_seconds': report['boot_seconds'],
                                  'boot_memory_kB': report['boot_memory_kB']}), flush=True)
                request('api', 'http:usage', target='/api')
                cli('workspace-new', ['workspace', 'new', 'bench', '--base', 'head'], 'agent:wsNew')
                for legacy in ([True, False] if args.legacy_client else [False]):
                    request('status-before-' + ('legacy' if legacy else 'compact'),
                            'agent:status', command=['workspace', 'status', 'bench'], legacy=legacy)
                workspace = client / 'ws/bench'
                edit = next((p for p in sorted(workspace.rglob('README*')) if p.is_file()), None)
                if edit is None:
                    edit = next(p for p in sorted(workspace.rglob('*')) if p.is_file()
                                and '.mochi' not in p.relative_to(workspace).parts)
                path = str(edit.relative_to(workspace))
                original = edit.read_bytes()
                report['edit'] = path
                cli('workspace-stale', ['workspace', 'new', 'stale', '--base', 'head'], 'agent:wsNew')
                (client / 'ws/stale/c27-local.txt').write_text('preserve this local addition\n')
                for n in [1, 2]:
                    with edit.open('ab') as f:
                        f.write(f'\nC27 full request comparison landing {n}.\n'.encode())
                    cli(f'land-{n}', ['land', '--agent', 'c27-full-bench',
                                     '--intent', f'Cove comparison {n}', 'bench'], 'agent:land',
                        legacy=n == 2 and args.legacy_client is not None)
                    for legacy in ([True, False] if args.legacy_client else [False]):
                        request(f'status-after-{n}-' + ('legacy' if legacy else 'compact'),
                                'agent:status', command=['workspace', 'status', 'bench'], legacy=legacy)
                for name, legacy in [('after', False), ('after-legacy', bool(args.legacy_client))]:
                    cli('workspace-' + name, ['workspace', 'new', name, '--base', 'head'],
                        'agent:wsNew', legacy=legacy)
                cli('refresh-local', ['refresh', 'stale', '--json'], 'agent:refresh')
                assert (client / 'ws/stale/c27-local.txt').read_text() == 'preserve this local addition\n'
                assert (client / 'ws/stale' / path).read_bytes() == edit.read_bytes()
                request('conflicts-clean', 'agent:conflicts', command=['conflicts', '--json'])
                request('obligations', 'agent:obligations', command=['obligations', '--json'])
                # Cove contains no Lean obligation to claim: these are refusal rows.
                for op in ['claim', 'release']:
                    request(op + '-unknown', 'agent:' + op,
                            command=[op, 'c27-nonexistent', '--workspace', 'bench', '--json'], expected=1)
                request('search-blame', 'search', command=['search', 'blame', path])
                quoted = quote(path, safe='/')
                queries = [('changes', 'changes'), ('files', 'files'), ('conflicts', 'conflicts'),
                           ('blame', 'blame/' + quoted), ('bundle', 'bundle'), ('tree', 'tree'),
                           ('history', 'history/' + quoted), ('change', 'change/1'),
                           ('search', 'search/C27'), ('histories', 'histories'),
                           ('raw', 'raw/' + quoted), ('raws', 'raws')]
                files_reply = None
                for name, query in queries:
                    row = request('forge-' + name, 'forge:' + name, target='/api/forge/' + query)
                    if name == 'files' and row['expected_result']:
                        files_reply = json.loads((out / row['out']).read_bytes())
                if files_reply is None and args.compare:
                    files_reply = reference_geometry(args.compare.resolve(), report)
                    report['geometry_source'] = 'checked matching loaded fixture; timed forge-files failure retained'
                for label, cmd in [('log', ['log', '-n', '4']), ('show-change', ['show', '1']),
                                   ('show-file', ['show', path])]:
                    request('cli-' + label, 'http:cli-' + label, command=cmd)
                # Same-file line conflict, followed by a real explicit resolution.
                # Avoid a same-path new-file/tree conflict: the WAL tree guard refuses it.
                for name in ['left', 'right']:
                    cli('workspace-' + name, ['workspace', 'new', name, '--base', 'head'], 'agent:wsNew')
                    f = client / 'ws' / name / path
                    lines = f.read_bytes().splitlines(keepends=True)
                    f.write_bytes(('C27 ' + name + '\n').encode() + b''.join(lines[1:]))
                cli('land-left', ['land', 'left', '--json'], 'agent:land')
                right = json.loads(cli('land-right-conflict', ['land', 'right', '--json'],
                                       'agent:land', expected=3))
                conflict = request('conflicts-open', 'agent:conflicts',
                                   command=['conflicts', '--json'], expected=4)
                if conflict['expected_result']:
                    items = json.loads((out / conflict['out']).read_bytes())['items']
                    ids = [i['id'] for i in items if i['open']]
                    report['conflict_identity_source'] = 'successful conflicts reply'
                else:
                    # A capped listing must not prevent measuring a real resolve.
                    # The forge already supplied this existing file's inode and
                    # the successful landing supplied its change id.
                    assert files_reply and files_reply.get('files')
                    inode = next(f['inode'] for f in files_reply['files']
                                 if '/'.join(f['path']) == path)
                    ids = [f'F{inode}', f'L{right["change"]}']
                    report['conflict_identity_source'] = 'forge inode and successful landing reply'
                assert any(i.startswith('F') for i in ids), 'expected actual file conflict'
                # Exercise snapshotU on the production-sized conflicted head.
                # A disjoint addition must preserve every side of the open file.
                cli('workspace-untouched', ['workspace', 'new', 'untouched', '--base', 'head'], 'agent:wsNew')
                (client / 'ws/untouched/c27-disjoint.txt').write_text('snapshotU preserves both sides\n')
                cli('land-untouched', ['land', 'untouched', '--json'], 'agent:land')
                cli('workspace-fix', ['workspace', 'new', 'fix', '--base', 'head'], 'agent:wsNew')
                assert (client / 'ws/fix/c27-disjoint.txt').read_text() == 'snapshotU preserves both sides\n'
                report['snapshotU_disjoint_preserved'] = True
                (client / 'ws/fix' / path).write_bytes(original + b'\nC27 explicitly resolved both edits.\n')
                request('resolve', 'agent:resolve', command=['resolve', *ids, '--workspace', 'fix', '--json'])
                # Observe stale replies too; a freshness failure must not omit
                # pull/checkpoint/history families from the comparison.
                request('conflicts-resolved', 'agent:conflicts', command=['conflicts', '--json'])
                request('workspace-rm', 'agent:wsRm', command=['workspace', 'rm', 'right', '--json'])
                # Req.pull from an empty local store: SHA256 of its empty objects.
                pull = request('pull-full', 'pull', target='/api/v1/read',
                               body=bytes([3, 1, 0, 32]) + hashlib.sha256(b'').digest() + b'\x00')
                try:
                    data = (out / pull['out']).read_bytes()
                    assert data[:2] == bytes([3, 1]), 'pull returned a failure instead of the store'
                    def read_bytes(pos):
                        size, shift = 0, 0
                        while True:
                            byte = data[pos]
                            pos += 1
                            size |= (byte & 127) << shift
                            if byte < 128:
                                break
                            shift += 7
                        return data[pos:pos + size], pos + size
                    objects, pos = read_bytes(2)
                    records, pos = read_bytes(pos)
                    assert pos == len(data)
                    assert objects == (store / '.mochi/objects').read_bytes()
                    assert records == (store / '.mochi/log').read_bytes()
                    report['pull_exact_store'] = True
                    del data, objects, records
                except (AssertionError, IndexError, ValueError, OSError) as exc:
                    pull['expected_result'] = False
                    pull['validation_error'] = str(exc)
                    report['pull_exact_store'] = False
                for label, target in [('headck', '/api/headck'),
                                      ('headck-stream', '/api/headck?stream'),
                                      ('histories-path', '/api/forge/histories-path')]:
                    request(label, 'http:' + label, target=target)
                if files_reply and files_reply.get('files'):
                    file = next((f for f in files_reply['files'] if '/'.join(f['path']) == path),
                                files_reply['files'][0])
                    cid = (client / 'ws/fix/.mochi/base').read_text().strip()
                    request('file-at', 'http:file-at', target=f'/api/forge/file-at/{cid}/{file["inode"]}?from=0&to=5')
                request('unknown-route', 'http:refusal', target='/api/forge/c27-no-such-query', expected=404)
                report['passed'] = all(r['expected_result'] for r in report['requests'])
            except Exception as exc:
                report['error'] = type(exc).__name__ + ': ' + str(exc)
                print(report['error'], flush=True)
            finally:
                report['final_memory_kB'] = proc_memory(proc.pid)
                report['peak_memory_kB'] = dict(sampler.whole)
                write_json(out / 'report.json', report)
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
                sampler.stop.set()
                sampler.thread.join(timeout=2)
        result = compare(args.compare.resolve(), out) if args.compare else None
    return 0 if report['passed'] and (result is None or result['mismatches'] == 0) else 1


if __name__ == '__main__':
    raise SystemExit(main())
