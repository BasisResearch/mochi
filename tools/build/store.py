"""Mochi module store. Only an authenticated producer may bind a key."""
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import sqlite3
import time
import urllib.request
import zlib
from contextlib import closing
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

LIMIT = 512 << 20
HEX = re.compile('[a-f0-9]{64}')


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def identity(x):
    return sha(canonical(x))


def require(ok):
    if not ok:
        raise ValueError('invalid artifact or request')


def encode(files):
    manifest = {p: [len(b), sha(b)] for p, b in files.items()}
    return zlib.compress(canonical(manifest) + b'\n' +
                         b''.join(files[p] for p in sorted(files)), 1)


def decode(data, module):
    obj = zlib.decompressobj()
    raw = obj.decompress(data, LIMIT)
    require(obj.eof and not obj.unused_data)
    header, sep, body = raw.partition(b'\n')
    require(sep and len(header) < 65536)
    lengths = json.loads(header)
    require(canonical(lengths) == header)
    stem = module.replace('.', '/')
    require(all(part and part not in ('.', '..') for part in module.split('.'))
            and '/' not in module and '\\' not in module)
    lib, ir = 'lib/lean/' + stem + '.', 'ir/' + stem + '.'
    require({lib+'olean', lib+'trace', ir+'setup.json'} <= lengths.keys())
    files = {}
    pos = 0
    for p, (size, digest) in lengths.items():
        require(p.startswith((lib, ir)) and '/' not in p.split(stem+'.', 1)[-1]
                and '\\' not in p and '..' not in p and '\0' not in p)
        require(type(size) is int and 0 <= size <= len(body)-pos)
        files[p] = body[pos:pos+size]
        require(sha(files[p]) == digest)
        pos += size
    require(pos == len(body))
    require(json.loads(files[ir+'setup.json'])['name'] == module)
    trace = json.loads(files[lib+'trace'])
    require(trace['depHash'])
    # A transfer checksum alone cannot detect a producer omitting a file.
    # Lake records the stems of each required output in its trace.
    for suffix in ('olean', 'ilean', 'c'):
        prefix = ir if suffix == 'c' else lib
        path = prefix+suffix
        require(path in files and path+'.hash' in files)
    for p in files:
        if p.endswith('.hash'):
            require(p[:-5] in files)
        if p.endswith(('.o', '.o.export', '.o.noexport')):
            require(p+'.trace' in files and p+'.hash' in files)
    def references(value):
        if isinstance(value, dict):
            for v in value.values():
                yield from references(v)
        elif isinstance(value, list):
            for v in value:
                yield from references(v)
        elif isinstance(value, str) and re.fullmatch('[0-9a-f]+[.][a-zA-Z0-9.]+', value):
            yield value.split('.', 1)
    for digest, suffix in references(trace['outputs']):
        require(any(files.get(base+suffix+'.hash', b'').strip() == digest.encode()
                    for base in (lib, ir)))
    return files


class Layer:
    def __init__(self, path, budget):
        self.path, self.budget = path, budget
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        with closing(self.open()) as db:
            db.executescript("""
                PRAGMA auto_vacuum=FULL;
                PRAGMA journal_mode=WAL;
                CREATE TABLE IF NOT EXISTS entries (
                  k TEXT PRIMARY KEY, scope TEXT, descriptor BLOB, digest TEXT,
                  payload BLOB, used INTEGER);
                CREATE INDEX IF NOT EXISTS scopes ON entries(scope);
                CREATE TABLE IF NOT EXISTS pins (
                  owner TEXT, k TEXT REFERENCES entries ON DELETE CASCADE,
                  PRIMARY KEY(owner,k));
                CREATE INDEX IF NOT EXISTS retained ON pins(k);
            """)

    def open(self):
        db = sqlite3.connect(self.path, timeout=30)
        db.execute('PRAGMA foreign_keys=ON')
        return db

    def collect(self, db):
        size = db.execute('SELECT coalesce(sum(length(payload)),0) FROM entries').fetchone()[0]
        if size <= self.budget:
            return
        for key, n in db.execute('SELECT k,length(payload) FROM entries WHERE '
                                 'NOT EXISTS (SELECT 1 FROM pins p WHERE p.k=entries.k) '
                                 'ORDER BY used').fetchall():
            db.execute('DELETE FROM entries WHERE k=?', (key,))
            size -= n
            if size <= self.budget:
                break

    def request(self, op, arg, body=b''):
        owner = arg['owner']
        require(HEX.fullmatch(owner[:64]) and (len(owner) == 64 or HEX.fullmatch(owner[64:])))
        if op == 'publish':
            desc = arg['descriptor']
            key = identity(desc)
            require(sha(body) == arg['digest'])
            files = decode(body, desc['module'])
            if desc.get('facet') == 'o':
                require(any(p.endswith(('.o', '.o.export', '.o.noexport')) for p in files))
        with closing(self.open()) as db, db:
            if op == 'index':
                if arg.get('compact'):
                    return canonical(dict(db.execute('SELECT k,digest FROM entries WHERE scope=?',
                                                     (arg['scope'],))))
                rows = db.execute('SELECT k,descriptor,digest FROM entries WHERE scope=? '
                                  'ORDER BY used DESC', (arg['scope'],))
                return canonical([[k, json.loads(d), h] for k, d, h in rows])
            db.execute('BEGIN IMMEDIATE')
            if op == 'pin' and 'keys' in arg:
                # Reserve the live intersection in a single write transaction.
                keys = arg['keys']
                require(isinstance(keys, list) and all(HEX.fullmatch(k) for k in keys))
                rows = db.execute('SELECT k,digest FROM entries WHERE k IN '
                                  '(SELECT value FROM json_each(?))', (json.dumps(keys),))
                found = dict(rows)
                db.executemany('INSERT OR IGNORE INTO pins VALUES (?,?)',
                               ((owner, k) for k in found))
                now = time.time_ns()
                db.executemany('UPDATE entries SET used=? WHERE k=?',
                               ((now, k) for k in found))
                return canonical(found)
            if op == 'release':
                if 'keep' in arg:
                    keep = set(arg['keep'])
                    require(all(HEX.fullmatch(k) for k in keep))
                    old = db.execute('SELECT k FROM pins WHERE owner=?', (owner,)).fetchall()
                    db.executemany('DELETE FROM pins WHERE owner=? AND k=?',
                                   [(owner, k) for k, in old if k not in keep])
                else:
                    # Workspace prefix includes all of its Lake packages.
                    db.execute("DELETE FROM pins WHERE owner GLOB ?", (owner+'*',))
                self.collect(db)
                return b''
            if op == 'publish':
                prior = db.execute('SELECT digest FROM entries WHERE k=?', (key,)).fetchone()
                if prior and prior[0] != arg['digest']:
                    raise ValueError('different outputs for the same action')
                db.execute('INSERT INTO entries VALUES (?,?,?,?,?,?) ON CONFLICT(k) '
                           'DO UPDATE SET payload=excluded.payload,used=excluded.used',
                           (key, desc['config'], canonical(desc), arg['digest'], body, time.time_ns()))
                result = key.encode()
            else:
                require(op in ('pin', 'fetch'))
                key = arg['key']
                row = db.execute('SELECT digest FROM entries WHERE k=?', (key,)).fetchone()
                if not row:
                    return b''
                result = row[0].encode()
                if op == 'fetch':
                    result = db.execute('SELECT payload FROM entries WHERE k=?', (key,)).fetchone()[0]
                    require(sha(result) == row[0])
                db.execute('UPDATE entries SET used=? WHERE k=?', (time.time_ns(), key))
            db.execute('INSERT OR IGNORE INTO pins VALUES (?,?)', (owner, key))
            if op == 'publish':
                self.collect(db)
            return result


def server(layer, token, port, reader=None):
    require(len(token) >= 32 and (reader is None or (len(reader) >= 32 and reader != token)))

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            self.connection.settimeout(30)
            auth = self.headers.get('Authorization', '')
            if not hmac.compare_digest(auth, 'Bearer '+token):
                if (reader is None or self.path not in ('/index', '/pin', '/fetch', '/release')
                        or not hmac.compare_digest(auth, 'Bearer '+reader)):
                    return self.send_error(403)
            try:
                n = int(self.headers['Content-Length'])
                require(0 < n <= LIMIT)
                data = self.rfile.read(n)
                require(len(data) == n)
                header, sep, body = data.partition(b'\n')
                require(sep)
                result = layer.request(self.path[1:], json.loads(header), body)
            except (ValueError, KeyError, TypeError, zlib.error, AttributeError):
                return self.send_error(400, 'invalid build request or inconsistent artifact')
            self.send_response(200)
            self.send_header('Content-Length', str(len(result)))
            self.end_headers()
            self.wfile.write(result)

        def log_message(self, *args):
            pass

    class Authority(ThreadingHTTPServer):
        # One scheduler can dispatch 32 simultaneous hits. The Python 3.13
        # default of five pending connections loses bursts before do_POST.
        request_queue_size = 128

    return Authority(('127.0.0.1', port), Handler)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise ValueError('build authority redirect refused')


class Store:
    def __init__(self, url, token, local):
        require(url.startswith(('https://', 'http://127.0.0.1:')))
        self.url, self.token, self.local = url.rstrip('/'), token, local
        self.records = {}
        self.http = urllib.request.build_opener(NoRedirect())

    def rpc(self, op, arg, body=b''):
        req = urllib.request.Request(self.url+'/'+op, canonical(arg)+b'\n'+body,
                                     {'Authorization': 'Bearer '+self.token})
        with self.http.open(req, timeout=60) as r:
            return r.read()

    def index(self, scope, workspace):
        result = json.loads(self.rpc('index', dict(scope=scope, owner=workspace)))
        for k, d, h in result:
            require(identity(d) == k and d['config'] == scope and HEX.fullmatch(h))
            self.records[k] = d, h
        return result

    def digests(self, scope, workspace):
        return json.loads(self.rpc('index', dict(scope=scope, owner=workspace, compact=True)))

    def reserve(self, keys, workspace):
        """A GC between discovery and admission turns an unpinned key into a miss."""
        if not keys:
            return {}
        arg = dict(keys=list(keys), owner=workspace)
        pinned = json.loads(self.rpc('pin', arg))
        require(pinned.keys() <= set(keys))
        for key, digest in pinned.items():
            require(digest == self.records[key][1])
        self.local.request('pin', dict(keys=list(pinned), owner=workspace))
        return pinned

    def manifests(self, reserved):
        """Verify local archives against the pinned digest before reading
        just the manifest. Never trust a local sidecar or file timestamp."""
        with closing(self.local.open()) as db:
            for key, digest in reserved.items():
                row = db.execute('SELECT payload FROM entries WHERE k=?', (key,)).fetchone()
                if row and sha(row[0]) == digest:
                    # The authority decoded the complete archive before commit.
                    header = zlib.decompressobj().decompress(row[0], 65536)
                    yield key, json.loads(header.split(b'\n', 1)[0])

    def fetch(self, key, workspace, *, reserved=None):
        desc, expected = self.records[key]
        arg = dict(key=key, owner=workspace)
        if reserved is None:
            reserved = self.reserve([key], workspace)
        if key not in reserved:
            return None
        require(reserved[key] == expected)
        with closing(self.local.open()) as db:
            row = db.execute('SELECT payload FROM entries WHERE k=?', (key,)).fetchone()
        payload = row[0] if row else None
        if not payload or sha(payload) != expected:
            payload = self.rpc('fetch', arg)
            require(sha(payload) == expected)
            self.local.request('publish', dict(owner=workspace, descriptor=desc,
                                               digest=expected), payload)
        return decode(payload, desc['module'])

    def publish(self, descriptor, files, workspace):
        payload = encode(files)
        arg = dict(owner=workspace, descriptor=descriptor, digest=sha(payload))
        key = self.rpc('publish', arg, payload).decode()
        require(key == identity(descriptor))
        self.local.request('publish', arg, payload)
        self.records[key] = descriptor, arg['digest']
        return key

    def release(self, workspace, keep=None):
        arg = dict(owner=workspace)
        if keep is not None:
            arg['keep'] = sorted(keep)
        self.rpc('release', arg)
        self.local.request('release', arg)


if __name__ == '__main__':
    os.umask(0o077)
    cfg = json.loads(Path(os.environ['MOCHI_BUILD_PROFILE']).read_text())
    srv = server(Layer(cfg['database'], cfg['budget']), Path(cfg['token']).read_text().strip(),
                 cfg['port'], Path(cfg['reader']).read_text().strip())
    print(srv.server_port, flush=True)
    srv.serve_forever()
