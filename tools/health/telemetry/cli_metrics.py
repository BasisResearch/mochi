"""Bounded CLI reports. Public reports are untrusted and separate from daemon logs."""
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
import os
import re
import sqlite3
import time

DB = Path(os.environ.get('STATE_DIRECTORY', '/var/lib/mochi-client-metrics')) / 'requests.db'
OPS = frozenset("""workspace-new workspace-rm workspace-status workspace-list workspace-gc
workspace init snapshot land refresh resolve conflicts diff log history blame show search
status pull mirror build-cache obligations claim release upgrade merge checkout branch
push clone forge other""".split())
LIMIT = 100000
# net: ms waiting on the server; reads: declared by a landing; hook: 1 if captured by the hook;
# stale: files main changed that the landing holds an old copy of; cache: 1 if build-cache get hit
FACTS = ('net', 'reads', 'hook', 'stale', 'cache')
# noted here, not sent: this machine's 1-minute load per core in percent. It serves Mochi too,
# and with several suites running every operation is slower whatever the build.
LOAD = 'load'


def parse(body):
    head, rest = re.fullmatch(r'((?:[^ ]+ ){4}[^ ]+)((?: .*)?)', body.decode('utf8'), re.S).groups()
    # numeric facts come between the fixed fields and a failure's project and message
    facts = dict.fromkeys(FACTS)
    while fact := re.match(r' ([a-z]+)=([0-9]{1,10})(?= |$)', rest):
        if fact[1] not in facts:
            raise ValueError
        facts[fact[1]] = int(fact[2])
        rest = rest[fact.end():]
    fields = (head + rest).split(' ', 6)
    extra = ()
    if len(fields) > 5:
        project, message = fields[5], fields[6] if len(fields) == 7 else None
        fields = fields[:5]
        if not re.fullmatch(r'[a-zA-Z0-9_.-]{1,64}', project):
            raise ValueError
        if message is not None and not (1 <= len(message) <= 240 and message.isprintable()):
            raise ValueError
        extra = project, message
    if len(fields) != 5 or fields[0] not in OPS:
        raise ValueError
    if any(not x.isdecimal() or len(x) > 10 for x in fields[1:]):
        raise ValueError
    ms, rss, code, build = map(int, fields[1:])
    if ms > 86400000 or rss > 1048576 or code > 255 or build > 999999999:
        raise ValueError
    # a failure says why, and only a failure does
    if extra and bool(code) != (extra[1] is not None):
        raise ValueError
    if any(v is not None for v in facts.values()):
        extra = (extra or (None, None)) + tuple(facts.values())
    return (fields[0], ms, rss, code, build) + extra


def initialize(db):
    with db:
        db.execute("CREATE TABLE IF NOT EXISTS samples(id INTEGER PRIMARY KEY,at,op,ms,rss,code,build)")
        columns = {r[1] for r in db.execute("PRAGMA table_info(samples)")}
        for name, kind in [("project", "TEXT"), ("message", "TEXT")] + [(f, "INTEGER") for f in (*FACTS, LOAD)]:
            if name not in columns:
                db.execute(f"ALTER TABLE samples ADD COLUMN {name} {kind}")


def record(db, at, fields, load=None):
    fields = (*fields, *[None] * (7 + len(FACTS) - len(fields)))
    with db:
        row = db.execute("INSERT INTO samples(at,op,ms,rss,code,build,project,message,{}) VALUES({})".format(
            ','.join((*FACTS, LOAD)), ','.join('?' * (9 + len(FACTS)))), (at, *fields, load))
        if row.lastrowid % 256 == 0:
            db.execute("DELETE FROM samples WHERE id <= ?", (row.lastrowid - LIMIT,))


def recent(now, path=DB):
    if not path.exists():
        return []
    with sqlite3.connect(path.as_uri() + '?mode=ro', uri=True, timeout=2) as db:
        return list(db.execute("SELECT at,op,ms,rss,code,build,project,message FROM samples WHERE at BETWEEN ? AND ?",
                               (now - 86400, now)))


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def setup(self):
        self.request.settimeout(2)
        super().setup()

    def do_POST(self):
        try:
            size = int(self.headers.get('Content-Length', '0'))
            if self.path != '/telemetry/v1/cli' or not 1 <= size <= 1200:
                raise ValueError
            body = self.rfile.read(size)
            if len(body) != size:
                raise ValueError
            fields = parse(body)
        except ValueError:
            self.send_error(400)
            return
        # Build 0 is a test or development binary. Clients since 2224 do not report it, but
        # older trees' binaries do: 9 in 10 samples on 2026-12-29. Answered, not recorded.
        if fields[4] == 0:
            self.send_response(204)
            self.end_headers()
            return
        now = int(time.time())
        if now != self.server.second:
            self.server.second, self.server.count = now, 0
        self.server.count += 1
        if self.server.count > 50:
            self.send_error(429)
            return
        record(self.server.db, now, fields, round(100 * os.getloadavg()[0] / os.cpu_count()))
        self.send_response(204)
        self.end_headers()


if __name__ == '__main__':
    with HTTPServer(('127.0.0.1', 7892), Handler) as server, sqlite3.connect(DB) as db:
        initialize(db)
        server.db = db
        server.second = server.count = 0
        server.serve_forever()
