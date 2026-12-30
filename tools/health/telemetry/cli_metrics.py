"""Bounded CLI reports. Public reports are untrusted and separate from daemon logs."""
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
import json
import os
import re
import sqlite3
import time

DB = Path(os.environ.get('STATE_DIRECTORY', '/var/lib/mochi-client-metrics')) / 'requests.db'
OPS = frozenset("""workspace-new workspace-rm workspace-status workspace-list workspace-gc
workspace init snapshot land refresh resolve conflicts diff log history blame show search
status pull mirror build-cache obligations claim release upgrade merge checkout branch
push clone forge build help version next proposal other""".split())
LIMIT = 100000
# net: ms waiting on the server; reads: declared by a landing; hook: 1 if captured by the hook;
# stale: files main changed that the landing holds an old copy of; cache: 1 if build-cache get hit
FACTS = ('net', 'reads', 'hook', 'stale', 'cache')

DETAIL = (
    ("agent", "TEXT"), ("host", "TEXT"), ("trace", "TEXT"), ("sent", "INTEGER"),
    ("error_class", "TEXT"), ("connect", "INTEGER"), ("download", "INTEGER"),
    ("apply", "INTEGER"), ("pack_ms", "INTEGER"), ("input_bytes", "INTEGER"),
    ("upload_bytes", "INTEGER"), ("build_ms", "INTEGER"),
)
ERRORS = frozenset("""ok conflict stale open-items usage workspace-exists project-mismatch
merge-check statement-check time-limit memory-limit queue-full busy unauthorized
transport-timeout transport protocol exception""".split())
NUMBERS = {
    "ms": 86400000, "rss": 1048576, "code": 255, "build": 999999999,
    "sent": 999999999,
}
DETAIL_FACTS = tuple(name for name, _ in DETAIL[5:])


def parse(body):
    if not body.startswith(b"v2 "):
        raise ValueError
    sample = json.loads(body[3:])
    if not isinstance(sample, dict) or sample.keys() != {
        "op", "ms", "rss", "code", "build", "project", "agent", "host", "trace",
        "sent", "error", "facts",
    }:
        raise ValueError
    labels = {
        "project": r"(?:[a-zA-Z0-9_.-]{1,64}|(?:endpoint|local)-[0-9a-f]{64})",
        "agent": r"(?:host-)?[0-9a-f]{64}",
        "host": r"[0-9a-f]{64}",
        "trace": r"[0-9a-f]{32}",
        "error": r"[a-z0-9-]{1,32}",
    }
    for name, pattern in labels.items():
        if not isinstance(sample[name], str) or not re.fullmatch(pattern, sample[name]):
            raise ValueError
    if not isinstance(sample["op"], str) or sample["op"] not in OPS:
        raise ValueError
    for key, maximum in NUMBERS.items():
        if type(sample[key]) is not int or not 0 <= sample[key] <= maximum:
            raise ValueError
    if sample["build"] == 0:
        raise ValueError
    error = sample["error"]
    if (error == "ok") != (sample["code"] == 0):
        raise ValueError
    if error not in ERRORS and error != f'exit-{sample["code"]}':
        raise ValueError
    facts = sample["facts"]
    if not isinstance(facts, dict) or facts.keys() - set((*FACTS, *DETAIL_FACTS)):
        raise ValueError
    if any(type(n) is not int or not 0 <= n <= 9999999999 for n in facts.values()):
        raise ValueError
    return (
        sample["op"], sample["ms"], sample["rss"], sample["code"], sample["build"],
        sample["project"], *(facts.get(f) for f in FACTS),
        sample["agent"], sample["host"], sample["trace"], sample["sent"], error,
        *(facts.get(f) for f in DETAIL_FACTS),
    )


def initialize(db):
    with db:
        if not db.in_transaction:
            db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE IF NOT EXISTS samples(id INTEGER PRIMARY KEY,at,op,ms,rss,code,build)")
        columns = {r[1] for r in db.execute("PRAGMA table_info(samples)")}
        for name, kind in [("project", "TEXT")] + [(f, "INTEGER") for f in FACTS] + list(DETAIL):
            if name not in columns:
                db.execute(f"ALTER TABLE samples ADD COLUMN {name} {kind}")

        db.execute("CREATE UNIQUE INDEX IF NOT EXISTS samples_trace ON samples(trace)")
        db.execute("CREATE INDEX IF NOT EXISTS samples_at ON samples(at)")


def record(db, at, fields):
    names = ("op", "ms", "rss", "code", "build", "project", *FACTS, *(name for name, _ in DETAIL))
    columns = ",".join(("at", *names))
    placeholders = ",".join("?" for _ in range(len(names) + 1))
    with db:
        row = db.execute(
            f"INSERT INTO samples({columns}) VALUES({placeholders}) ON CONFLICT(trace) DO NOTHING",
            (at, *fields),
        )
        if row.rowcount and row.lastrowid % 256 == 0:
            db.execute("DELETE FROM samples WHERE id <= ?", (row.lastrowid - LIMIT,))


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
        now = int(time.time())
        if now != self.server.second:
            self.server.second, self.server.count = now, 0
        self.server.count += 1
        if self.server.count > 50:
            self.send_error(429)
            return
        record(self.server.db, now, fields)
        self.send_response(204)
        self.end_headers()


if __name__ == '__main__':
    with HTTPServer(('127.0.0.1', 7892), Handler) as server, sqlite3.connect(DB) as db:
        initialize(db)
        server.db = db
        server.second = server.count = 0
        server.serve_forever()
