import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import telemetry as t

rows = []
for line in Path(__file__).resolve().parents[1].joinpath("fixtures/journal-sample.txt").read_text().splitlines():
    r = t.parse_request(line)
    if r and r.get("ms") is not None:
        rows.append((2, r))
assert t.snapshot(rows, 1)["total"]["n"] == 0
land = t.snapshot(rows, 6)["ops"]["agent:land"]
assert land["p95"] >= 1518248 and land["rss"] >= 1081
secret = "private-workspace</script>"
r = t.parse_request(f"mochid: request id=1 kind={secret} ws={secret} ms=10 plan_ms=8 path=/{secret} outcome=refused")
rows.append((0, r))
assert secret not in t.page(rows, 100000)
d = t.snapshot(rows, 1)
assert d["ops"]["other"]["refused"] == 1 and d["total"]["rss"] is None
assert d["phases"]["plan_ms"] == [1, 8, 8]
assert t.summary([{"ms": k, "http_404": False} for k in range(1, 101)])["p95"] == 95
print("telemetry OK")

rows = [(172800, "old", dict(r, kind="agent:land", outcome="answered", ms=100)),
        (172801, "new", dict(r, kind="agent:land", outcome="answered", ms=50)),
        (172802, "new", dict(r, kind="agent:land", outcome="refused", ms=1)),
        (86400, "unknown", dict(r, kind="agent:land", outcome="answered", ms=25))]
hist = t.trends(rows, {"old": 1, "new": 2}, 2)
op = hist["agent:land"]
assert op["builds"][2]["p50"] == 50 and op["builds"][1]["p50"] == 100
assert op["days"]["1970-01-03"]["n"] == 2 and len(op["days"]) == 2
assert hist["agent:refresh"]["builds"][2]["p50"] is None
assert secret not in t.page([], 172803, hist, 2)
print("history OK")

import cli_metrics as c
from contextlib import closing
import http.client
from itertools import count
import json
import sqlite3
import tempfile
import threading

trace_ids = count(1)

def report_body(op="land", ms=9, build=2269, code=0, project="mochi", **facts):
    return b"v2 " + json.dumps(dict(
        op=op, ms=ms, rss=8, code=code, build=build, project=project, agent="b"*64,
        host="c"*64, trace=f"{next(trace_ids):032x}", sent=0,
        error=f"exit-{code}" if code else "ok", facts=facts,
    )).encode()

# Migrate an existing database and keep its original rows.
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "requests.db"
    with sqlite3.connect(path) as db:
        db.execute("CREATE TABLE samples(id INTEGER PRIMARY KEY,at,op,ms,rss,code,build,message)")
        db.execute("INSERT INTO samples VALUES(NULL,100,'land',5,33,3,1997,'historic report')")
        c.initialize(db)
        c.initialize(db)
        c.record(db, 110, c.parse(report_body(project="kensa", net=5, reads=3, stale=15)))
        assert list(db.execute("SELECT project,message,net,reads,stale FROM samples ORDER BY at")) == [
            (None, "historic report", None, None, None), ("kensa", None, 5, 3, 15)
        ]

for body in (b"land 12 44 3 1993", b"v2 invalid", report_body(build=0), report_body(op="private"),
             report_body(ms=-1), report_body(code=333), report_body(project="foo/bar"),
             report_body(stale=-1), report_body(other=5)):
    try:
        c.parse(body)
        assert False
    except ValueError:
        pass

# The single HTTP message format is traced. Retries store exactly one event.
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "requests.db"
    ready, box = threading.Event(), []

    def serve():
        with c.HTTPServer(("127.0.0.1", 0), c.Handler) as server, sqlite3.connect(path) as db:
            c.initialize(db)
            server.db, server.second, server.count = db, 0, 0
            box.append(server)
            ready.set()
            server.serve_forever()

    thread = threading.Thread(target=serve)
    thread.start()
    ready.wait(10)

    def post(body):
        conn = http.client.HTTPConnection("127.0.0.1", box[0].server_port, timeout=5)
        with closing(conn):
            conn.request("POST", "/telemetry/v1/cli", body)
            return conn.getresponse().status

    try:
        assert post(b"forge 9 8 0 2238 mochi") == 400
        assert post(report_body(build=0)) == 400
        report = report_body(op="forge", build=2269)
        assert post(report) == post(report) == 204
    finally:
        box[0].shutdown()
        thread.join()
    with sqlite3.connect(path) as db:
        assert list(db.execute("SELECT op,build,trace IS NOT NULL FROM samples")) == [("forge", 2269, 1)]
print("recorder OK")


# Detailed reports join retries and auxiliary reads by sequence, even across
# project aliases. Old samples keep their original dates and exit codes.
import os
import subprocess
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import telemetry_window as window

project = "endpoint-" + "a" * 64
agent, host, trace = "b" * 64, "c" * 64, "d" * 32
sample = dict(op="land", ms=2500, rss=80, code=1, build=2263, project=project,
              agent=agent, host=host, trace=trace, sent=2, error="transport",
              facts={"net": 2400, "connect": 4, "download": 20, "apply": 6, "pack_ms": 5})
encoded = b"v2 " + json.dumps(sample).encode()
for invalid in ({**sample, "agent": "someone@example.org"}, {**sample, "host": "private.local"},
                {**sample, "error": "file not found"}, {**sample, "facts": {"connect": True}}):
    try:
        c.parse(b"v2 " + json.dumps(invalid).encode())
        assert False
    except ValueError:
        pass

def event(unit, message):
    return json.dumps({"_SYSTEMD_USER_UNIT": unit, "MESSAGE": message})

messages = [
    event("mochid-host-skills.service", f"mochid: request id=1 kind=project ms=4 trace={trace}.1 outcome=answered"),
    event("mochid-host-skills.service", f"mochid: request id=2 kind=agent:land ws=secret-workspace ms=2300"
          f" plan_work_ms=1500 plan_work_ms=100 queue_ms=500 writer_wait_ms=300 writer_wait_ms=200"
          f" check_ms=10 commit_ms=30 send_ms=1 trace={trace}.2 outcome=refused:time"),
    event("other.service", f"mochid: request id=2 kind=agent:land ms=10 trace={trace}.2 outcome=answered"),
]
calls = window.requests(messages)
assert not window.requests(messages, {"0" * 32})
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "requests.db"
    with sqlite3.connect(path) as db:
        c.initialize(db)
        c.record(db, 172801, c.parse(encoded))
        c.record(db, 172802, c.parse(encoded))
        db.execute("INSERT INTO samples(at,op,ms,rss,code,build,project) VALUES(172803,'refresh',9,8,0,2242,'other')")
    bounds = window.select_window(259200, since="1970-01-03", until="1970-01-04")
    rows, oldest = window.load(path, bounds.previous_start, bounds.end)
    assert len(rows) == 2
    analysis = window.analyse(bounds, rows, calls, oldest)
    page = window.render_html(analysis, "1970-01-03", "1970-01-04")
    text = window.render_text(analysis)
    assert rows[0]["project"] == "skills" and rows[0]["error_class"] == "time-limit"
    assert rows[0]["calls"][-1]["plan_work_ms"] == 1600
    assert rows[0]["calls"][-1]["writer_wait_ms"] == 500
    for rendered in (page, text):
        assert "1/1 network commands fully joined" in rendered
        assert "secret-workspace" not in rendered and project not in rendered
        assert "Unattributed (legacy)" in rendered and "1600" in rendered
        assert "time-limit" in rendered

    marker = Path(directory) / "current"
    marker.write_text("4 2263\n")
    os.utime(marker, (172800, 172800))
    release = window.select_window(174600, since="release", release=marker)
    assert release == window.Window(172800, 174600, 2263)
    assert release.previous_start == 171000
    assert window.select_window(174600, since="15m").start == 173700
    assert window.select_window(174600, since="1h").start == 171000
    custom = window.select_window(174600, since="1970-01-03T01:00+01:00", until="1970-01-03T00:30Z")
    assert (custom.start, custom.end, custom.previous_start) == (172800, 174600, 171000)
    for options in (dict(since="0h"),
                    dict(since="1970-01-03", until="1970-01-03"),
                    dict(since="release", until="1970-01-03")):
        try:
            window.select_window(259200, **options)
            assert False
        except ValueError:
            pass

    # An empty grep returns exit 1 on systemd. Exercise the CLI and HTTP using
    # the same database and an isolated journal command.
    journal = Path(directory) / "journalctl"
    journal.write_text("#!/bin/sh\nexit 1\n")
    journal.chmod(0o755)
    command = [sys.executable, "-B", window.__file__, "--db", str(path)]
    env = {**os.environ, "PATH": directory + os.pathsep + os.environ["PATH"]}
    cli = subprocess.check_output([*command, "--since", "1970-01-03", "--until", "1970-01-04"],
                                  env=env, text=True)
    assert "0/1 network commands fully joined" in cli and "0 → 2 commands" in cli
    journal.write_text("#!/bin/sh\ncat " + directory + "/journal.json\n")
    journal_file = Path(directory) / "journal.json"
    journal_file.write_text("\n".join(messages) + "\n")
    saved = os.environ["PATH"]
    os.environ["PATH"] = env["PATH"]
    with window.HTTPServer(("127.0.0.1", 0), window.Handler) as server:
        server.db, server.release = path, marker
        thread = threading.Thread(target=server.serve_forever)
        thread.start()

        def get(target):
            conn = http.client.HTTPConnection("127.0.0.1", server.server_port, timeout=5)
            with closing(conn):
                conn.request("GET", target)
                response = conn.getresponse()
                return response.status, response.read().decode(), response.getheader("Cache-Control")

        try:
            status, body, cache = get("/telemetry/window?since=1970-01-03&until=1970-01-04")
            assert status == 200 and cache == "private, no-store"
            assert "1600" in body and "1/1 network commands fully joined" in body
            assert get("/telemetry/daily")[0] == 404
            assert get("/telemetry/window?since=15m&since=1h")[0] == 400
            assert get("/telemetry/v1/cli")[0] == 404
        finally:
            server.shutdown()
            thread.join()
            os.environ["PATH"] = saved

# Nearest-rank percentiles, half-open boundaries, and alert qualification.
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "requests.db"
    bounds = window.Window(1800, 2700)
    with sqlite3.connect(path) as db:
        c.initialize(db)
        for at in (899, 900, 1800, 2699, 2700):
            c.record(db, at, c.parse(report_body(op="forge", build=2260, project="kensa")))
        for i in range(100):
            c.record(db, 1799, c.parse(report_body(ms=i + 500, build=2262)))
            ms = i + 500 if i < 98 else 1500
            c.record(db, 1800, c.parse(report_body(ms=ms, build=2263, code=int(i < 5))))
        for i in range(19):
            for at, ms in ((1799, 500), (1800, 5000)):
                c.record(db, at, c.parse(report_body(op="log", ms=ms, build=2262)))
        for i in range(20):
            for at, ms in ((1799, 500), (1800, 5000 if i < 19 else 500)):
                # Only the low percentiles jump. p99 stays at the same value.
                latency = 5000 if at == 1799 and i == 19 else ms
                c.record(db, at, c.parse(report_body(op="status", ms=latency, build=2262)))
    with patch.object(window, "journal", return_value={}):
        result = window.read_analysis(bounds, path, now=2700)
    ops = {op: comparison for (op,), comparison in result.dimensions["Commands"]}
    assert (ops["forge"].previous.count, ops["forge"].current.count) == (1, 2)
    assert ops["land"].previous.quantiles == (549, 589, 598)
    assert ops["land"].current.quantiles == (549, 589, 1500)
    assert ops["land"].regressions() == ("p99", "errors")
    assert ops["status"].regressions() == ("p50", "p90")
    alerts = list(window.alert_lines(result))
    assert len(alerts) == 1 and "op=land" in alerts[0]
    assert "triggers=p99,errors" in alerts[0] and "error_rate=0.0%->5.0%" in alerts[0]
    assert (2263, 100, 0) in result.builds
print("window telemetry OK")
