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
assert c.parse(b"land 12 44 3 1993") == ("land",12,44,3,1993)
for body in (b"private 12 44 3 1993", b"land -1 2 3 4", b"land 1 2 3 4 path", b"land 1 2 333 4"):
    try:
        c.parse(body)
        assert False
    except ValueError:
        pass
clients = [(99,"land",12,44,3,1993),(1,secret,20,5,0,0),(0,"land",20,5,0,0)]
assert t.client_stats(clients, 3600, 1)["land"]["nonzero"] == 1
assert t.client_stats(clients, 3600, 1)["land"]["n"] == 1
assert secret not in t.page([],3600,clients=clients)
print("clients OK")

# Upgrade a live-format database and ingest both generations of the protocol.
import sqlite3
import tempfile
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory).resolve() / "requests.db"
    with sqlite3.connect(path) as db:
        db.execute("CREATE TABLE samples(id INTEGER PRIMARY KEY,at,op,ms,rss,code,build)")
        db.execute("INSERT INTO samples VALUES(NULL, 100, 'land', 5, 33, 3, 1997)")
        c.initialize(db)
        c.initialize(db)
        c.record(db, 110, c.parse(b"land 12 44 0 2003"))
        for at in (150, 170):
            c.record(db, at, c.parse(f"workspace-new {at} 41 1 2005 kensa failed </script> é".encode()))
    reports = c.recent(200, path)
    groups = t.failures(reports, 200, 1)
    assert len(reports) == 4 and len(groups) == 2
    assert groups[0] == dict(op="workspace-new", count=2, last=170, ms=170, code=1,
                             build=2005, project="kensa", message="failed </script> é")
    assert groups[1]["build"] == 1997 and groups[1]["project"] == "unknown"
    assert t.failures(reports, 3770, 1) == []
    page = t.page([], 200, clients=reports)
    assert "failed </script>" not in page and r"failed \u003c/script>" in page
for invalid in (b"land 5 6 0 7 foo error", b"land 5 6 1 7 foo/bar error",
                b"land 5 6 1 7 foo \n", b"land 5 6 1 7 foo " + b"a"*241):
    try:
        c.parse(invalid)
        assert False
    except ValueError:
        pass
print("diagnostics OK")

# Facts sit between the fixed fields and a failure's project and message.
assert c.parse(b"land 9 8 0 7 net=5 reads=3 hook=1 stale=15") == ("land",9,8,0,7,None,None,5,3,1,15,None)
assert c.parse(b"land 9 8 3 7 net=5 kensa flags: stale=1") == ("land",9,8,3,7,"kensa","flags: stale=1",5,None,None,None,None)
for invalid in (b"land 9 8 0 7 other=5", b"land 9 8 0 7 net=x", b"land 9 8 0 7 net=5 kensa failed"):
    try:
        c.parse(invalid)
        assert False
    except ValueError:
        pass
with sqlite3.connect(":memory:") as db:
    c.initialize(db)
    c.record(db, 1, c.parse(b"land 9 8 0 7 stale=15"))
    c.record(db, 2, c.parse(b"land 9 8 0 7"))
    assert list(db.execute("SELECT at,stale,net FROM samples")) == [(1, 15, None), (2, None, None)]
print("facts OK")

# A success carries its project; only a failure carries a message.
assert c.parse(b"land 9 8 0 7 net=5 kensa") == ("land",9,8,0,7,"kensa",None,5,None,None,None,None)
assert c.parse(b"land 9 8 0 7 kensa") == ("land",9,8,0,7,"kensa",None)
try:
    c.parse(b"land 9 8 3 7 kensa")
    assert False
except ValueError:
    pass
with sqlite3.connect(":memory:") as db:
    c.initialize(db)
    c.record(db, 1, c.parse(b"land 9 8 0 7 kensa"), 85)
    assert list(db.execute("SELECT project,message,load FROM samples")) == [("kensa", None, 85)]
print("project OK")

# Over HTTP: a numbered report is kept, an unnumbered build's is answered and dropped.
import http.client
import threading
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory).resolve() / "requests.db"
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
        conn.request("POST", "/telemetry/v1/cli", body)
        return conn.getresponse().status

    try:
        # more unnumbered reports than one second admits: they do not use up the limit
        assert {post(b"land 9 8 0 0 other") for _ in range(60)} == {204}
        assert post(b"forge 9 8 0 2238 mochi") == 204
        assert post(b"nonsense 9 8 0 2238 mochi") == 400
    finally:
        box[0].shutdown()
        thread.join()
    with sqlite3.connect(path) as db:
        assert list(db.execute("SELECT op,build FROM samples")) == [("forge", 2238)]
print("recorder OK")

import regress as g
import random
r = random.Random(4)
base = [r.choice((400, 500, 30000, 40000)) for _ in range(60)]
def rows(build, values, project="mochi", load=50, code=0):
    return [("land", v, code, build, project, load) for v in values]
assert g.findings(rows(1, base) + rows(2, r.sample(base, 60))) == []
hit = g.findings(rows(1, [1000 + k for k in range(40)]) + rows(2, [2000 + k for k in range(40)]))
assert [(f["project"], f["p"], f["old"], f["new"]) for f in hit] == [("mochi", 50, 1, 2), ("mochi", 90, 1, 2)]
# not from another project, a loaded machine, failures, or too few samples
slow = [2000 + k for k in range(40)]
for other in (rows(2, slow, project="kensa"), rows(2, slow, load=250), rows(2, slow, load=None),
              rows(2, slow, code=1), rows(2, slow[:10])):
    assert g.findings(rows(1, [1000 + k for k in range(40)]) + other) == []
print("regress OK")
