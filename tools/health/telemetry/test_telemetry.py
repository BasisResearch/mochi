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
