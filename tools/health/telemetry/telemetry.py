"""Public metrics for the Mochi daemon only. Never copy private health output."""
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time

from journal import parse_request
import registry

KINDS = set("""agent:workspace-new agent:workspace-view agent:status agent:land
agent:refresh agent:resolve agent:conflicts cli-read project status status-basis
diff-basis footprint-special pull http forge:changes forge:change forge:raws
forge:raw forge:history forge:tree forge:blame forge:search""".split())
PHASES = ("queue_ms", "plan_ms", "wait_ms", "replan_ms", "commit_ms")
OUTPUT = Path("/var/www/mochi/telemetry/index.html")


def read(now):
    # Bound the scan by both age and volume. Only retain numeric measurements.
    args = ["journalctl", "-u", "mochid.service", "--no-pager", "-o", "json",
            "--output-fields=MESSAGE", "--since", "@" + str(now - 86400),
            "--until", "@" + str(now), "-n", "100001"]
    rows = []
    with subprocess.Popen(args, stdout=subprocess.PIPE) as proc:
        for i, line in enumerate(proc.stdout):
            if i == 100000:
                raise RuntimeError("journal limit reached, refusing incomplete snapshot")
            item = json.loads(line)
            msg = item.get("MESSAGE")
            if not isinstance(msg, str):
                continue
            r = parse_request(msg)
            if not r or r.get("ms") is None or r.get("ms") < 0:
                continue
            age = now - int(item["__REALTIME_TIMESTAMP"]) / 1e6
            if 0 <= age < 86400:
                rows.append((int(age // 3600), r))
        if proc.wait():
            raise RuntimeError("journalctl failed")
    return rows


def summary(records):
    times = sorted(r["ms"] for r in records)

    def pct(q):
        return times[math.ceil(len(times)*q)-1] if times else None

    def peak(key):
        return max((r[key] for r in records if r.get(key) is not None), default=None)

    return dict(n=len(times), p50=pct(.5), p95=pct(.95), p99=pct(.99), worst=pct(1),
                rss=peak("peak_mb"), growth=peak("grow_mb"), child=peak("child_peak_mb"),
                busy=peak("concurrent"),
                refused=sum(r.get("outcome") == "refused" and not r["http_404"] for r in records),
                missing=sum(r["http_404"] for r in records))


def snapshot(rows, hours):
    by_kind = {}
    records = []
    for age, r in rows:
        if age < hours:
            records.append(r)
            key = r["kind"] if r["kind"] in KINDS else "other"
            by_kind.setdefault(key, []).append(r)
    phases = {}
    for key in PHASES:
        values = [r[key] for r in records if r.get(key) is not None]
        if values:
            phases[key] = [len(values), sum(values) / len(values), max(values)]
    return dict(total=summary(records), ops={k: summary(v) for k, v in by_kind.items()},
                phases=phases)


def page(rows, now):
    data = {h: snapshot(rows, h) for h in (1, 6, 24)}
    data["hours"] = [summary([r for age, r in rows if age == i]) for i in reversed(range(24))]
    data["at"] = now
    template = Path(__file__).with_name("telemetry.html").read_text()
    return template.replace("/*METRICS*/", json.dumps(data, allow_nan=False))


def main():
    if "mochi" not in registry.public_names(registry.projects()):
        OUTPUT.unlink(missing_ok=True)
        raise SystemExit("Mochi missing or private")
    now = int(time.time())
    html = page(read(now), now)
    with tempfile.NamedTemporaryFile("w", dir=OUTPUT.parent, delete=False) as f:
        f.write(html)
    os.chmod(f.name, 0o644)
    os.replace(f.name, OUTPUT)


if __name__ == "__main__":
    main()
