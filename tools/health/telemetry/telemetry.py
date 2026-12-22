"""Aggregated CLI and daemon metrics. Never copy private health output."""
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time

from journal import parse_request
import cli_metrics

KINDS = set("""agent:workspace-new agent:workspace-view agent:status agent:land
agent:refresh agent:resolve agent:conflicts cli-read project status status-basis
diff-basis footprint-special pull http forge:changes forge:change forge:raws
forge:raw forge:history forge:tree forge:blame forge:search""".split())
PHASES = ("queue_ms", "plan_ms", "wait_ms", "replan_ms", "commit_ms",
          "dispatch_ms", "wal_ms", "actions_ms", "rows_ms", "publish_ms")
OUTPUT = Path("/var/www/mochi/telemetry/index.html")


TRACK = ("agent:land", "agent:workspace-new", "agent:refresh", "agent:status")
BUILDS = Path("/var/lib/mochi-telemetry/builds.json")


def releases():
    # The deploy script installs a matched pair. Associate a revision with
    # the running daemon, never with the changing store head.
    builds = json.loads(BUILDS.read_text()) if BUILDS.exists() else {}

    def service():
        result = subprocess.check_output(["systemctl", "show", "mochid.service",
                                          "-p", "InvocationID", "-p", "MainPID"], text=True)
        return dict(line.split("=", 1) for line in result.splitlines())

    state = service()
    key = state["InvocationID"]
    if not key or not int(state["MainPID"]):
        return builds, None
    if key not in builds:
        root = Path("/srv/mochid/bin")
        if not os.path.samefile("/proc/" + state["MainPID"] + "/exe", root / "mochid"):
            return builds, None
        build = int(subprocess.check_output([root / "mochi", "version", "--build"]))
        if build != int(Path("/srv/mochid-src/.mochi/base").read_text()) or service() != state:
            return builds, None
        builds[key] = build
        tmp = BUILDS.with_suffix(".new")
        tmp.write_text(json.dumps(builds))
        tmp.replace(BUILDS)
    return builds, builds[key]


def read(now, history=False):
    # Bound the scan by both age and volume. Only retain numeric measurements.
    args = ["journalctl", "-u", "mochid.service", "-u", "mochid-project@*.service", "--no-pager", "-o", "json",
            "--output-fields=MESSAGE,_SYSTEMD_INVOCATION_ID", "--since",
            "@" + str(now - 86400 * (30 if history else 1)),
            "--until", "@" + str(now), "-n", "100001"]
    if history:
        args.extend(["--grep", "request id=[0-9]+ kind=agent:(land|workspace-new|refresh|status) "])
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
            for field in PHASES:
                if isinstance(r.get(field), str):
                    r[field] = int(r[field]) if r[field].isascii() and r[field].isdigit() else None
            if history:
                if r["kind"] in TRACK and 0 <= age < 30 * 86400:
                    rows.append((int(now - age), item.get("_SYSTEMD_INVOCATION_ID"), r))
            elif 0 <= age < 86400:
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


def trends(rows, builds, current):
    result = {}
    for op in TRACK:
        days, versions = {}, {}
        for at, invocation, r in rows:
            if r["kind"] != op or r.get("outcome") != "answered":
                continue
            day = time.strftime("%Y-%m-%d", time.gmtime(at))
            days.setdefault(day, []).append(r)
            if invocation in builds:
                versions.setdefault(int(builds[invocation]), []).append(r)
        result[op] = {"days": {k: summary(days[k]) for k in sorted(days)},
                      "builds": {k: summary(versions.get(k, [])) for k in
                                 sorted(set(versions) | ({current} if current else set()))}}
    return result


def client_stats(samples, now, hours):
    groups = {}
    for at, op, ms, rss, code, build, *_ in samples:
        if op not in cli_metrics.OPS or not 0 <= now - at < hours * 3600:
            continue
        groups.setdefault(op, []).append(dict(ms=ms, peak_mb=rss or None,
                                               http_404=False, code=code))
    return {op: dict(summary(records), nonzero=sum(r["code"] != 0 for r in records))
            for op, records in groups.items()}


def failures(samples, now, hours):
    groups = {}
    for at, op, ms, _, code, build, *detail in samples:
        if not code or op not in cli_metrics.OPS or not 0 <= now - at < hours * 3600:
            continue
        project, message = detail or (None, None)
        key = (op, project or "unknown", build, code, message or "Older client · no details")
        row = groups.setdefault(key, dict(op=op, project=key[1], build=build, code=code,
                                          message=key[4], count=0, last=-1))
        row["count"] += 1
        if at >= row["last"]:
            row.update(last=at, ms=ms)
    return sorted(groups.values(), key=lambda r: (-r["count"], -r["last"]))[:100]


def page(rows, now, history=None, current=None, clients=()):
    data = {h: snapshot(rows, h) for h in (1, 6, 24)}
    data["hours"] = [summary([r for age, r in rows if age == i]) for i in reversed(range(24))]
    for h in (1, 6, 24):
        data[h]["errors"] = failures(clients, now, h)
        data[h]["clients"] = client_stats(clients, now, h)
    data.update(at=now, history=history, current=current)
    template = Path(__file__).with_name("telemetry.html").read_text()
    return template.replace("/*METRICS*/", json.dumps(data, allow_nan=False).replace("<", "\\u003c"))


def main():
    now = int(time.time())
    builds, current = releases()
    html = page(read(now), now, trends(read(now, True), builds, current), current, cli_metrics.recent(now))
    with tempfile.NamedTemporaryFile("w", dir=OUTPUT.parent, delete=False) as f:
        f.write(html)
    os.chmod(f.name, 0o644)
    os.replace(f.name, OUTPUT)


if __name__ == "__main__":
    main()
