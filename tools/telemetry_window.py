#!/usr/bin/env python3
"""Compare client telemetry with the immediately preceding equal-length window."""
import argparse
from collections import Counter, defaultdict
from contextlib import closing
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from html import escape
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import os
import re
import sqlite3
import subprocess
import sys
import tempfile
from urllib.parse import parse_qs, urlsplit

HOST_ROOT = Path.home() / "mochi-host"
DB = Path(os.environ.get("STATE_DIRECTORY", HOST_ROOT / "state/client-metrics")) / "requests.db"
RELEASE = HOST_ROOT / "www/mochi/dl/current"
TRACE = re.compile(r"([0-9a-f]{32})\.([1-9][0-9]{0,8})\Z")
UNIT = re.compile(r"mochid-host(?:-([a-z0-9-]+))?\.service\Z")
PHASES = {
    "ms": "Server",
    "slot_wait_ms": "Admission slot",
    "body_ms": "Body receive/decode",
    "turn_wait_ms": "Planner turn",
    "pool_wait_ms": "Planner slot",
    "writer_wait_ms": "Writer queue",
    "queue_ms": "Queue total",
    "plan_work_ms": "Plan incl. replans",
    "check_ms": "Check",
    "commit_ms": "Commit",
    "dispatch_ms": "Dispatch",
    "send_ms": "Response send",
}
REPEAT_PHASES = {"turn_wait_ms", "pool_wait_ms", "writer_wait_ms", "plan_work_ms"}
SERVER_CLASSES = {
    "time": "time-limit",
    "memory": "memory-limit",
    "soft-time": "time-limit",
    "no-token": "unauthorized",
    "merge": "merge-check",
    "tree": "tree-conflict",
    "wal": "store-write",
    "workspace": "workspace-admission",
    "publication": "publication-refused",
}


def requests(lines, wanted=None):
    """Index completed daemon requests by the client's per-request ID."""
    rows = defaultdict(list)
    for line in lines:
        row = json.loads(line)
        unit = UNIT.fullmatch(row.get("_SYSTEMD_USER_UNIT", ""))
        message = row.get("MESSAGE", "")
        if not unit or not isinstance(message, str) or not message.startswith("mochid: request id="):
            continue
        fields = {}
        for word in message.split():
            key, _, value = word.partition("=")
            if key in REPEAT_PHASES and value.isdecimal():
                fields[key] = str(int(fields.get(key, 0)) + int(value))
            elif value:
                fields[key] = value
        trace = TRACE.fullmatch(fields.get("trace", ""))
        if not trace or "outcome" not in fields or not fields.get("ms", "").isdecimal():
            continue
        if wanted is not None and trace[1] not in wanted:
            continue
        result = fields["outcome"]
        if result.startswith("refused:"):
            result = result.split(":", 1)[1]
        elif result == "refused":
            result = fields.get("reason", result)
        result = SERVER_CLASSES.get(result, result)
        # Never show an unbounded daemon message, path, or workspace name.
        if not re.fullmatch(r"[a-z][a-z0-9-]{0,39}", result):
            result = "refused"
        request = dict(project=unit[1] or "mochi", seq=int(trace[2]), kind=fields.get("kind", ""),
                       outcome=result)
        request.update({key: int(fields[key]) for key in PHASES if fields.get(key, "").isdecimal()})
        rows[trace[1]].append(request)
    return rows


def journal(since, until, wanted):
    command = [
        "journalctl", "--user", "--no-pager", "--output=json",
        "--output-fields=MESSAGE,_SYSTEMD_USER_UNIT",
        "--user-unit=mochid-host.service", "--user-unit=mochid-host-*.service",
        f"--since=@{since}", f"--until=@{until}", "--grep=^mochid: request id=.* trace=",
    ]
    with tempfile.TemporaryFile(mode="w+t") as errors:
        with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=errors, text=True) as process:
            data = requests(process.stdout, wanted)
            status = process.wait()
        errors.seek(0)
        # journalctl --grep exits 1 without diagnostics when there are no matches.
        if status and (status != 1 or errors.read(1)):
            raise RuntimeError("journalctl could not read daemon telemetry")
    return data


def load(path, since, until):
    with closing(sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=5)) as db:
        db.row_factory = sqlite3.Row
        db.execute("BEGIN")
        oldest = db.execute("SELECT MIN(at) FROM samples WHERE build > 0").fetchone()[0]
        names = ("id", "at", "op", "ms", "build", "code", "project", "trace", "agent",
                 "host", "error_class", "net", "sent", "connect", "download", "apply",
                 "pack_ms", "build_ms")
        select = ", ".join(names)
        return [dict(row) for row in db.execute(
            f"SELECT {select} FROM samples WHERE at >= ? AND at < ? AND build > 0",
            (since, until),
        )], oldest


def primary(row, call):
    return call["kind"] in {row["op"], f'agent:{row["op"]}'}


def attribute(rows, calls):
    aliases = defaultdict(set)
    for row in rows:
        observed = calls.get(row["trace"], ())
        primary_calls = [call for call in observed if primary(row, call)]
        names = {call["project"] for call in primary_calls or observed}
        if len(names) == 1 and row["project"] and row["trace"]:
            aliases[row["project"]].update(names)
    for row in rows:
        observed = calls.get(row["trace"], ())
        counts = Counter(call["seq"] for call in observed)
        row["calls"] = sorted((call for call in observed if counts[call["seq"]] == 1),
                              key=lambda call: call["seq"])
        primary_calls = [call for call in row["calls"] if primary(row, call)]
        names = {call["project"] for call in primary_calls or row["calls"]}
        names = names or aliases[row["project"]]
        if len(names) == 1:
            row["project"] = next(iter(names))
        elif len(names) > 1:
            row["project"] = ", ".join(sorted(names))
        elif not row["project"] or (not row["trace"] and row["project"] in {"other", "unknown"}):
            row["project"] = "Unattributed (legacy)"
        row["error_class"] = row["error_class"] or ("ok" if row["code"] == 0 else f'legacy-exit-{row["code"]}')
        if row["code"] and primary_calls:
            verdict = primary_calls[-1]["outcome"]
            if verdict != "answered":
                row["error_class"] = verdict


MIN_SAMPLES = 20
CLIENT_PHASES = {
    "net": "Network", "connect": "Connect", "download": "Download",
    "apply": "Local apply", "pack_ms": "Pack", "build_ms": "Build client",
}
ALERT_SECONDS = 15 * 60


@dataclass(frozen=True)
class Window:
    start: int
    end: int
    release_build: int | None = None

    @property
    def previous_start(self):
        return 2 * self.start - self.end


def timestamp(value):
    parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    if parsed.microsecond:
        raise ValueError("Use whole-second timestamps")
    return int(parsed.timestamp())


def select_window(now, *, since=None, until=None, release=RELEASE):
    build = None
    end = timestamp(until) if until else now
    since = since or "1h"
    duration = re.fullmatch(r"([1-9][0-9]{0,8})([mhdw])", since)
    if duration:
        size = {"m": 60, "h": 3600, "d": 86400, "w": 604800}[duration[2]]
        start = end - int(duration[1]) * size
    elif since == "release":
        if until:
            raise ValueError("--since release ends now")
        with release.open() as marker:
            fields = re.fullmatch(r"[1-9][0-9]* ([1-9][0-9]*)\s*", marker.read(100))
            if not fields:
                raise ValueError("Invalid numbered release marker")
            build = int(fields[1])
            start = int(os.fstat(marker.fileno()).st_mtime)
    else:
        start = timestamp(since)
    if end > now or end <= start or 2 * start - end < 0:
        raise ValueError("Use a nonempty window ending at or before now, with a previous window after 1970")
    return Window(start, end, build)


@dataclass(frozen=True)
class Stats:
    count: int
    quantiles: tuple
    errors: Counter

    @property
    def rate(self):
        return sum(self.errors.values()) / self.count if self.count else None


def stats(rows):
    values = sorted(row["ms"] for row in rows)
    n = len(values)
    return Stats(n, tuple(values[(n * p + 99) // 100 - 1] for p in (50, 90, 99))
                 if n else (None, None, None),
                 Counter(row["error_class"] for row in rows if row["error_class"] != "ok"))


@dataclass(frozen=True)
class Comparison:
    current: Stats
    previous: Stats

    def regressions(self):
        if min(self.current.count, self.previous.count) < MIN_SAMPLES:
            return ()
        flags = tuple(label for label, now, old in zip(
            ("p50", "p90", "p99"), self.current.quantiles, self.previous.quantiles
        ) if now >= old + 200 and now * 5 >= old * 6)
        # Compare counts by cross multiplication so exactly five percentage points qualifies.
        now, old = self.current, self.previous
        excess = sum(now.errors.values()) * old.count - sum(old.errors.values()) * now.count
        if 20 * excess >= now.count * old.count:
            flags += ("errors",)
        return flags

    def status(self):
        flags = self.regressions()
        if flags:
            return "Regressed " + ", ".join(flags)
        if min(self.current.count, self.previous.count) < MIN_SAMPLES:
            return "Insufficient samples"
        return "Clear"


def compare(current, previous):
    return Comparison(stats(current), stats(previous))


def group(rows, key):
    result = defaultdict(list)
    for row in rows:
        result[key(row)].append(row)
    return result


def fingerprint(value):
    if not value:
        return "Unattributed (legacy)"
    prefix = "host-" if value.startswith("host-") else ""
    return prefix + value.removeprefix(prefix)[:16]


DIMENSIONS = (
    ("Commands", ("Command",), lambda row: (row["op"],)),
    ("Projects", ("Project", "Command"), lambda row: (row["project"], row["op"])),
    ("Agents", ("Agent", "Command"), lambda row: (fingerprint(row["agent"]), row["op"])),
    ("Hosts", ("Host", "Command"), lambda row: (fingerprint(row["host"]), row["op"])),
)


@dataclass
class Analysis:
    window: Window
    oldest: int | None
    counts: tuple
    coverage: tuple
    dimensions: dict
    builds: list
    build_changes: dict
    tails: list
    slowest: list


def analyse(window, rows, calls, oldest=None):
    attribute(rows, calls)
    current = [row for row in rows if window.start <= row["at"] < window.end]
    previous = [row for row in rows if window.previous_start <= row["at"] < window.start]
    dimensions = {}
    for name, _, key in DIMENSIONS:
        left, right = group(current, key), group(previous, key)
        keys = sorted(left.keys() | right.keys(), key=lambda k: (-len(left.get(k, ())), k))
        dimensions[name] = [(k, compare(left[k], right[k])) for k in keys]

    latest, earlier = (Counter(row["build"] for row in items) for items in (current, previous))
    builds = [(build, latest[build], earlier[build]) for build in sorted(latest.keys() | earlier.keys(), reverse=True)]
    build_changes = {}
    tails = []
    current_ops = group(current, lambda row: row["op"])
    previous_ops = group(previous, lambda row: row["op"])
    for (op,), comparison in dimensions["Commands"]:
        performed = current_ops[op]
        by_build = group(performed + previous_ops[op], lambda row: row["build"])
        revisions = sorted(by_build, reverse=True)[:2]
        if len(revisions) == 2:
            new, old = revisions
            build_changes[op] = (new, old, compare(by_build[new], by_build[old]).status())
        if op in {"land", "refresh"} and performed:
            p99 = comparison.current.quantiles[-1]
            phases = Counter()
            tail_count = joined = 0
            for row in performed:
                if row["ms"] < p99:
                    continue
                tail_count += 1
                main = [call for call in row["calls"] if primary(row, call)]
                joined += bool(main)
                for call in main:
                    for key in ("slot_wait_ms", "body_ms", "queue_ms", "plan_work_ms",
                                "check_ms", "commit_ms", "dispatch_ms", "send_ms"):
                        if key in call:
                            phases[key] += call[key]
            tails.append((op, p99, tail_count, joined, phases))
    traced = [row for row in current if row["trace"]]
    network = [row for row in traced if row["sent"]]
    joined = sum(len(row["calls"]) == row["sent"] for row in network)
    slowest = sorted(current, key=lambda row: (-row["ms"], -row["at"], row["id"]))[:10]
    return Analysis(window, oldest, (len(current), len(previous)), (len(traced), joined, len(network)),
                    dimensions, builds, build_changes, tails, slowest)


def read_analysis(window, db, now):
    rows, oldest = load(db, window.previous_start, window.end)
    traced = {row["trace"]: row for row in rows if row["trace"]}
    calls = {}
    if traced:
        # Journal timestamps mark completion. The command can start before the window.
        start = min(row["at"] - (row["ms"] + 999) // 1000 for row in traced.values()) - 10
        end = min(now + 1, max(row["at"] for row in traced.values()) + 14400)
        calls = journal(max(0, start), end, traced)
    return analyse(window, rows, calls, oldest)


def utc(value):
    return datetime.fromtimestamp(value, timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")


def value(number):
    return "—" if number is None else str(number)


def percent(rate):
    return "—" if rate is None else f"{100 * rate:.1f}%"


def change(old, new):
    return f"{old} → {new}"


def error_counts(stat):
    return ", ".join(f"{name}={count}" for name, count in sorted(stat.errors.items())) or "—"


def comparison_cells(result):
    now, old = result.current, result.previous
    return (change(old.count, now.count),
            *(change(value(p), value(n)) for n, p in zip(now.quantiles, old.quantiles)),
            change(percent(old.rate), percent(now.rate)),
            change(error_counts(old), error_counts(now)) if old.errors or now.errors else "—",
            result.status())


HEADERS = ("Count", "p50 ms", "p90 ms", "p99 ms", "Error rate", "Errors by class", "Regression")


def build_comparison(analysis, key):
    builds = analysis.build_changes.get(key[0])
    return f"{builds[0]} vs {builds[1]} · {builds[2]}" if builds else "—"


def summary(analysis):
    window = analysis.window
    build = f" · release build {window.release_build}" if window.release_build else ""
    lines = [
        f"Window {utc(window.start)} to {utc(window.end)}{build}",
        f"Previous {utc(window.previous_start)} to {utc(window.start)}",
        f"{analysis.counts[1]} → {analysis.counts[0]} commands · {analysis.coverage[0]} traced · "
        f"{analysis.coverage[1]}/{analysis.coverage[2]} network commands fully joined",
    ]
    if analysis.oldest is None:
        lines.append("No numbered samples retained")
    elif analysis.oldest > window.previous_start:
        lines.append(f"Earliest retained sample {utc(analysis.oldest)} · comparison may be partial")
    return lines


def phase_cells(measured, phases):
    return tuple(value(measured.get(key)) for key in phases)


def phase_text(measured, phases):
    return " ".join(f"{label}={measured[key]}ms" for key, label in phases.items()
                    if measured.get(key) is not None) or "—"


def slow_label(row):
    return (f'{row["ms"]} ms · {row["op"]} · {row["project"]} · build {row["build"]} · '
            f'{row["error_class"]} · agent {fingerprint(row["agent"])} · host {fingerprint(row["host"])}')


def joined_label(row):
    return f'{len(row["calls"])}/{row["sent"]} joined · trace {row["trace"]}' if row["trace"] else "Legacy sample"


def build_rows(analysis):
    current, previous = analysis.counts
    for build, new, old in analysis.builds:
        yield (build, old, new, percent(old / previous if previous else None),
               percent(new / current if current else None))


def render_text(analysis):
    lines = summary(analysis)
    for title, labels, _ in DIMENSIONS:
        columns = ("Previous build",) if title == "Commands" else ()
        lines.extend(("", title, " | ".join((*labels, *HEADERS, *columns))))
        for key, result in analysis.dimensions[title]:
            extra = (build_comparison(analysis, key),) if columns else ()
            lines.append(" | ".join((*key, *comparison_cells(result), *extra)))
    lines.extend(("", "Client builds (previous → current)"))
    lines.extend(f"{build}  {change(old, new)} commands · {change(old_share, new_share)}"
                 for build, old, new, old_share, new_share in build_rows(analysis))
    if analysis.tails:
        lines.extend(("", "Land and refresh p99 tails"))
        lines.extend(f"{op} {p99}ms · {joined}/{n} joined · {phase_text(phases, PHASES)}"
                     for op, p99, n, joined, phases in analysis.tails)
    lines.extend(("", "Slowest 10 commands (network timings can overlap)"))
    for row in analysis.slowest:
        lines.append(f"{slow_label(row)} · {joined_label(row)}")
        lines.append(f"  Client {phase_text(row, CLIENT_PHASES)}")
        for call in row["calls"]:
            lines.append(f'  Request {call["seq"]} {call["project"]} {call["kind"]} {call["outcome"]} · '
                         + phase_text(call, PHASES))
    return "\n".join(lines) + "\n"


def table(headers, rows):
    def line(tag, cells):
        return "<tr>" + "".join(f"<{tag}>{escape(str(cell))}</{tag}>" for cell in cells) + "</tr>"
    return ("<section><table><thead>" + line("th", headers) + "</thead><tbody>"
            + "".join(line("td", row) for row in rows) + "</tbody></table></section>")


def render_html(analysis, yesterday, today):
    lines = ["""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>Mochi telemetry</title>
<style>
body{font:15px system-ui,sans-serif;margin:2rem auto;max-width:96rem;padding:0 1rem;color:#182127}
h2{margin-top:2rem}table{width:100%;border-collapse:collapse;text-align:left;font-variant-numeric:tabular-nums}
th,td{padding:.35rem .6rem;border-bottom:1px solid #d5dde0;vertical-align:top}
th{background:#ebf1f2}summary{font-weight:600;cursor:pointer}details{border-bottom:1px solid #d5dde0;padding:.6rem 0}
section{overflow:auto}nav,form{display:flex;flex-wrap:wrap;gap:.6rem 1rem;margin:.6rem 0}input{max-width:15rem}
</style><h1>Mochi telemetry</h1>
<nav aria-label="Time windows"><a href="?since=15m">Last 15 min</a>
<a href="?since=1h">Last hour</a><a href="?since=release">Since last release</a>""",
             f'<a href="?since={yesterday}&amp;until={today}">Yesterday UTC</a></nav>',
             """<form method="get"><label>Start <input name="since" required placeholder="2026-12-30T14:00Z"></label>
<label>End <input name="until" required placeholder="2026-12-30T15:00Z"></label><button>Compare UTC range</button></form>"""]
    lines.extend(f"<p>{escape(line)}</p>" for line in summary(analysis))
    lines.append("<p>Previous → current. Regressions require 20 samples per window, at least 20% and 200 ms more latency, or 5 percentage points more errors.</p>")
    for title, labels, _ in DIMENSIONS:
        lines.append(f"<h2>{title}</h2>")
        columns = ("Previous build",) if title == "Commands" else ()
        lines.append(table((*labels, *HEADERS, *columns), (
            (*key, *comparison_cells(result), *((build_comparison(analysis, key),) if columns else ()))
            for key, result in analysis.dimensions[title]
        )))
    lines.extend(("<h2>Client builds</h2>",
                  table(("Build", "Previous count", "Current count", "Previous share", "Current share"),
                        build_rows(analysis))))
    if analysis.tails:
        lines.extend(("<h2>Land and refresh p99 tails</h2>",
                      table(("Command", "p99 ms", "At or above p99", "With primary request", "Total measured phases"),
                            ((op, p99, n, joined, phase_text(phases, PHASES))
                             for op, p99, n, joined, phases in analysis.tails))))
    lines.append("<h2>Slowest 10 commands</h2><p>Client network timings sum across requests and can overlap. Dashes indicate unmeasured phases.</p>")
    for row in analysis.slowest:
        lines.extend((f"<details><summary>{escape(slow_label(row))}</summary>",
                      f"<p>{escape(joined_label(row))}</p>",
                      table(CLIENT_PHASES.values(), [phase_cells(row, CLIENT_PHASES)]),
                      table(("Request", "Project", "Kind", "Outcome", *PHASES.values()),
                            ((call["seq"], call["project"], call["kind"], call["outcome"],
                              *phase_cells(call, PHASES)) for call in row["calls"])),
                      "</details>"))
    return "\n".join(lines) + "\n"


def alert_lines(analysis):
    start = utc(analysis.window.start)
    end = utc(analysis.window.end)
    for (op,), comparison in analysis.dimensions["Commands"]:
        flags = [flag for flag in comparison.regressions() if flag in {"p99", "errors"}]
        if flags:
            old, now = comparison.previous, comparison.current
            yield (f"MOCHI_TELEMETRY_ALERT op={op} start={start} end={end} "
                   f"triggers={','.join(flags)} samples={old.count}->{now.count} "
                   f"p99_ms={old.quantiles[-1]}->{now.quantiles[-1]} "
                   f"error_rate={percent(old.rate)}->{percent(now.rate)}")


class Handler(BaseHTTPRequestHandler):
    def setup(self):
        self.request.settimeout(5)
        super().setup()

    def do_GET(self):
        url = urlsplit(self.path)
        if url.path != "/telemetry/window":
            self.send_error(404)
            return
        now = int(datetime.now(timezone.utc).timestamp())
        today = datetime.fromtimestamp(now, timezone.utc).date()
        yesterday = today - timedelta(days=1)
        try:
            fields = parse_qs(url.query, keep_blank_values=True, strict_parsing=True, max_num_fields=2)
            if fields.keys() - {"since", "until"} or any(len(v) != 1 or not v[0] for v in fields.values()):
                raise ValueError("Choose one time window")
            options = {key: values[0] for key, values in fields.items()}
            window = select_window(now, **options, release=self.server.release)
            page = render_html(read_analysis(window, self.server.db, now), yesterday, today).encode()
        except (ValueError, OverflowError) as error:
            self.send_error(400, str(error))
            return
        except (OSError, sqlite3.Error, RuntimeError) as error:
            print(error, file=sys.stderr)
            self.send_error(503, "Telemetry unavailable")
            return
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(page)))
        self.send_header("Cache-Control", "private, no-store")
        self.end_headers()
        self.wfile.write(page)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--since", help="Duration (15m, 1h, 1d), release, or ISO timestamp. Default 1h")
    mode.add_argument("--alerts", action="store_true", help="Emit alerts for the last complete UTC quarter-hour")
    mode.add_argument("--serve", type=int, metavar="PORT", help="Serve the private page on loopback")
    parser.add_argument("--until", help="Exclusive ISO timestamp, default now")
    parser.add_argument("--db", type=Path, default=DB)
    parser.add_argument("--release-marker", type=Path, default=RELEASE)
    args = parser.parse_args()
    if args.until and (args.serve is not None or args.alerts):
        parser.error("--until applies to report windows only")
    now = int(datetime.now(timezone.utc).timestamp())
    try:
        if args.serve is not None:
            with HTTPServer(("127.0.0.1", args.serve), Handler) as server:
                server.db, server.release = args.db, args.release_marker
                server.serve_forever()
        elif args.alerts:
            end = now - now % ALERT_SECONDS
            result = read_analysis(Window(end - ALERT_SECONDS, end), args.db, now)
            for line in alert_lines(result):
                print(line)
        else:
            window = select_window(now, since=args.since, until=args.until, release=args.release_marker)
            print(render_text(read_analysis(window, args.db, now)), end="")
    except (OSError, OverflowError, sqlite3.Error, RuntimeError, ValueError) as error:
        parser.exit(1, f"telemetry: {error}\n")


if __name__ == "__main__":
    main()
