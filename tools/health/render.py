#!/usr/bin/env python3
"""The page and the daily text.

With tens to hundreds of projects a list of all of them is not something anyone
reads, so the default is PROBLEMS ONLY plus totals: a project appears in the
summary when something happened that someone would act on, and the rest are one
counted line. `--all` overrides it.

A project counts as having a problem when, that day, it refused a landing, hit a
cap, refused a request for a reason other than an unknown route, main was red, or
its p95 for a kind an agent waits on crossed `slow_ms`.

Privacy: `page()` takes the names a public artefact may carry and renders every
other project as `(private)`. The health page is written under its own private
directory regardless -- this is the second line of defence, not the first.
"""
import html

WAITED_ON = ("agent:land", "agent:resolve", "agent:status", "agent:refresh",
             "agent:workspace-new", "status", "status-basis")


def problems(day, slow_ms=30000):
    """Why this project-day is worth reading, as a list of short strings."""
    out = []
    plans = day.get("plan_stalls")
    if plans:
        out.append("plan stall samples %(samples)d, maxima selected attempt %(elapsed_ms)d ms, "
                   "slow plans %(slow_plans)d, slow children %(slow_children)d" % plans)
    stalls = day.get("writer_stalls")
    if stalls:
        out.append("writer stall samples %(samples)d, maxima writer %(writer_ms)d ms, "
                   "phase %(phase_ms)d ms, queued %(queued)d, oldest wait %(oldest_ms)d ms"
                   % stalls)
    if day["landings"]["refused"]:
        out.append("%d landing(s) refused" % day["landings"]["refused"])
    caps = sum(day["cap_reasons"].values())
    if caps:
        out.append("%d separate cap diagnostic(s)" % caps)
    real = {k: v for k, v in day["refusals"].items() if k not in ("http-404", "unknown-route")}
    if real:
        out.append("refusals: " + ", ".join("%s x%d" % kv for kv in sorted(real.items())))
    if day.get("main_red_minutes"):
        out.append("main red %d min" % day["main_red_minutes"])
    slow = [(k, v["p95_ms"]) for k, v in day["kinds"].items()
            if k in WAITED_ON and (v.get("p95_ms") or 0) >= slow_ms]
    for k, p95 in sorted(slow, key=lambda kv: -(kv[1] or 0)):
        # Round the upper bound upward, including overflow samples.
        out.append("%s p95 <=%ds" % (k, (p95 + 999) // 1000))
    return out


def summary_text(days, reports=None, slow_ms=30000, show_all=False):
    """The short daily text: the projects worth acting on, then the totals."""
    lines, quiet = [], 0
    tot = {"requests": 0, "committed": 0, "refused": 0, "404": 0, "projects": set()}
    for d in days:
        tot["requests"] += d["requests"]
        tot["committed"] += d["landings"]["committed"]
        tot["refused"] += d["landings"]["refused"]
        tot["404"] += d.get("http_404", 0)
        tot["projects"].add(d["project"])
        ps = problems(d, slow_ms)
        if not ps and not show_all:
            quiet += 1
            continue
        lines.append("%s  %s  (%d requests, %d landings)"
                     % (d["day"], d["project"], d["requests"], d["landings"]["committed"]))
        for p in ps:
            lines.append("    " + p)
        if not ps:
            lines.append("    nothing to act on")
    head = ["Mochi health: %d project-day(s) across %d project(s); %d requests, "
            "%d landings committed, %d refused, %d unknown-route 404s"
            % (len(days), len(tot["projects"]), tot["requests"], tot["committed"],
               tot["refused"], tot["404"])]
    if quiet:
        head.append("%d project-day(s) with nothing to act on (use --all to list them)" % quiet)
    out = head + [""] + (lines or ["nothing to act on."])
    if reports is not None:
        out += ["", "mochi-report files: %d collected, %d source(s), %d unreachable"
                % (reports.get("count", 0), len(reports.get("sources", [])),
                   len(reports.get("unreachable", [])))]
        for u in reports.get("unreachable", []):
            out.append("  unreachable: %s" % u["origin"])
    return "\n".join(out) + "\n"


def page(days, reports, generated, public=None, slow_ms=30000):
    """One self-contained private page. `public` is the names it may carry."""
    def nameof(p):
        return p if (public is None or p in public) else "(private)"
    secs = []
    for d in days:
        ps = problems(d, slow_ms)
        rows = "".join(
            "<tr><td>%s</td><td>%d</td><td>%s</td><td>%s</td><td>%s</td></tr>"
            % (html.escape(k), v["count"], v["p50_ms"], v["p95_ms"], v["max_ms"])
            for k, v in sorted(d["kinds"].items(), key=lambda kv: -kv[1]["count"])[:12])
        secs.append(
            "<section><h2>%s &middot; %s</h2>%s"
            "<p class=k>%d requests &middot; landings %d committed / %d refused &middot; "
            "concurrent requests p95 %s, max %s &middot; 404s %d</p>"
            "<table><thead><tr><th>kind</th><th>count</th><th>p50 ms</th><th>p95 ms</th>"
            "<th>max ms</th></tr></thead><tbody>%s</tbody></table>"
            "<p class=k>p50 and p95 use bucket upper bounds. Overflow uses the observed maximum.</p>"
            "<p class=u>%s</p></section>"
            % (html.escape(d["day"]), html.escape(nameof(d["project"])),
               ("<p class=p>" + html.escape("; ".join(ps)) + "</p>") if ps else "",
               d["requests"], d["landings"]["committed"], d["landings"]["refused"],
               d["queue_depth"]["p95"], d["queue_depth"]["max"], d.get("http_404", 0),
               rows, html.escape(d.get("unknown_note", ""))))
    rep = ""
    if reports is not None:
        rep = ("<section><h2>mochi-report files (private)</h2><p class=k>%d collected, "
               "%d unreachable</p></section>"
               % (reports.get("count", 0), len(reports.get("unreachable", []))))
    return """<!doctype html><meta charset=utf-8><title>Mochi health</title>
<style>
:root{color-scheme:light dark}
body{font:14px/1.5 system-ui,sans-serif;margin:2rem auto;max-width:62rem;padding:0 1rem}
h1{font-size:1.3rem} h2{font-size:1rem;margin:1.4rem 0 .2rem}
table{border-collapse:collapse;width:100%%;margin:.4rem 0}
th,td{text-align:left;padding:.2rem .5rem;border-bottom:1px solid #8884}
td:not(:first-child),th:not(:first-child){text-align:right}
.k{color:#8a8a8a;margin:.2rem 0}.u{color:#a0702a;margin:.2rem 0}
.p{color:#c0392b;margin:.2rem 0;font-weight:600}
section{overflow-x:auto}
</style>
<h1>Mochi health <span class=k>&mdash; private; never under the public forge tree</span></h1>
<p class=k>generated %s</p>
%s%s
""" % (html.escape(generated), "".join(secs), rep)
