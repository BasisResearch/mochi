#!/usr/bin/env python3
"""Measure one run. Read only OpenCode JSONL and the corresponding Mochi event journal."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import statistics


def records(path):
    with open(path) as source:
        for i, line in enumerate(source, 1):
            if not line.strip():
                continue
            try:
                yield json.loads(line)
            except ValueError:
                raise ValueError(f"{path} line {i}: expected JSONL") from None


def busy(intervals):
    total = end = 0
    for lo, hi in sorted(intervals):
        if hi < lo:
            raise ValueError("negative duration")
        total += max(0, hi - max(end, lo))
        end = max(end, hi)
    return total


def counters(steps):
    totals = Counter(dict(steps=0, step_ms=0, tools=0, tool_busy_ms=0, input=0,
                          output=0, reasoning=0, cache_read=0, cache_write=0, total=0))
    spans = []
    for start, end, tokens, actions in steps:
        cache = tokens["cache"]
        totals.update(steps=1, step_ms=end-start, tools=len(actions), input=tokens["input"],
                      output=tokens["output"], reasoning=tokens.get("reasoning", 0),
                      cache_read=cache["read"], cache_write=cache.get("write", 0), total=tokens["total"])
        spans.extend((a["start"], a["end"]) for a in actions)
    totals["tool_busy_ms"] = busy(spans)
    return dict(totals)


def steps_for(path):
    """One worker per log. Never charge a partial step or guess missing usage."""
    active = None
    for event in records(path):
        kind = event["type"]
        part = event.get("part", {})
        if kind == "step_start":
            if active is not None:
                raise ValueError(f"{path}: overlapping steps")
            active = event["timestamp"]
            actions = []
        elif kind == "tool_use":
            if active is None:
                raise ValueError(f"{path}: tool outside a step")
            actions.append(action(part))
        elif kind == "step_finish":
            if active is None or event["timestamp"] < active:
                raise ValueError(f"{path}: invalid step boundary")
            yield active, event["timestamp"], part["tokens"], actions
            active = None
        elif kind == "error":
            raise ValueError(f"{path}: OpenCode reported an error")
    if active is not None:
        raise ValueError(f"{path}: incomplete step")


DIRECT = re.compile(r"(?:[\w./-]*/)?(?:mochi\s+|bin/)(land|resolve|refresh|conflicts|fresh|"
                    r"conflict\s+(?:claim|renew|release|status|wait))\b([^;&|<>$\x60()\n]*)")
TEST = re.compile(r"\b(?:pytest|unittest|cargo test|go test|npm test|lake (?:build|test)|make test)\b")


def action(part):
    state = part["state"]
    a = dict(start=state["time"]["start"], end=state["time"]["end"], ids=set(), kind="other")
    output = state.get("output") or ""
    a["notices"] = re.findall(r"(?m)^(L[0-9]+) already resolved by change ([0-9]+)\.", output)
    if part["tool"] in ("edit", "write", "apply_patch"):
        a["kind"] = "edit"
    elif part["tool"] == "read":
        a["kind"] = "read"
    elif part["tool"] == "bash":
        command = state["input"]["command"].strip().removesuffix("2>&1").strip()
        direct = DIRECT.fullmatch(command)
        if direct:
            a["kind"] = " ".join(direct[1].split())
            a["ids"] = set(re.findall(r"\b[FL][0-9]+\b", direct[2]))
            a["command"] = True
            for line in output.splitlines():
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                if not isinstance(r, dict) or "ok" not in r:
                    continue
                a["status"] = r.get("status")
                a["failed"] = r["ok"] is False
                a["unknown"] = str(r.get("error", "")).startswith("unknown conflict ")
                break
        else:
            a["mixed_resolve"] = bool(re.search(r"(?:^|[;&|])\s*(?:[\w./-]*/)?(?:mochi\s+|bin/)resolve\s+[FL]\d+", command))
            if TEST.search(command):
                a["kind"] = "test"
            elif command.startswith("diff "):
                a["kind"] = "diff"
    return a


def worker(path, names, events):
    steps = list(steps_for(path))
    if not steps:
        raise ValueError(f"{path}: no complete steps")
    # The event's resolved list is authoritative. Never treat a request's IDs as a receipt.
    receipts = [e for e in events if e.get("event") == "resolve" and e.get("resolved")]
    lands = [e for e in events if e.get("event") == "land" and "conflicted" in e.get("flags", [])]
    windows = []
    for land in lands:
        if land["workspace"] not in names:
            continue
        seed = f"L{land['change']}"
        close = next((e for e in receipts if e["ts"] >= land["ts"] and seed in e["resolved"]), None)
        if close and close["workspace"] not in names:
            windows.append(dict(seed=seed, start=land["ts"], closed=close["ts"],
                                change=close["change"], ids=close["resolved"], end=steps[-1][1]))

    commands = defaultdict(list)
    counts = Counter(resolve_calls=0, repeated_resolve_calls=0, mixed_shell_with_resolve=0,
                     closed_retry=0, closed_noop=0, contended_resolve=0, candidate_edits_after_closure=0)
    seen = set()
    actions = sorted((a for s in steps for a in s[3]), key=lambda a: a["start"])
    for a in actions:
        op, ids = a["kind"], a["ids"]
        if a.get("mixed_resolve"):
            counts["mixed_shell_with_resolve"] += 1
        if a.get("command"):
            commands[op].append(a["end"]-a["start"])
        if op == "resolve" and ids:
            counts["resolve_calls"] += 1
            if ids & seen:
                counts["repeated_resolve_calls"] += 1
            seen.update(ids)
            # Old clients said 'unknown conflict'. Count only a confirmed, fully
            # closed set with no intervening conflicted landing (file IDs recur).
            historical = any(e["ts"] < a["start"] and ids <= set(e["resolved"]) and not any(
                e["ts"] <= land["ts"] <= a["start"] for land in lands) for e in receipts)
            if a.get("status") == "already_resolved":
                a["kind"] = "closed_retry" if a.get("failed") else "closed_noop"
            elif historical and a.get("failed") and a.get("unknown"):
                a["kind"] = "closed_retry"
            elif a.get("status") == "contended":
                a["kind"] = "contended_resolve"
            if a["kind"] != op:
                counts[a["kind"]] += 1
        for window in windows:
            noticed = (window["seed"], str(window["change"])) in a["notices"]
            ack = ids.intersection(window["ids"]) and (
                a["kind"] in {"closed_retry", "closed_noop"} or a.get("status") == "already_resolved")
            if (noticed or ack) and a["end"] >= window["closed"]:
                window["end"] = min(window["end"], a["end"])

    buckets = {label: [] for label in ("blocked_attempt", "candidate_before_or_crossing_closure",
        "candidate_after_closure", "test_or_mixed_test", "status_or_wait", "other_including_review")}
    for step in steps:
        start, end, _, calls = step
        kinds = {a["kind"] for a in calls}
        possible = [w for w in windows if w["start"] <= start and end <= w["end"]]
        for a in calls:
            if a["kind"] == "edit" and any(w["closed"] <= a["start"] < w["end"] for w in windows):
                counts["candidate_edits_after_closure"] += 1
        if "test" in kinds:
            label = "test_or_mixed_test"
        elif kinds and kinds <= {"closed_retry", "contended_resolve"}:
            label = "blocked_attempt"
        elif kinds and kinds <= {"closed_noop", "conflict status", "conflicts", "conflict wait"}:
            label = "status_or_wait"
        elif possible and kinds and kinds <= {"edit", "read", "fresh", "diff"}:
            label = ("candidate_after_closure" if any(w["closed"] <= start for w in possible)
                     else "candidate_before_or_crossing_closure")
        else:
            label = "other_including_review"
        buckets[label].append(step)
    return dict(all=counters(steps), attempts=dict(counts), windows=windows,
                by_step={name: counters(rows) for name, rows in buckets.items()},
                command_ms={k:dict(count=len(v), total=sum(v), median=statistics.median(v), max=max(v))
                            for k,v in commands.items()})


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--events", type=Path, required=True, help="store .mochi/events.jsonl")
    ap.add_argument("--worker", action="append", required=True, metavar="WORKSPACE[,ALIAS...]=LOG")
    args = ap.parse_args()
    events = sorted(records(args.events), key=lambda e:e["ts"])
    result, used, seen = {}, set(), set()
    for spec in args.worker:
        names, _, path = spec.partition("=")
        names = names.split(",")
        if not path or not all(names) or used.intersection(names) or Path(path).resolve() in seen:
            ap.error("supply unique workspace names and a log per worker")
        used.update(names)
        seen.add(Path(path).resolve())
        result[names[0]] = worker(path, names, events)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
