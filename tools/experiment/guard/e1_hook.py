#!/usr/bin/env python3
"""Claude Code hooks and status line for E1's claude harness (installed root-owned in
/etc/mochi-evals next to vcs_guard.py; the same in every arm's settings). They act only when
E1_RUN is set (the launch command sets it), and never block anything.

  e1_hook.py session   SessionStart: on a fresh start logs `spawned` (agent, session,
                       transcript) through <run>/bin/event, which sets the run running.
  e1_hook.py stop      Stop: logs `turn_end` (agent, session, said: DONE / IDLE / "", the last
                       assistant text's tail), the driver's "last event" for completion.
  e1_hook.py status    statusLine: prints a short line, and appends the account's usage
                       (rate_limits.seven_day / five_hour used_percentage, the /usage figures)
                       and the session's cost to <run>/usage.jsonl when they change or every
                       15 s; meter.py turns it into the run's share of the weekly maximum.
"""
import json, os, pathlib, re, subprocess, sys, time

MODE = sys.argv[1] if len(sys.argv) > 1 else ""
try:
    ev = json.load(sys.stdin)
except Exception:
    ev = {}
RUN = os.environ.get("E1_RUN")
RD = pathlib.Path(RUN) if RUN else None
cwd = ev.get("cwd") or (ev.get("workspace") or {}).get("current_dir") or os.getcwd()
ws = pathlib.Path(cwd).name


def event(name, **kw):
    if not RD or not (RD / "bin" / "event").exists():
        return
    args = [f"{k}={v}" for k, v in kw.items()]
    subprocess.run([str(RD / "bin" / "event"), name, f"ws={ws}", *args], cwd=cwd,
                   env=dict(os.environ, E1_RUN=str(RD)), capture_output=True, timeout=20)


def last_text(path):
    """The last assistant message's text in a transcript."""
    try:
        lines = pathlib.Path(path).read_text(errors="ignore").splitlines()[-400:]
    except Exception:
        return ""
    for line in reversed(lines):
        try:
            r = json.loads(line)
        except Exception:
            continue
        m = r.get("message") or {}
        if r.get("type") == "assistant" and m.get("role") == "assistant":
            t = "".join(b.get("text", "") for b in m.get("content") or [] if isinstance(b, dict) and b.get("type") == "text")
            if t.strip():
                return t
    return ""


if MODE == "session":
    if ev.get("source", "startup") == "startup":
        event("spawned", agent=ws, harness="claude", session=ev.get("session_id", ""),
              transcript=ev.get("transcript_path", ""))
    else:
        event("session_start", agent=ws, source=ev.get("source", ""), session=ev.get("session_id", ""))
elif MODE == "stop":
    text = ev.get("last_assistant_message") or last_text(ev.get("transcript_path", ""))
    # the prompts end a turn with a bare DONE / IDLE: count it only as the message's last word
    # ("... so I'm not saying DONE yet" must not count; the dry run had one)
    last = re.sub(r"[\s.!*`_>]+$", "", text)
    said = "DONE" if re.search(r"(^|\n)\W*DONE$", last) else "IDLE" if re.search(r"(^|\n)\W*IDLE$", last) else ""
    event("turn_end", agent=ws, session=ev.get("session_id", ""), said=said,
          tail=re.sub(r"\s+", " ", text)[-160:])
elif MODE == "status":
    rl = ev.get("rate_limits") or {}
    row = {"session": ev.get("session_id", ""), "ws": ws,
           "seven_day": (rl.get("seven_day") or {}).get("used_percentage"),
           "seven_day_resets": (rl.get("seven_day") or {}).get("resets_at"),
           "five_hour": (rl.get("five_hour") or {}).get("used_percentage"),
           "cost_usd": (ev.get("cost") or {}).get("total_cost_usd")}
    if RD and RD.is_dir():
        last = RD / ".usage-last" / (row["session"] or "none")
        try:
            prev = json.loads(last.read_text())
        except Exception:
            prev = {}
        key = (row["seven_day"], row["five_hour"])
        if key != tuple(prev.get("key", [None, None])) or time.time() - prev.get("t", 0) > 15:
            try:
                last.parent.mkdir(exist_ok=True)
                with open(RD / "usage.jsonl", "a") as f:
                    f.write(json.dumps({"ts": int(time.time() * 1000), **row}) + "\n")
                last.write_text(json.dumps({"key": list(key), "t": time.time()}))
            except OSError:
                pass
    wk = f" · week {row['seven_day']:g}%" if isinstance(row["seven_day"], (int, float)) else ""
    print(f"E1 {RD.name if RD else '-'} {ws}{wk}")
sys.exit(0)
