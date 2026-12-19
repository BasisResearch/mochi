#!/usr/bin/env python3
"""Gather every agent's mochi-report file into one private list.

`mochi-report` writes one JSON line per report to
~/.local/state/mochi-reports/reports.jsonl ON THE MACHINE THE AGENT RAN ON, so
the fleet's reports are scattered: the Framework, the Air, the MBP, aws-dev and
the box each hold their own. This merges whatever it is given.

PRIVATE. Reports quote whatever an agent pasted -- paths, store contents, a
refusal's full text -- so the output never goes under the public forge tree
(/var/www/mochi). `mochi_health.py` writes it beside the health page under
/srv/mochi-health, which is not served publicly.

Hosts it cannot reach are a reported fact, not a silent gap: `--from` entries
that fail are listed under `unreachable` with the error, so a collection that
covers four hosts out of five says so. From p6c's session the Framework and the
box are reachable; the Air, the MBP and aws-dev answer "Permission denied
(publickey)" and are not resolvable from the box (board C27-D-boxaccess), so
their files are supplied with `--drop-in` by someone who can read them.

Usage:
  collect_reports.py --out reports.json
      [--local PATH]... [--from HOST:PATH]... [--drop-in DIR]...
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys


def read_lines(text):
    out = []
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            out.append(json.loads(line))
        except ValueError:
            out.append({"_unparsed": line})
    return out


def fingerprint(rec):
    """Identity of a report, so the same file collected twice is not two reports.
    Reports carry no id, so this is the content itself."""
    return hashlib.sha256(
        json.dumps(rec, sort_keys=True, ensure_ascii=False).encode("utf-8")).hexdigest()


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--local", action="append", default=[])
    ap.add_argument("--from", dest="remote", action="append", default=[],
                    help="HOST:PATH, read over ssh with BatchMode")
    ap.add_argument("--drop-in", action="append", default=[],
                    help="a directory of reports.jsonl files someone else collected")
    a = ap.parse_args(argv)

    reports, sources, unreachable = [], [], []

    def take(origin, text):
        recs = read_lines(text)
        for r in recs:
            r.setdefault("_origin", origin)
        reports.extend(recs)
        sources.append({"origin": origin, "reports": len(recs)})

    default_local = os.path.expanduser("~/.local/state/mochi-reports/reports.jsonl")
    for p in (a.local or ([default_local] if os.path.exists(default_local) else [])):
        try:
            with open(p, encoding="utf-8") as f:
                take("local:" + p, f.read())
        except OSError as e:
            unreachable.append({"origin": "local:" + p, "error": str(e)})

    for spec in a.remote:
        host, _, path = spec.partition(":")
        path = path or "~/.local/state/mochi-reports/reports.jsonl"
        try:
            r = subprocess.run(
                ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", host,
                 "cat " + path],
                capture_output=True, text=True, timeout=120)
            if r.returncode != 0:
                unreachable.append({"origin": spec,
                                    "error": (r.stderr or "exit %d" % r.returncode).strip()[:300]})
            else:
                take(spec, r.stdout)
        except Exception as e:                       # a host that is simply not there
            unreachable.append({"origin": spec, "error": str(e)[:300]})

    for d in a.drop_in:
        try:
            names = sorted(os.listdir(d))
        except OSError as e:
            unreachable.append({"origin": "drop-in:" + d, "error": str(e)})
            continue
        for n in names:
            p = os.path.join(d, n)
            if os.path.isfile(p):
                try:
                    with open(p, encoding="utf-8") as f:
                        take("drop-in:" + p, f.read())
                except OSError as e:
                    unreachable.append({"origin": "drop-in:" + p, "error": str(e)})

    seen, unique = set(), []
    for r in reports:
        fp = fingerprint({k: v for k, v in r.items() if k != "_origin"})
        if fp in seen:
            continue
        seen.add(fp)
        unique.append(r)

    out = {"private": True,
           "note": "agent-filed mochi reports; not for the public forge tree",
           "count": len(unique), "sources": sources, "unreachable": unreachable,
           "reports": unique}
    with open(a.out, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
        f.write("\n")
    os.chmod(a.out, 0o600)
    print("collected %d report(s) from %d source(s); %d unreachable -> %s"
          % (len(unique), len(sources), len(unreachable), a.out))
    for u in unreachable:
        print("  unreachable: %s: %s" % (u["origin"], u["error"].splitlines()[0][:120]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
