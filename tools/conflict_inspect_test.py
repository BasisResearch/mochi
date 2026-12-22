#!/usr/bin/env python3
"""`mochi conflict inspect`: what a worker that lost the race should look at.

Private stores only, through the coordination_test fixtures. Two histories end
with the loser's edit missing from head. In one the resolution dropped it, in
the other a later landing did. The ordinary receipt reports both the same way.

--pairs N adds a before/after benchmark. Latency is wall time of the client
process. Peak RSS is ru_maxrss of the client, and of the daemon with its reaped
planning children, taken when each exits. The fixtures disable CLI telemetry.
"""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess as sp
import sys
import tempfile
import time

import coordination_test as ct

RSS_UNIT = 1 if sys.platform == "darwin" else 1024
LANES = ["local", "local-mapped", "inetd", "loaded", "mapped"]


class Case(ct.Case):
    daemon_rss = 0

    def stop(self):
        if self.pid and self.pid.returncode is None:
            self.pid.kill()
            _, status, usage = os.wait4(self.pid.pid, 0)
            self.pid.returncode = os.waitstatus_to_exitcode(status)
            self.daemon_rss = max(self.daemon_rss, usage.ru_maxrss * RSS_UNIT)

    def measured(self, *args, expect=(0,)):
        cmd = [self.m, *args, "--json", *self.flags, *self.remote]
        with tempfile.TemporaryFile("w+") as out, tempfile.TemporaryFile("w+") as err:
            start = time.monotonic()
            p = sp.Popen(cmd, cwd=self.client, env=ct.ENV, stdout=out, stderr=err)
            _, status, usage = os.wait4(p.pid, 0)
            ms = (time.monotonic() - start) * 1000
            p.returncode = os.waitstatus_to_exitcode(status)
            out.seek(0), err.seek(0)
            text = out.read()
            assert p.returncode in expect, (self.lane, args, p.returncode, text, err.read())
        return json.loads(text), {"ms": round(ms, 2), "client_rss": usage.ru_maxrss * RSS_UNIT,
                                  "stdout_bytes": len(text.encode())}

    def frozen(self):
        claims = self.store / ".mochi/conflict-claims"
        return (self.durable(), ct.stamp(self.ws("Regex")),
                claims.read_bytes() if claims.exists() else None)

    def lose(self, dropped_by):
        """Regex loses to Phone. Returns the resolving change number."""
        if dropped_by == "resolver":
            self.edit("Phone", "base\n")
        done = self.resolve("Phone")
        assert done["committed"], done
        if dropped_by == "later":
            self.call("workspace", "new", "Next", "--base", "head")
            self.edit("Next", "base\n")
            self.call("land", "Next")
        return done["change"]


class fixture:
    def __init__(self, lane, m, d):
        self.args = lane, m, d

    def __enter__(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="mochi-inspect-")
        self.case = None
        try:
            self.case = Case(self.tmp.name, *self.args)
            self.case.setup()
            return self.case
        except BaseException:
            self.__exit__()
            raise

    def __exit__(self, *_):
        if self.case:
            self.case.stop()
        self.tmp.cleanup()


def behaviour(lane, m, d):
    for dropped_by in ("resolver", "later"):
        with fixture(lane, m, d) as c:
            early = c.conflict("inspect", "Regex", [c.l], expect=(6,))
            assert early["status"] == "open" and "handoff" not in early, early
            assert early["owner"] is None and early["remaining"], early
            # A peer's lease is reported, and inspecting never changes it.
            held = c.conflict("claim", "Phone", [c.l])
            for w in ("Regex", "Phone"):
                seen = c.conflict("inspect", w, [c.l], expect=(6,))
                assert seen["status"] == "open" and "token" not in seen, seen
                assert (seen["owner"], seen["expires_at"]) == ("Phone", held["expires_at"]), seen
            c.conflict("release", "Phone", [c.l])
            change = c.lose(dropped_by)
            before = c.frozen()
            retry = c.resolve("Regex", expect=(5,))
            assert "handoff" not in retry and "inspect" not in retry["message"], retry
            assert all(r["status"] == "missing" for r in retry["reconciliation"]), retry
            for ids in ([c.l], c.ids, [c.l, *c.ids]):
                r = c.conflict("inspect", "Regex", ids, expect=(5,))
                assert r["status"] == "already_resolved" and not r["committed"], r
                assert r["reconciliation"] and len(r["handoff"]) == 1, r
                h = r["handoff"][0]
                assert h["change"] == change and h["workspace"] == "Phone", h
                assert sorted(h["ids"]) == sorted(ids) and h["parents"], h
                rows = h["at_resolution"]
                assert {x["path"] for x in rows} == set(ct.KEYS), h
                if dropped_by == "resolver":
                    assert all(x["status"] == "missing" and x["delta"] for x in rows), h
                    assert h["changed_after"] == [] and h["landed_after"] == 0, h
                else:
                    assert all(x["status"] == "preserved" for x in rows), h
                    assert set(h["changed_after"]) == set(ct.KEYS) and h["landed_after"] == 1, h
            assert c.conflict("inspect", "Regex", ["L99999999"], expect=(1,))["status"] == "unknown"
            # A worker with no landing in this conflict still learns the change.
            other = c.conflict("inspect", "Email", [c.l], expect=(5,))["handoff"][0]
            assert other["change"] == change and other["at_resolution"][0]["status"] == "uncertain", other
            assert before == c.frozen(), "inspect changed the store, claims or workspace"


def sample(lane, m, d, prior):
    """Ordinary lost-race retry, then the way to see the resolution snapshot.
    Before: check out the numbered change. It leaves the comparison to do.
    After: inspect, which includes the comparison."""
    out = {}
    with fixture(lane, m, d) as c:
        change = c.lose("later")
        args = ["resolve", *c.ids, c.l, "--workspace", "Regex"]
        reply, out["retry"] = c.measured(*args, expect=(5,))
        if c.pid:
            c.stop()
            out["retry"]["daemon_rss"] = c.daemon_rss
            c.daemon_rss = 0
            c.start()
        if prior:
            _, out["handoff"] = c.measured("workspace", "new", "Probe", "--base", str(change))
        else:
            seen, out["handoff"] = c.measured("conflict", "inspect", c.l, "--workspace", "Regex", expect=(5,))
            assert seen["handoff"][0]["change"] == change
        c.stop()
        if c.pid:
            out["handoff"]["daemon_rss"] = c.daemon_rss
    return out, reply


def benchmark(lane, a):
    samples = {"before": [], "after": []}
    for i in range(a.pairs):
        replies = []
        for prior in ((True, False) if i % 2 == 0 else (False, True)):
            m, d = (a.before, a.before_daemon) if prior else (a.mochi, a.mochid)
            got, reply = sample(lane, m, d, prior)
            samples["before" if prior else "after"].append(got)
            replies.append(reply)
        # No extra bytes for anyone who does not ask.
        assert replies[0] == replies[1], ("ordinary receipt changed", replies)
    for name, xs in samples.items():
        print(json.dumps({"lane": lane, "condition": name, "samples": xs, "median": {
            op: {k: statistics.median(x[op][k] for x in xs) for k in xs[0][op]} for op in xs[0]}}), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mochi", type=Path, default=ct.BIN / "mochi")
    ap.add_argument("--mochid", type=Path, default=ct.BIN / "mochid")
    ap.add_argument("--before", type=Path)
    ap.add_argument("--before-daemon", type=Path)
    ap.add_argument("--lanes", nargs="+", choices=LANES, default=LANES)
    ap.add_argument("--pairs", type=int, default=0)
    a = ap.parse_args()
    if a.pairs and not (a.before and a.before_daemon):
        ap.error("--pairs needs --before and --before-daemon")
    for lane in a.lanes:
        behaviour(lane, a.mochi, a.mochid)
        print("PASS", lane, flush=True)
    for lane in a.lanes if a.pairs else []:
        benchmark(lane, a)


if __name__ == "__main__":
    main()
