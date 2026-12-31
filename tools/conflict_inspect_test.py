#!/usr/bin/env python3
"""`mochi conflict inspect`: what a worker that lost the race should look at.

Private stores only, through the coordination_test fixtures: the archived stale landing,
resolved by Phone. In one history the resolution dropped the archived edit, in the other a
later landing did. Inspecting names that change and what became of the files since, and
never claims an edit was preserved without the events that would show it.
"""
import argparse
from pathlib import Path
import tempfile

import coordination_test as ct


def frozen(c):
    claims = c.store / ".mochi/conflict-claims"
    return c.durable(), ct.stamp(c.ws("right")), claims.read_bytes() if claims.exists() else None


def lose(c, dropped_by):
    """The archived edit loses to Phone. Returns the resolving change number."""
    if dropped_by == "resolver":
        c.edit("Phone", "base\n")
    done = c.resolve("Phone")
    assert done["committed"], done
    if dropped_by == "later":
        c.call("workspace", "new", "Next", "--base", "head")
        c.edit("Next", "base\n")
        c.call("land", "Next")
    return done["change"]


def behaviour(lane, m, d, seed):
    for dropped_by in ("resolver", "later"):
        with ct.fixture(lane, m, d, seed) as c:
            early = c.conflict("inspect", "right", [c.l], expect=(6,))
            assert early["status"] == "open" and "handoff" not in early, early
            assert early["owner"] is None and early["remaining"], early
            # A peer's lease is reported, and inspecting never changes it.
            held = c.conflict("claim", "Phone", [c.l])
            for w in ("right", "Phone"):
                seen = c.conflict("inspect", w, [c.l], expect=(6,))
                assert seen["status"] == "open" and "token" not in seen, seen
                assert (seen["owner"], seen["expires_at"]) == ("Phone", held["expires_at"]), seen
            c.conflict("release", "Phone", [c.l])
            change = lose(c, dropped_by)
            before = frozen(c)
            for w in ("right", "Email"):
                r = c.conflict("inspect", w, [c.l], expect=(5,))
                assert r["status"] == "already_resolved" and not r["committed"], r
                assert r["reconciliation"] and len(r["handoff"]) == 1, r
                h = r["handoff"][0]
                assert h["change"] == change and h["workspace"] == "Phone", h
                assert h["ids"] == [c.l] and h["parents"], h
                assert [x["status"] for x in h["at_resolution"]] == ["uncertain"], h
                assert h["landed_after"] == (dropped_by == "later"), h
                assert set(h["changed_after"]) <= set(ct.KEYS), h
            assert c.conflict("inspect", "right", ["L99999999"], expect=(1,))["status"] == "unknown"
            assert before == frozen(c), "inspect changed the store, claims or workspace"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mochi", type=Path, default=ct.BIN / "mochi")
    ap.add_argument("--mochid", type=Path, default=ct.BIN / "mochid")
    ap.add_argument("--lanes", nargs="+", default=["local", "local-mapped", "serve"])
    a = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="mochi-inspect-seed-") as tmp:
        seed = ct.seed_store(Path(tmp), a.mochi, a.mochid)
        for lane in a.lanes:
            behaviour(lane, a.mochi, a.mochid, seed)
            print("PASS", lane, flush=True)


if __name__ == "__main__":
    main()
