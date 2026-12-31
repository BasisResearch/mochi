#!/usr/bin/env python3
"""C31-R-wsnew-span: `workspace new` must name the whole time it spends.

Run with --mochi CLIENT --mochid SERVER (or MOCHI and MOCHID). Uses only a
private loopback daemon and a temporary store.

Production's request line for kind=agent:workspace-new carried queue_ms,
dispatch_ms and plan_ms and nothing else, leaving about 1.8 s of a 4.8 s
request (p95 8.2 s, max 18.3 s on 2026-12-23) under no phase at all, so there
was no way to tell the daemon's own post-plan work from the socket write of a
multi-megabyte reply. Every phase of the request must have a name, or the next
agent profiling this path starts where I did.

Cases report every failure and run every case, rather than aborting at the
first (C31-R-statements-across-runs).
"""
import argparse
import json
import os
from pathlib import Path
import re
import signal
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / "spec/.lake/build/bin"
# Phases the request line may carry. The sum must account for `ms`.
PHASES = ("queue_ms", "dispatch_ms", "plan_ms", "wait_ms", "replan_ms", "commit_ms",
          "acts_ms", "send_ms", "wal_ms", "actions_ms", "rows_ms", "publish_ms")
# The parts of a request no phase can cover: accepting the connection, reading
# and decoding the body, and the journal line itself. Over loopback with a small
# store that remainder is about 1 ms, so this is 50x headroom and still tight
# enough that dropping a phase from the line fails here.
SLACK_MS = 50
# What the dispatch of a workspace new may spend on a production-sized audit
# log, as a MULTIPLE of what this machine takes to read and parse that same log
# in this process right now (`parse_yardstick`). An absolute millisecond budget
# cannot survive a shared box: with 16 CPU hogs on 12 cores the same unchanged
# daemon dispatched in 850-1020 ms against a 600 ms budget, which is how 2209
# and 2214 went red (639 ms and 680 ms) and took the release lane with them.
# Measured either side of that load swing, min of three checkouts over min of
# the yardstick: 402/252 = 1.60 quiet, 850/584 = 1.46 under the hogs. The ratio
# is steady because both terms are the same work on the same starved CPU, while
# the absolute figure moved 2.1x. A second parse of the log doubles the
# numerator alone and lands at 2.9-3.2, so this sits between the two with about
# a third of headroom on each side.
DISPATCH_PARSE_RATIO = 2.2
# How many times the yardstick reads the log, so it lasts long enough to span
# scheduling quanta: one pass is ~22 ms here and samples that short can finish
# inside a single slice and miss the contention entirely, where twelve passes
# measured 252 ms with a 2% spread quiet and tracked the hogs faithfully.
YARDSTICK_PASSES = 12
# What serving the manifest may cost: it is the rows the daemon already holds.
ROWS_BUDGET_MS = 400

FAILED = []


def case(name, thunk):
    try:
        thunk()
    except AssertionError as e:
        FAILED.append(name)
        print("FAIL: %s: %s" % (name, e))
    except Exception as e:                      # a broken case is a failure, not a crash
        FAILED.append(name)
        print("FAIL: %s: %s: %s" % (name, type(e).__name__, e))
    else:
        print("ok: %s" % name)


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def wait_for(probe, seconds, label):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        value = probe()
        if value:
            return value
        time.sleep(.002)
    raise AssertionError("timeout waiting for " + label)


def _nat(b, i):
    """BCodec.encNatB: 7 bits a byte, low group first, 0x80 continues."""
    v = shift = 0
    while True:
        x = b[i]
        i += 1
        v |= (x & 0x7f) << shift
        if x < 128:
            return v, i
        shift += 7


def dictionary(raw):
    """The (url, base, {path: bytes}) a .mochi/status-basis holds.

    Decoding it here is deliberate: the two paths that can write this file
    (the checkout's own bytes, and the canonical /api/cli/basis/N) agree on
    every entry but not on their ORDER -- the canonical one is sorted by path,
    the derived one follows the checkout. `pack`/`unpack` key on the path
    (`PathCache.firstMap`), so order cannot be observed; the mapping can, and
    that is what this compares. A format change makes `consumed` disagree with
    the file's length and fails here loudly rather than silently passing.
    """
    ln, i = _nat(raw, 0)
    url = raw[i:i + ln].decode("utf8", "replace")
    i += ln
    base, i = _nat(raw, i)
    count, i = _nat(raw, i)
    out = {}
    for _ in range(count):
        parts = []
        nc, i = _nat(raw, i)
        for _ in range(nc):
            ln, i = _nat(raw, i)
            parts.append(raw[i:i + ln].decode("utf8", "replace"))
            i += ln
        ln, i = _nat(raw, i)
        out["/".join(parts)] = raw[i:i + ln]
        i += ln
    check(i == len(raw), "status-basis did not decode: %d of %d bytes" % (i, len(raw)))
    check(len(out) == count, "duplicate paths in a dictionary of %d" % count)
    return url, base, out


class Fixture:
    def __init__(self, root, client, server):
        self.root, self.client, self.server = root, client, server
        self.env = dict(PATH=os.environ["PATH"], LC_ALL="C", NO_PROXY="*", no_proxy="*",
                        HOME=str(root), TMPDIR=str(root), CURL_HOME=str(root),
                        XDG_CONFIG_HOME=str(root), MOCHI_TOKEN=os.urandom(16).hex(),
                        MOCHI_TYPED_RESOLVE="0", MOCHI_DISK_FLOOR="0",
                        MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1", MOCHI_RESOLVE_RETRY="0",
                        LEAN_NUM_THREADS="2")
        (root / "token").write_text(self.env["MOCHI_TOKEN"])
        (root / ".curlrc").write_text('header = "Authorization: Bearer ' +
                                      self.env["MOCHI_TOKEN"] + '"\n')
        self.store, self.work, seed = (root / k for k in ("store", "work", "seed"))
        for path in (self.store, self.work, seed):
            path.mkdir()
        # Enough bytes that a reply worth sending is actually sent.
        (seed / "head.txt").write_text("original\n")
        for i in range(24):
            (seed / f"file{i}.txt").write_text("".join(f"line {j}\n" for j in range(512)))
        for args in (["init"], ["snapshot", "--agent", "seed", str(seed)]):
            subprocess.run([client, *args], cwd=self.store, env=self.env, check=True,
                           capture_output=True, timeout=30)

    def log(self):
        return self.logfile.read_text(errors="replace")

    def ws(self, name):
        return self.work / "ws" / name

    def start(self):
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        self.url = f"http://127.0.0.1:{port}"
        self.logfile = self.root / "daemon.log"
        with self.logfile.open("wb") as log:
            # The same engine production runs: --hot --footprint.
            self.proc = subprocess.Popen(
                [self.server, "serve", "--hot", "--footprint", "--port", str(port),
                 "--private", "--token-file", self.root / "token", "--plan-pool", "2"],
                cwd=self.store, env=self.env, stdout=log, stderr=subprocess.STDOUT,
                start_new_session=True)
        wait_for(lambda: self.proc.poll() is None
                 and f"ready on 127.0.0.1:{port}" in self.log(), 30, "loaded daemon")

    def stop(self):
        try:
            os.killpg(self.proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        self.proc.wait(timeout=5)

    def run(self, *args, timeout=120):
        p = subprocess.run([self.client, *args, "--remote", self.url], cwd=self.work,
                           env=self.env, capture_output=True, text=True, timeout=timeout)
        check(p.returncode == 0, (args, p.returncode, (p.stdout + p.stderr)[-400:]))
        return p.stdout + p.stderr

    def get(self, path):
        """A raw authenticated GET, for routes the client does not drive yet."""
        req = urllib.request.Request(self.url + path,
                                     headers={"Authorization": "Bearer " + self.env["MOCHI_TOKEN"]})
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            return e.code, e.read()

    def project_id(self):
        """What the daemon says its project is, asked directly."""
        req = urllib.request.Request(self.url + "/api/project",
                                     headers={"Authorization": "Bearer " + self.env["MOCHI_TOKEN"]})
        with urllib.request.urlopen(req, timeout=30) as r:
            return r.read().decode("utf8", "replace").strip()

    def land(self, ws, agent, intent):
        """Exit 3 is a flagged (conflicted) landing, which this gate wants."""
        p = subprocess.run([self.client, "land", "--agent", agent, "--intent", intent, ws,
                            "--remote", self.url], cwd=self.work, env=self.env,
                           capture_output=True, text=True, timeout=180)
        check(p.returncode in (0, 3), (ws, p.returncode, (p.stdout + p.stderr)[-300:]))
        return p.returncode

    def requests(self, kind=None):
        rows = []
        for line in self.log().splitlines():
            if "mochid: request id=" not in line:
                continue
            row = dict(f.split("=", 1) for f in line.split() if "=" in f)
            if kind is None or row.get("kind") == kind:
                rows.append(row)
        return rows


def tree_of(root):
    """Every tracked file's bytes, so two checkouts can be compared exactly."""
    out = {}
    for q in sorted(root.rglob("*")):
        if q.is_file() and ".mochi" not in q.relative_to(root).parts:
            out[str(q.relative_to(root))] = q.read_bytes()
    return out


def rows_entries(raw):
    """Every row in a manifest as path -> whether it carries text ids.

    A row is (inode, path components, Option ids); `Option` is a tag byte, 0 for
    none and 1 followed by the payload. The ids are what decide whether a path
    can be held: `heldPaths` requires `some ids` on this base's side, and a
    line-conflicted file's row carries none, because its ids are
    `flatFileRd R c f` and `flattenOrd` answers none for a zombie graph, for one
    with no total order, and for one that fails its rank and chain checks.
    """
    base, i = _nat(raw, 0)
    count, i = _nat(raw, i)
    out = {}
    for _ in range(count):
        _inode, i = _nat(raw, i)          # the row leads with its inode
        nc, i = _nat(raw, i)
        parts = []
        for _ in range(nc):
            ln, i = _nat(raw, i)
            parts.append(raw[i:i + ln].decode("utf8", "replace"))
            i += ln
        tag = raw[i]
        i += 1
        if tag == 1:
            n, i = _nat(raw, i)
            for _ in range(n):
                _, i = _nat(raw, i)
        out["/".join(parts)] = (tag == 1)
    check(i == len(raw), "rows did not decode: %d of %d bytes" % (i, len(raw)))
    return base, out


def rows_header(raw):
    """A rows packet's change number and row count, without its ids."""
    base, i = _nat(raw, 0)
    count, i = _nat(raw, i)
    return base, count


def parse_yardstick(path, passes=None):
    """How long THIS machine takes, right now, to read and parse `path`.

    The reference the dispatch budget is measured against. It is deliberately
    the same work the daemon's reservation check does -- read the audit log and
    parse every line -- in this process, so that CPU starvation, page-cache
    state and the file's own size all move the reference and the measurement
    together. Minimum of three, because a scheduling spike can only ever make a
    sample slower, so the fastest is the least polluted estimate.
    """
    passes = YARDSTICK_PASSES if passes is None else passes
    best = None
    for _ in range(3):
        start = time.monotonic()
        for _ in range(passes):
            with open(path) as fh:
                for line in fh:
                    if line.strip():
                        json.loads(line)
        ms = (time.monotonic() - start) * 1000
        best = ms if best is None else min(best, ms)
    return best


def audit_log(pairs, pad):
    """An audit log of production's shape: ~2.2 KB a line, a new and an rm each."""
    out = []
    for i in range(pairs):
        for event in ("workspace_new", "workspace_rm"):
            out.append(json.dumps({"ts": 1000 + i, "event": event, "workspace": "old%d" % i,
                                   "note": "x" * pad}, separators=(",", ":")))
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mochi", default=os.environ.get("MOCHI", str(BIN / "mochi")))
    ap.add_argument("--mochid", default=os.environ.get("MOCHID", str(BIN / "mochid")))
    a = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="wsnew-phase-") as tmp:
        fx = Fixture(Path(tmp), a.mochi, a.mochid)
        fx.start()
        try:
            first_out = fx.run("workspace", "new", "w1", "--base", "head")
            rows = fx.requests("agent:workspace-new")
            # C31-R-wsnew-basis: the checkout already carries the base, so the
            # 11 MB /api/cli/basis/N GET must not happen at all.
            basis_after_new = len(fx.requests("status-basis"))
            # C31-R-wsnew-span: the server's identity was asked for twice, once to
            # guard the command and once to record it, each a fresh HTTPS connection.
            projects_after_new = len(fx.requests("project"))
            # C31-R-wsnew-delta: the manifest a client diffs against, for the base
            # this checkout is on.
            at = int((fx.ws("w1") / ".mochi/base").read_text().strip())
            rows_code, rows_body = fx.get("/api/cli/rows/%d" % at)
            absent_code, absent_body = fx.get("/api/cli/rows/99")
            recorded = (fx.ws("w1") / ".mochi/project").read_text().strip() \
                if (fx.ws("w1") / ".mochi/project").exists() else None
            served = fx.project_id()
            cache = fx.ws("w1") / ".mochi/status-basis"
            derived = cache.read_bytes() if cache.exists() else None
            # Make the client take its old path for the same workspace and base:
            # with no cache, status primes it from the canonical endpoint.
            cache.unlink(missing_ok=True)
            fx.run("workspace", "status", "w1")
            basis_after_status = len(fx.requests("status-basis"))
            canonical = cache.read_bytes() if cache.exists() else None
            # And the dictionary has to be usable, not merely equal: one edit,
            # and status must name that file and no other.
            (fx.ws("w1") / "file3.txt").write_text("edited by the gate\n")
            status_out = fx.run("workspace", "status", "w1")
            fx_rows_requests = fx.requests("rows")
        finally:
            fx.stop()

        def one():
            check(len(rows) == 1, "want one workspace-new request line, got %d" % len(rows))
            check(rows[0].get("outcome") == "answered", rows[0].get("outcome"))
        case("one answered workspace-new request", one)

        def named():
            check(rows, "no request line to read")
            r = rows[0]
            missing = [k for k in ("dispatch_ms", "plan_ms", "acts_ms", "send_ms", "reply_kb")
                       if k not in r]
            check(not missing, "request line has no %s: %r" % (", ".join(missing), r))
        case("the line names dispatch, plan, post-plan work and the socket write", named)

        def accounted():
            check(rows, "no request line to read")
            r = rows[0]
            total = int(r["ms"])
            named_ms = sum(int(r[k]) for k in PHASES if k in r)
            check(total - named_ms <= SLACK_MS,
                  "%d ms of %d ms under no phase (slack %d); phases %r"
                  % (total - named_ms, total, SLACK_MS,
                     {k: r[k] for k in PHASES if k in r}))
        case("the named phases account for the request's own ms", accounted)

        def sized():
            check(rows, "no request line to read")
            check(int(rows[0]["reply_kb"]) > 0, "a checkout reply of 0 KB: %r" % rows[0])
        case("the line reports the reply size", sized)

        def asked_once():
            check(projects_after_new == 1,
                  "the server's identity was asked for %d times in one command; it cannot "
                  "change under a running command" % projects_after_new)
        case("one command asks the server's identity once", asked_once)

        def still_recorded():
            check(recorded is not None, "the workspace recorded no project")
            check(recorded == served,
                  "the workspace recorded %r but the server serves %r" % (recorded, served))
        case("the workspace still records which project served it", still_recorded)

        def manifest_served():
            check(rows_code == 200, "rows for the checkout's own base: %d %r"
                  % (rows_code, rows_body[:160]))
            base, count = rows_header(rows_body)
            check(base == at, "rows are for change %d, not %d" % (base, at))
            files = int(re.search(r"with (\d+) files", first_out).group(1))
            check(count == files, "the manifest has %d rows for a checkout of %d files"
                  % (count, files))
        case("the manifest covers exactly the base's live files", manifest_served)

        def manifest_is_smaller():
            check(rows_code == 200 and rows, "no manifest or no request line")
            reply = int(rows[0]["reply_kb"]) * 1024
            check(len(rows_body) * 4 < reply,
                  "the manifest is %d B against a %d B checkout; it is meant to be the "
                  "small thing a client diffs against" % (len(rows_body), reply))
        case("the manifest is far smaller than the checkout it replaces", manifest_is_smaller)

        def manifest_budget():
            served = [r for r in fx_rows_requests if r.get("outcome") == "answered"]
            check(served, "no answered rows request")
            worst = max(int(r["ms"]) for r in served)
            check(worst <= ROWS_BUDGET_MS,
                  "serving the manifest took %d ms (budget %d); it is answered from the "
                  "rows the daemon already publishes" % (worst, ROWS_BUDGET_MS))
        case("the manifest is served from the published rows, not rebuilt", manifest_budget)

        def manifest_refuses_absent():
            check(absent_code == 409, "a change that is not on main: %d %r"
                  % (absent_code, absent_body[:160]))
            check(b"not on main" in absent_body, absent_body[:160])
        case("a change that is not on main is refused, not answered", manifest_refuses_absent)

        def no_round_trip():
            check(basis_after_new == 0,
                  "workspace new made %d status-basis request(s); the checkout it just "
                  "received is the base" % basis_after_new)
        case("workspace new does not re-fetch the base it was just sent", no_round_trip)

        def cached():
            check(derived is not None, "no .mochi/status-basis after workspace new")
            check(len(derived) > 0, "an empty status-basis cache")
        case("the checkout leaves a status basis behind", cached)

        def canonical_path_still_there():
            check(basis_after_status > basis_after_new,
                  "status did not prime from the canonical endpoint when the cache was gone")
            check(canonical is not None, "the canonical path left no cache")
        case("the canonical endpoint is still the fallback", canonical_path_still_there)

        def identical():
            check(derived is not None and canonical is not None, "a cache is missing")
            du, dn, dd = dictionary(derived)
            cu, cn, cd = dictionary(canonical)
            check((du, dn) == (cu, cn), "different url or base: %r vs %r" % ((du, dn), (cu, cn)))
            missing = sorted(set(cd) - set(dd))[:5]
            extra = sorted(set(dd) - set(cd))[:5]
            check(not missing and not extra,
                  "the checkout's dictionary is not the canonical path set: missing %r, extra %r"
                  % (missing, extra))
            wrong = [k for k in cd if cd[k] != dd[k]]
            check(not wrong, "%d path(s) carry different bytes, e.g. %r" % (len(wrong), wrong[:5]))
        case("the derived dictionary is the canonical one, entry for entry", identical)

        def usable():
            check("file3.txt" in status_out, "status did not name the edited file: %r"
                  % status_out[-300:])
            others = [k for k in range(24) if k != 3 and ("file%d.txt" % k) in status_out]
            check(not others, "status named files that were not edited: %r" % others)
        case("status reads the derived dictionary and names exactly the edit", usable)

    # A conflicted head is the case the derivation must refuse: the checkout writes
    # one side's bytes at the file's own path, so those bytes are not the base's.
    with tempfile.TemporaryDirectory(prefix="wsnew-conflict-") as tmp:
        fx = Fixture(Path(tmp), a.mochi, a.mochid)
        fx.start()
        try:
            for w in ("a", "b"):
                fx.run("workspace", "new", w, "--base", "head")
                (fx.ws(w) / "head.txt").write_text("side %s\n" % w)
            fx.land("a", "a", "one side")
            flagged = fx.land("b", "b", "the other side")
            before = len(fx.requests("status-basis"))
            fx.run("workspace", "new", "c", "--base", "head")
            sides = (fx.ws("c") / ".mochi/conflicts").exists()
            at_c = int((fx.ws("c") / ".mochi/base").read_text().strip())
            crows_code, crows_body = fx.get("/api/cli/rows/%d" % at_c)
            after = len(fx.requests("status-basis"))
            cached = (fx.ws("c") / ".mochi/status-basis").exists()
        finally:
            fx.stop()

        def conflicted_setup():
            check(flagged == 3, "the second landing was not flagged conflicted (exit %s)" % flagged)
            check(sides, "the checkout of a conflicted head wrote no .mochi/conflicts/")
        case("a conflicted head checks out with its sides", conflicted_setup)

        def manifest_serves_conflicted():
            # C31-R-rows-per-file: a conflict no longer refuses the whole manifest.
            # The old guard read `P.rows`, which is per CHANGE, so one conflicted
            # board file from 300 changes back disabled the delta for every base
            # and every agent.
            check(crows_code == 200,
                  "a main with one conflicted file refused the whole manifest (%d %r); the "
                  "property is per file, not per store" % (crows_code, crows_body[:120]))
        case("one conflicted file does not refuse the whole manifest", manifest_serves_conflicted)

        def conflicted_row_has_no_ids():
            check(crows_code == 200, "no manifest to inspect")
            _, entries = rows_entries(crows_body)
            check("head.txt" in entries,
                  "the conflicted path is not in the manifest: %r" % sorted(entries)[:6])
            check(entries["head.txt"] is False,
                  "the conflicted file's row carries ids, so heldPaths could hold it and a "
                  "delta would skip sending bytes the client does not have")
            clean = [p for p, has in entries.items() if has]
            check(clean, "no row in the manifest carries ids at all: %r" % sorted(entries)[:6])
        case("a conflicted file's row carries no ids, so it can never be held",
             conflicted_row_has_no_ids)

        def falls_back():
            check(after > before,
                  "a conflicted checkout kept its own bytes as the base dictionary "
                  "instead of asking the canonical endpoint")
            # The canonical endpoint refuses a conflicted numbered base, so no cache is
            # the correct outcome -- exactly what the unchanged path did.
            check(not cached, "a dictionary was cached for a conflicted base")
        case("a conflicted checkout takes the canonical path, not its own bytes", falls_back)

    # C31-R-wsnew-delta: a checkout made from what a local workspace already
    # holds must be the same tree, and must cost only what differs.
    with tempfile.TemporaryDirectory(prefix="wsnew-delta-") as tmp:
        fx = Fixture(Path(tmp), a.mochi, a.mochid)
        fx.start()
        try:
            fx.run("workspace", "new", "src", "--base", "head")
            kept = (fx.ws("src") / ".mochi/rows").exists()
            # move the head, so a delta has something in it
            (fx.ws("src") / "head.txt").write_text("moved by the gate\n")
            fx.land("src", "gate", "move the head")
            # naming no real workspace asks for the whole tree; without it a neighbour is reused
            fx.run("workspace", "new", "plain", "--base", "head", "--reuse", "absent")
            fx.run("workspace", "new", "reused", "--base", "head", "--reuse", "src")
            # a reuse with nothing to reuse from must fall back, not fail
            fx.run("workspace", "new", "nofrom", "--base", "head", "--reuse", "absent")
            delta_rows = {r["ws"]: r for r in fx.requests("agent:workspace-new")}
            plain_tree = tree_of(fx.ws("plain"))
            reused_tree = tree_of(fx.ws("reused"))
            nofrom_tree = tree_of(fx.ws("nofrom"))
        finally:
            fx.stop()

        def kept_manifest():
            check(kept, "a checkout kept no .mochi/rows to diff against later")
        case("a checkout keeps the manifest of its base", kept_manifest)

        def same_tree():
            check(reused_tree == plain_tree,
                  "a reused checkout is not the tree an ordinary one gives: %d files vs %d, "
                  "differing %r" % (len(reused_tree), len(plain_tree),
                                    [k for k in plain_tree
                                     if plain_tree.get(k) != reused_tree.get(k)][:5]))
        case("a reused checkout is byte-identical to an ordinary one", same_tree)

        def smaller_reply():
            check("reused" in delta_rows and "plain" in delta_rows, sorted(delta_rows))
            small = int(delta_rows["reused"]["reply_kb"])
            full = int(delta_rows["plain"]["reply_kb"])
            check(small * 2 < full,
                  "the delta reply was %d KB against a full checkout's %d KB; it is meant "
                  "to carry only what differs" % (small, full))
        case("a reused checkout is answered with only what differs", smaller_reply)

        def falls_back():
            check(nofrom_tree == plain_tree,
                  "a reuse with no manifest to reuse did not fall back to the whole tree")
        case("a reuse with nothing to reuse from falls back to the whole tree", falls_back)

    # The name-reservation check reads and parses the whole audit log on the
    # dispatch of every workspace new. On production's 13 MB, 6,021-line log that
    # was 746 ms (p50) of a budget of 5 s, because every line was parsed twice.
    with tempfile.TemporaryDirectory(prefix="wsnew-guard-") as tmp:
        fx = Fixture(Path(tmp), a.mochi, a.mochid)
        (fx.store / ".mochi/events.jsonl").write_text(audit_log(3000, 2100))
        audit_path = fx.store / ".mochi/events.jsonl"
        log_mb = audit_path.stat().st_size / 1048576
        # Read it once first so the comparison is not between a cold file and a
        # warm one, then take the reference with nothing else of ours running.
        parse_yardstick(audit_path, passes=1)
        yard_before = parse_yardstick(audit_path)
        fx.start()
        try:
            for w in ("g1", "g2", "g3"):
                fx.run("workspace", "new", w, "--base", "head")
            guard_rows = fx.requests("agent:workspace-new")
        finally:
            fx.stop()

        def guard_budget():
            check(len(guard_rows) == 3, "want three checkouts, got %d" % len(guard_rows))
            # The FASTEST checkout, not the slowest. A spike can only inflate a
            # sample, so the minimum is the least polluted estimate of what the
            # code costs; taking the worst of three made this a load detector,
            # and that is what went red on 2209 and 2214.
            best = min(int(r["dispatch_ms"]) for r in guard_rows)
            # The reference is taken on both sides of the checkouts and the
            # LARGER is used, so that load present while they ran is reflected
            # in it even if it has since cleared. The alternative biases towards
            # a false red, and a false red here stops every release.
            yard = max(yard_before, parse_yardstick(audit_path))
            ratio = best / yard
            check(ratio <= DISPATCH_PARSE_RATIO,
                  "dispatch spent %d ms on a %.1f MB audit log against a %d ms "
                  "parse of the same log on this machine (ratio %.2f, limit %.2f); "
                  "the reservation check is reading it more than once"
                  % (best, log_mb, yard, ratio, DISPATCH_PARSE_RATIO))
        case("the name-reservation check reads the audit log once", guard_budget)

    if FAILED:
        print("wsnew_phase_test: %d case(s) failed: %s" % (len(FAILED), ", ".join(FAILED)))
        return 1
    print("wsnew_phase_test: every case passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
