#!/usr/bin/env python3
"""Write the Mochi forge site: a project list at `/` and each project at
`/<project>/` (docs/forge-ui-plan.md, docs/forge-design.md).

Every number and every list on the pages is a `mochi forge` answer, copied
verbatim into static files. This script runs the queries, colours each file's
lines with a real lexer (tools/forge_hl.py), and splits the answers into the
files the page fetches as it needs them. It computes no fact of its own, and
neither does the page.

With --cache a single mapped pass returns the site, histories and raw
files. Without a cache there are three forge queries per project:

    mochi forge site       changes, files, conflicts, blame, the tree, what
                           each change edited, landings with their flags,
                           declarations, the obligation queue and progress
    mochi forge histories-path  every directory's and file's landed changes (following each path)
    mochi forge raws       every live file's bytes

and writes:

    <project>/index.html           the page: changes, files, conflicts, the
                                   tree, histories, landings, obligations,
                                   progress
    <project>/blame/<path>.json    one file's provenance, fetched when it opens
    <project>/hl/<path>.json       its lines' colours, from a real lexer (and,
                                   for Markdown, its fenced blocks' colours)
    <project>/outline/<path>.json  its declarations, with `sorry` marks
    <project>/change/<id>.json     what one change edited
    <project>/reads/<id>.json      what one landing read (the page has only how many paths)
    <project>/raw/<path>           the file itself, byte for byte
    <project>/bundle.json          everything, for Download bundle and for the
                                   search box's line index
    <project>/workspaces.json      the workspaces the store knows, and the stale
                                   ones (`mochi workspace list --json`)
    <project>/summary.json         its entry on the index (for --listed)

so a page stays small however big the repository is. Serve the site over
http; browsers refuse `file://` fetches.

Usage:
    tools/forge_site.py OUT_DIR NAME=REPO [NAME=REPO ...] [options]

    --title TEXT       the site's name in the header (default "Mochi forge")
    --desc NAME=TEXT   a project's one-line description (default: from its README)
    --clone URL        the forge's clone URL, shown under the Code button
    --clone NAME=URL   a project's own clone URL (several projects on one server)
    --listed NAME=JSON list a project on the index without building it: JSON is the
                       summary.json an earlier build wrote in <project>/ (one
                       landing rebuilds one project and the index)
    --changes N        at most N `change/<id>.json` files (default all; 0 for none)
    --api URL          tell the page a live forge serves this base (C18 mochid)
    --api NAME=URL     a project's own live forge (its change pages load a file's hidden
                       lines from URL/api/forge/file-at/C/F to expand a diff's context)
    --raw-from NAME=DIR  read the project's raw file bytes from a numbered checkout at DIR
                       instead of `mochi forge raws`, which encodes every byte as a list
                       element and peaks at 12 GB on a 40 MB tree; falls back to `forge
                       raws` unless DIR holds every live path
    --daemon NAME=URL  read raws and histories from a project's running mochid (URL without
                       /api) when it is at the snapshot's state; otherwise from `mochi forge`
    --cache NAME=FILE  reuse mapped change, diff, file and read records across builds
                       (`mochi forge site-inc`), with lexer results at FILE.hl
    --no-blame         no blame files: no file view, no line search
    --no-raw           no raw files: a README's images will not load
    --sorry NAME=FILE  Lean's own report of the project's declarations that depend on
                       `sorryAx` (`leanfacts sorries`, published by mochi-statement-check).
                       Without it the page says sorries are not checked; text is never counted
    --disk NAME        build the project's answer with `mochi forge site-disk` (C16-R-disk): from
                       the store's mapped tables instead of loading it, so its memory follows
                       the largest file's history (Cove: under 1 GB, where loading needs 20 GB).
                       It prints the same bytes as `site --lines`; for a store it refuses (a
                       conflicted live file, or flags asked for without a kept table) the
                       build falls back to `site` / `site-inc`, and the page says so
    --replay-flags     with no flags table for all of main, compute the landings' flags by
                       replaying the whole store (default: the page then shows no landing
                       timeline; Cove's replay needs over 40 GB)

  MOCHI_CALL_CAP=SIZE (e.g. 20G) caps each mochi call's address space, so a call that
  outgrows it fails alone instead of taking the whole build (and its unit) down.
    --front NAME       the project whose README the index shows above the list, its
                       images from NAME/raw/ (default mochi; none if it has no README)

Environment: MOCHI_BIN (the mochi binary). Pygments gives the colours; without
it the files are plain and this script says so.
"""
import atexit
import contextlib
import hashlib
import json
import shutil
import sqlite3
from pathlib import Path
import os
import signal
import urllib.request
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import forge_hl  # noqa: E402

MOCHI = os.environ.get("MOCHI_BIN") or os.path.join(HERE, "..", "spec", ".lake", "build", "bin", "mochi")
VIEWER = os.path.join(HERE, "..", "viewer", "forge.html")
# where `mochi forge site --lines` writes its answer while the build reads it (removed after)
TMPDIR = os.environ.get("FORGE_TMP") or __import__("tempfile").gettempdir()

# The answer files `gather` is holding right now. One is about 1 GB for a large project, and on
# the server TMPDIR is a 63 GB RAM disk, so a leaked one is memory the box does not get back:
# enough of them filled /tmp and the statement checker then refused its checkout. `gather`
# removes its own however its block ends (its `finally`); this set covers what no `finally`
# reaches -- above all a signal killing the builder, since `mochi-mirror@NAME.service` is a
# `Type=oneshot` unit with no `TimeoutStartSec`, so systemd SIGTERMs the build when the
# default start timeout expires.
_HELD = set()
_SIGNALS_INSTALLED = False


def _hold_tmp(path):
    """Track one of gather's answer files, installing the signal handlers on first use."""
    global _SIGNALS_INSTALLED
    _HELD.add(path)
    if _SIGNALS_INSTALLED:
        return
    _SIGNALS_INSTALLED = True
    atexit.register(_drop_held)
    # SIGINT is left alone on purpose: its default raises KeyboardInterrupt, which gather's
    # `finally` already catches. These two just end the process, so they need the handler.
    for sig in (signal.SIGTERM, signal.SIGHUP):
        try:
            if signal.getsignal(sig) == signal.SIG_DFL:
                signal.signal(sig, _on_signal)   # never over an owner's own handler
        except (ValueError, OSError, AttributeError):
            pass                             # not the main thread, or no such signal here


def _drop_tmp(path):
    """Remove one answer file and stop tracking it."""
    _HELD.discard(path)
    try:
        if path.endswith(".assets"):
            shutil.rmtree(path)
        else:
            os.remove(path)
    except FileNotFoundError:
        pass


def _drop_held():
    for path in list(_HELD):
        _drop_tmp(path)


def _on_signal(sig, frame):
    """Remove the answer files, then die of the signal as if it had not been handled, so the
    caller still sees 128+sig and `mochi-after-land` reports a failed build."""
    _drop_held()
    signal.signal(sig, signal.SIG_DFL)
    os.kill(os.getpid(), sig)


def call_cap():
    """MOCHI_CALL_CAP (bytes, or with a K/M/G suffix) as a byte count, or None."""
    v = os.environ.get("MOCHI_CALL_CAP", "").strip().upper()
    if not v:
        return None
    mult = {"K": 1 << 10, "M": 1 << 20, "G": 1 << 30}.get(v[-1], 1)
    return int(v.rstrip("KMG")) * mult


def limit():
    """In the child, before exec: the address-space cap (see `call_cap`)."""
    cap = call_cap()
    if cap is not None:
        import resource
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))


def run_mochi(args, **kw):
    """One mochi call, under MOCHI_CALL_CAP if it is set."""
    return subprocess.run([MOCHI, *args], preexec_fn=limit, **kw)
PLACEHOLDER = '<script id="forge-data" type="application/json">null</script>'
MARKDOWN = re.compile(r"\.(md|markdown)$", re.I)
README_NAMES = ("README.md", "Readme.md", "readme.md", "README", "README.markdown")


def forge(repo, *q):
    """One `mochi forge` query, parsed as standard JSON."""
    out = run_mochi(["forge", *q], cwd=repo, capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit(f"mochi forge {' '.join(q)} in {repo}: {out.stderr.strip()}")
    return json.loads(out.stdout)


def fetch(url, q):
    """One forge answer from a running mochid (`URL/api/forge/Q`), or None on any failure."""
    try:
        with urllib.request.urlopen(f"{url}/api/forge/{q}", timeout=120) as r:
            return json.loads(r.read())
    except Exception:
        return None


def daemon_reads(url, changes, qs):
    """`raws` and `histories` from the project's mochid instead of loading the store again (C27-R:
    2.1 s and 0.3 s on Cove, against 72 s and 20 GB for a local `mochi forge raws`). The site is
    built from a snapshot of the store; the daemon serves the live one. Its answers are used only
    if its change list is the snapshot's both before and after they are fetched (the store only
    grows, so the state did not move in between); otherwise None, and the caller asks `mochi forge`."""
    if fetch(url, "changes") != {"changes": changes}:
        return None
    got = {q: fetch(url, q) for q in qs}
    if any(v is None for v in got.values()) or fetch(url, "changes") != {"changes": changes}:
        return None
    return got


def raw_from_tree(tree, paths):
    """Every live file's bytes read from a NUMBERED CHECKOUT, not from `forge raws`.

    C31-R-forge-raws-memory. `raws` encodes each byte of each live file as its own list
    element (`Forge/Api.lean`'s `bytesOut : List Nat`, over a `Bytes` that is already a
    cons list), and the whole tree in one answer. Measured on a clone of the live store:
    39.9 MB of file content across 4,412 files becomes a 12,055 MB peak -- about 302
    bytes of heap per source byte -- and all of it exists only so these bytes can be
    written to `out/raw/<path>`. The daemon route this function replaces is supposed to
    avoid the local load, but on the box it does not: `forge:raws` there is refused at the
    120 s read cap (`kind=forge:raws ms=120025 outcome=refused:soft-time`), `fetch`
    returns None, and the build falls back to the local 14 GB path on EVERY landing
    (`mochi-mirror@mochi.service: 12min 19s CPU, 14G memory peak`).

    A checkout of the same change holds exactly those bytes, on disk, for about 40 MB.
    The caller passes the directory and the live paths the bundle names; this returns
    their bytes, or None if any one of them is missing, so a mismatched or partial tree
    falls back to the old path rather than publishing a hole. Being NUMBERED is what
    makes it safe: the change is immutable, where the daemon's live state moves under
    the build, which is why its own check fails so often.
    """
    if not tree or not os.path.isdir(tree):
        return None
    root = os.path.realpath(tree)

    def inside(q):
        r = os.path.realpath(q)
        return r == root or r.startswith(root + os.sep)

    out = {}
    for path in paths:
        f = os.path.join(tree, path)
        # A SYMLINKED file's bytes are its TARGET PATH, which is what the store holds and
        # what `raws` answers for it -- not the bytes of the file it points at. Reading it
        # with `readlink`, not `open`, is therefore both the correct answer and the only
        # one available: `isfile` follows the link, so a link that dangles or leaves the
        # tree looked like a missing file, this returned None for the WHOLE tree, and
        # every build fell onto `forge raws`. That is how kensa came to OOM: 37 of its
        # 2,077 live files are links and 20 of those dangle, so the checkout route never
        # once held, and the 19,928 MB fallback ran on every landing against a 16 GB cap
        # (C31-R-forge-raws-memory, 2026-12-26). Checked on kensa at change 658: all
        # 2,077 files, links included, are byte-identical to what `forge raws` answers.
        # The link's own place must still be in the tree (a `..` in the path escapes it);
        # where it POINTS does not have to be, because nothing there is read.
        if os.path.islink(f):
            if not inside(os.path.dirname(f)):
                return None
            try:
                out[path] = os.readlink(f).encode()
            except OSError:
                return None
            continue
        # Refuse anything that is not a plain file inside the tree: a path that escapes
        # the checkout is not this file's bytes.
        if not os.path.isfile(f) or not inside(f):
            return None
        try:
            with open(f, "rb") as fh:
                out[path] = fh.read()
        except OSError:
            return None
    return out


def read_report(path):
    """The JSON at `path`, or None (no report, so nothing is claimed)."""
    try:
        with open(path or os.devnull, encoding="utf-8") as f:
            return json.loads(f.read() or "null")
    except (OSError, ValueError) as e:
        print(f"note: no sorry report: {e}")
        return None


def path_str(p):
    return "/".join(p) if isinstance(p, list) else p


def first_sentence(text, cap=150):
    """One line: the first sentence, or a whole-word cut if that is too long.
    Never ends mid-word, and says so with an ellipsis when it had to cut."""
    for i in range(len(text) - 1):
        if text[i] == "." and (text[i + 1] == " " or i == len(text) - 2):
            if text[i - 3:i].lower() in ("e.g", "i.e") or text[i - 1].isupper():
                continue                       # an abbreviation, not a full stop
            return text[:i + 1]
    if text.endswith("."):
        return text
    if len(text) <= cap:
        return text
    return text[:cap].rsplit(" ", 1)[0] + "…"


def readme_desc(blame):
    """A one-line description for the project card: the first sentence of the
    first prose line of the README. It is quoted from the forge's blame
    answer, not computed: the only judgement is skipping headings, badges,
    HTML and link-only lines, and stopping at the first full stop."""
    for name in README_NAMES:
        b = blame.get(name)
        if not b or not b.get("hunks"):
            continue
        for h in b["hunks"]:
            for ln in h["lines"]:
                t = ln["text"].strip()
                if not t or t[0] in "#<>|-*=!`" or t.startswith("[!["):
                    continue
                if not any(c.isalpha() for c in t):
                    continue
                return first_sentence(t)
    return ""


class Diffs:
    """The answer's diffs, one JSON line per landed change in a file mochi wrote
    (`mochi forge site --lines`): read one line at a time, never all at once.
    The file is `gather`'s, so `items()` is only good inside its block; the ids
    and the count are in memory and outlive it."""

    def __init__(self, path):
        self.path = path
        self.keep = None                     # the change ids to write, or None for all
        self.ids = []
        with open(path, "rb") as f:
            f.readline()
            for line in f:
                self.ids.append(self.change_id(line))

    @staticmethod
    def change_id(line):
        # Forge.Site emits the numeric change first. Avoid decoding the
        # entire diff (sometimes tens of MB) to find its filename.
        m = re.match(rb'\{"change":([0-9]+),', line)
        return m[1].decode() if m else str(json.loads(line)["change"])

    def __len__(self):
        return len(self.ids) if self.keep is None else len(self.keep)

    def encoded(self):
        with open(self.path, "rb") as f:
            f.readline()
            for line in f:
                cid = self.change_id(line)
                if self.keep is None or cid in self.keep:
                    yield cid, line.rstrip(b"\n")

    def items(self):
        for cid, line in self.encoded():
            yield cid, json.loads(line)


def site_answer(repo, flags, cache, tmp, disk=False):
    """`mochi forge site --lines` (or `site-inc --lines` with a cache file, or `site-disk --lines`
    with `disk`) into the file `tmp`: the answer's head, with the diffs left in `tmp` (`Diffs`),
    or None if it failed."""
    if disk:
        q = ["site-disk"] + ([] if flags else ["--no-flags"]) + ["--lines"]
    else:
        q = ["site"] if cache is None else ["site-inc"]
    if not disk and not flags:
        q.append("--no-flags")
    if not disk:
        q.append("--lines")
    if cache is not None and not disk:
        if os.path.exists(cache):
            q += ["--cache", os.path.abspath(cache)]
        q += ["--cache-out", os.path.abspath(cache), "--assets-out", os.path.abspath(tmp + ".assets")]
    with open(tmp, "wb") as out:
        r = run_mochi(["forge", *q], cwd=repo, stdout=out, stderr=subprocess.PIPE)
    if r.stderr:
        print(r.stderr.decode(errors="replace").rstrip(), file=sys.stderr)
    if r.returncode != 0:
        return None, r.returncode
    with open(tmp, encoding="utf-8") as f:
        head = json.loads(f.readline())
    return head, 0


@contextlib.contextmanager
def gather(repo, name, change_cap=-1, keep_blame=True, keep_raw=True, daemon=None, cache=None,
           replay=False, disk=False, raw_tree=None):
    """Every answer one project needs, and a note of anything skipped, as a context manager.

    The answer's diff lines stay in a temp file the caller reads one at a time (`Diffs`), so
    they are the block's to use and not the block's to keep: the file is removed when the block
    ends, whether it returns, raises, exits, or the builder is killed (see `_HELD`). Use it as
    `with gather(...) as got:` and read `got["diffs"]` inside the block; everything else in
    `got` is in memory and outlives it."""
    tmp = os.path.join(TMPDIR, f"site-{os.getpid()}-{name}.jsonl")
    _hold_tmp(tmp)
    if cache is not None:
        os.mkdir(tmp + ".assets", 0o700)
        _hold_tmp(tmp + ".assets")
    try:
        yield _gather(repo, name, tmp, change_cap, keep_blame, keep_raw, daemon, cache,
                      replay, disk, raw_tree)
    finally:
        _drop_tmp(tmp)
        if cache is not None:
            _drop_tmp(tmp + ".assets")


def _gather(repo, name, tmp, change_cap, keep_blame, keep_raw, daemon, cache, replay, disk,
            raw_tree=None):
    """gather's answers, with the diff lines left in the file `tmp` its caller owns."""
    notes = []
    # The landings' flags come from mochid's kept table (.mochi-flags) when it is for all of
    # main; `--no-flags` never replays the store. Only with --replay-flags is a store without
    # such a table replayed (every op with its past), and if that fails or does not fit
    # under MOCHI_CALL_CAP, the answer without flags.
    code = None
    s = None
    if disk:
        # `site-disk` takes the flags from the kept table as `site --no-flags` does
        s, code = site_answer(repo, False, None, tmp, disk=True)
        if s is None:
            notes.append(f"mochi forge site-disk refused this store (exit {code}); built by loading it")
    if s is None and replay:
        s, code = site_answer(repo, True, cache, tmp)
    if s is None:
        s, code2 = site_answer(repo, False, cache, tmp)
        if s is None:
            sys.exit(f"mochi forge site in {repo} failed (exit {code2})")
    if s.get("landings") is None:
        notes.append("landing flags not computed: no flags table for all of main" +
                     (f" and the full-store replay failed or did not fit (exit {code})" if replay
                      else " (--replay-flags replays the store)") +
                     "; the page shows no landing timeline")
    b = s["bundle"]
    # every path's full history (`histories-path`, C16-R-follow): a file deleted and created
    # again at a path keeps its earlier changes
    assets = Path(tmp + ".assets")
    split_assets = cache is not None and (assets / "histories").is_file()
    # The mapped renderer has the exact documents for this snapshot.
    # Never request raws from the daemon when using those or a checkout.
    qs = ["histories-path"] if raw_tree or not keep_raw else ["raws", "histories-path"]
    served = daemon_reads(daemon, b["changes"], qs) if daemon and not split_assets else None
    if daemon and not split_assets and served is None:
        notes.append(f"{daemon}: not at the snapshot's state or not reachable; raws and histories read locally")

    def ask(q):
        return served[q] if served and q in served else forge(repo, q)

    blame = {x["path"]: x for x in b["blames"]}
    if split_assets and keep_blame:
        for f in b["files"]:
            path = path_str(f["path"])
            row = (assets / (str(f["inode"]) + ".json")).read_bytes()
            blame[path] = json.loads(row) if path in README_NAMES else row
    if not keep_blame:
        notes.append("--no-blame: no file view and no line search")
        blame = {}
    raw = {}
    if keep_raw and split_assets:
        raw = {path_str(f["path"]): (assets / str(f["inode"])).read_bytes() for f in b["files"]}
    elif keep_raw:
        # EXACTLY the paths `raws` returns bytes for: `filesOut` marks each file clean
        # (`FileInfo.clean`, i.e. `(src.doc f).isSome`) and `raws` gives `None` for the
        # rest, so a conflicted file must not pick up a checkout's first side here.
        # `isinstance` because an answer whose shape we do not recognise must fall back,
        # not raise: `raw_from_tree` then sees an incomplete path set and returns None.
        live = [path_str(x["path"]) for x in (b.get("files") or [])
                if isinstance(x, dict) and x.get("clean") is True]
        from_tree = raw_from_tree(raw_tree, live) if raw_tree else None
        if from_tree is not None:
            raw = from_tree
            notes.append(f"raw bytes read from the checkout {raw_tree} ({len(raw)} file(s)), "
                         f"not from `forge raws`")
        else:
            if raw_tree:
                notes.append(f"{raw_tree}: not a complete checkout of this change; "
                             f"raw bytes read from `forge raws`")
            raw = {path_str(r["path"]): r["raw"] for r in ask("raws")["raws"]
                   if r["raw"] is not None}
    else:
        notes.append("--no-raw: no raw files, so README images will not load")
    # with --disk and no daemon at the snapshot's state, from the mapped tables too
    # (`histories-path-disk`: the same bytes, C16-R-disk S3)
    hq = "histories-path-disk" if disk and not served else "histories-path"
    history = json.loads((assets / "histories").read_bytes()) if split_assets else ask(hq)
    histories = {path_str(h["path"]): h["changes"] for h in history["histories"]}

    # what each change edited, one file each
    diffs = Diffs(tmp)
    if change_cap >= 0 and len(diffs) > change_cap:
        keep = sorted(diffs.ids, key=lambda k: -int(k))[:change_cap]
        notes.append(f"{len(diffs)} changes > --changes {change_cap}: "
                     f"older change pages show written keys only")
        diffs.keep = set(keep)

    # declarations, grouped by the file they live in
    outline = {}
    for d in s["decls"]:
        outline.setdefault(path_str(d["path"]), []).append(
            {"name": d["name"], "kind": d["kind"], "line": d["line"],
             "sorry": d["sorry"], "uses": len(d["uses"])})
    for rows in outline.values():
        rows.sort(key=lambda r: r["line"])

    # Read sets are fetched by the change page: they were 13.8 MB of mochi's 17.3 MB page
    # on 2026-12-29 (forge_page_size.sh keeps them, and anything like them, out of it).
    landings, reads = s["landings"], {}
    if landings is not None:
        reads = {str(x["change"]): x["reads"] for x in landings if x["reads"]}
        landings = [{**x, "reads": len(x["reads"])} for x in landings]

    readme = next((n for n in README_NAMES if n in blame), None)
    page = {
        "changes": {"changes": b["changes"]},
        "files": {"files": b["files"]},
        "conflicts": {"conflicts": b["conflicts"]},
        "blame": {readme: blame[readme]} if readme else {},
        "dirs": {d["dir"]: d for d in b.get("dirs", [])},
        "histories": histories,
        "landings": landings,
        "conflictSides": s["conflictSides"],
        "obligations": s["obligations"],
        "progress": s["progress"],
        "outlineCount": {p: len(rows) for p, rows in outline.items()},
        "sizes": {p: len(nums) for p, nums in raw.items()},
    }
    return {"page": page, "notes": notes, "cache": cache if split_assets else None, "desc": readme_desc(blame),
            "bundle": b if keep_blame else None, "blame": blame, "raw": raw,
            "diffs": diffs, "reads": reads, "outline": outline}


def dir_key(path):
    """`Forge.Site.dirKey`: the progress table's row for a path."""
    p = path.split("/")
    return "/".join(p[:3] if p[:2] == ["spec", "Mochi"] else p[:2])


def apply_sorries(got, report):
    """Replace the answer's `sorry` marks, which go by the word in the text, by Lean's
    report: {at, files, sorries: [{path, name, line, kind}]}, or None when there is none."""
    page = got["page"]
    rows = report["sorries"] if report else []
    seen = set(report["files"]) if report else set()
    lean = [path_str(f["path"]) for f in (page["files"]["files"] or [])]
    lean = [p for p in lean if p.endswith(".lean")]
    page["progress"]["sorryAt"] = report["at"] if report else None
    for d in page["progress"]["dirs"]:
        mine = [p for p in lean if dir_key(p) == d["dir"]]
        d["sorry"] = sum(dir_key(r["path"]) == d["dir"] for r in rows)
        d["unchecked"] = sum(p not in seen for p in mine)
    open_at = {(r["path"], r["name"]) for r in rows}
    for path, decls in got["outline"].items():
        for d in decls:
            d["sorry"] = (path, d["name"]) in open_at
    page["obligations"] = [o for o in page["obligations"] or []
                           if (path_str(o["path"]), o["decl"]) in open_at]


def write_json(dest, value):
    os.makedirs(os.path.dirname(os.path.abspath(dest)), exist_ok=True)
    with open(dest, "wb") as f:
        f.write(encoded(value))
    return os.path.getsize(dest)


def write_bytes(dest, data):
    os.makedirs(os.path.dirname(os.path.abspath(dest)), exist_ok=True)
    with open(dest, "wb") as f:
        f.write(data)
    return len(data)


# A page embeds a summary and its RECENT newest changes, in brief. The rest it fetches from
# part/ when a view needs it, in pieces: changes by BLOCK of ids, files by directory. mochi's
# page was 3.4 MB and the project list 2.7 MB on 2026-12-29 with it all inside
# (forge_page_size.sh keeps both small).
BLOCK, RECENT, INTENT = 100, 30, 300


def counts_of(page):
    """A project's numbers, for its tabs and its card in the project list."""
    cs, dirs = page["changes"]["changes"], page["progress"]["dirs"]
    files = page["files"]["files"]
    return {"changes": len(cs), "landed": sum(bool(c["landed"]) for c in cs),
            "last": max((c["id"] for c in cs), default=0),
            "files": None if files is None else len(files),
            "conflicts": sum(c["path"] is not None for c in page["conflicts"]["conflicts"]),
            "theorems": sum(d["theorems"] for d in dirs), "sorry": sum(d["sorry"] for d in dirs),
            "sorryAt": page["progress"].get("sorryAt"), "proofs": bool(dirs)}


def listing(e):
    """A project's entry in the project list, from its summary.json."""
    # a summary from before 2026-12-30 has the full lists in place of the counts
    return {**{k: e.get(k) for k in ("name", "title", "desc", "href", "agents")},
            "counts": e.get("counts") or counts_of(e)}


def brief(c):
    text = c.get("intent") or ""
    return {"id": c["id"], "agent": c.get("agent"), "landed": c["landed"], "deps": c["deps"],
            "keys": len(c["writes"]), "intent": text if len(text) <= INTENT else text[:INTENT] + "…"}


def split(page, coloured):
    """What the page embeds, and the files under part/ that hold the rest."""
    cs = sorted(page["changes"]["changes"], key=lambda c: c["id"])
    by_id = {c["id"]: c for c in cs}
    landings = page["landings"] or []
    flags = {str(x["change"]): fl for x in landings if (fl := [f for f in x["flags"] if f != "clean"])}
    files = page["files"]["files"] or []
    live = {path_str(f["path"]) for f in files}
    parts = {
        "flags": {"flags": flags},
        "paths": {"paths": sorted(live),
                  "conflicted": sorted(path_str(f["path"]) for f in files if not f.get("clean"))},
        "rest": {"conflictSides": page["conflictSides"], "obligations": page["obligations"],
                 "progress": {**page["progress"], "shell": [
                     f for f in page["progress"].get("shell") or [] if path_str(f["path"]) in live]}},
    }
    for c in cs:
        parts.setdefault(f"changes/{c['id'] // BLOCK}", {"changes": [], "landings": []})["changes"].append(c)
    for x in landings:
        parts.setdefault(f"changes/{x['change'] // BLOCK}", {"changes": [], "landings": []})["landings"].append(x)
    history, coloured = page["histories"], set(coloured)
    for name, d in page["dirs"].items():
        entries, last = d.get("entries"), history.get(name, [])[-1:]
        if entries is not None:
            entries = [dict(e) for e in entries]
            for e in entries:
                p = f"{name}/{e['name']}" if name else e["name"]
                ids = history.get(p, [])
                last += ids[-1:]
                e["last"] = ids[-1] if ids else None
                if not e["dir"]:
                    e.update(history=ids, size=page["sizes"].get(p), decls=page["outlineCount"].get(p, 0),
                             hl=p in coloured)
        parts["dir/" + (name + "/" if name else "") + "_dir"] = {
            "entries": entries, "history": history.get(name),
            "changes": [brief(by_id[i]) for i in sorted(set(last)) if i in by_id]}
    recent = cs[-RECENT:]
    embedded = {"counts": counts_of(page), "conflicts": page["conflicts"], "blame": page["blame"],
                "agents": agents_of(cs), "root": parts.get("dir/_dir"),
                "recent": {"changes": [brief(c) for c in recent],
                           "flags": {i: flags[i] for c in recent if (i := str(c["id"])) in flags}}}
    return embedded, parts


def agents_of(cs):
    return sorted({c["agent"] for c in cs if c.get("agent") and c.get("landed")})


def encoded(value):
    if isinstance(value, bytes):
        return value
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()


def write_bundle(dest, bundle, blame):
    # Use the renderer's already encoded hunks for the download too.
    with open(dest, "wb") as f:
        f.write(b"{")
        for i, (key, value) in enumerate(bundle.items()):
            if i:
                f.write(b",")
            f.write(encoded(key) + b":")
            if key == "blames":
                f.write(b"[")
                for j, row in enumerate(blame.values()):
                    if j:
                        f.write(b",")
                    f.write(encoded(row))
                f.write(b"]")
            else:
                f.write(encoded(value))
        f.write(b"}")
        return f.tell()


@contextlib.contextmanager
def colours(cache):
    """Memoize lexer output by path, bytes and highlighter version."""
    if not cache or not forge_hl.HAVE_PYGMENTS:
        yield None
        return
    import pygments
    version = hashlib.sha256(Path(forge_hl.__file__).read_bytes() + pygments.__version__.encode()).digest()
    with contextlib.closing(sqlite3.connect(cache + ".hl")) as db, db:
        db.execute("CREATE TABLE IF NOT EXISTS hl(path PRIMARY KEY, digest, answer)")
        db.execute("CREATE TEMP TABLE live(path PRIMARY KEY)")
        yield db, version
        db.execute("DELETE FROM hl WHERE path NOT IN (SELECT path FROM live)")


def highlight(path, data, memo):
    if memo:
        db, version = memo
        db.execute("INSERT INTO live VALUES (?)", (path,))
        digest = hashlib.sha256(version + data).digest()
        row = db.execute("SELECT answer FROM hl WHERE path=? AND digest=?", (path, digest)).fetchone()
        if row:
            return row[0]
    lines = forge_hl.tokenize(path, data)
    fenced = forge_hl.fences(data) if MARKDOWN.search(path) else {}
    answer = None
    if lines is not None or fenced:
        answer = encoded({"lines": lines, **({"fences": fenced} if fenced else {})})
    if memo:
        db.execute("INSERT OR REPLACE INTO hl VALUES(?,?,?)", (path, digest, answer))
    return answer


def write_files(out_dir, got):
    """The files the page fetches: blame, colours, outlines, change edits, raw
    bytes, the whole bundle, and part/ (`split`), whose embedded half is stats["page"]."""
    stats = {"raw": 0, "hl": 0, "plain": 0, "bundle": 0, "coloured": []}
    with colours(got.get("cache")) as memo:
        for path, nums in got["raw"].items():
            data = bytes(nums)
            stats["raw"] += write_bytes(os.path.join(out_dir, "raw", path), data)
            answer = highlight(path, data, memo)
            if answer is None:
                stats["plain"] += 1
            else:
                stats["coloured"].append(path)
                stats["hl"] += write_bytes(os.path.join(out_dir, "hl", path + ".json"), answer)
    for path, answer in got["blame"].items():
        write_json(os.path.join(out_dir, "blame", path + ".json"), answer)
    for path, rows in got["outline"].items():
        write_json(os.path.join(out_dir, "outline", path + ".json"), {"decls": rows})
    for cid, answer in got["diffs"].encoded():
        write_json(os.path.join(out_dir, "change", cid + ".json"), answer)
    for cid, paths in got["reads"].items():
        write_json(os.path.join(out_dir, "reads", cid + ".json"), {"reads": paths})
    if got["bundle"] is not None:
        stats["bundle"] = write_bundle(os.path.join(out_dir, "bundle.json"), got["bundle"], got["blame"])
    stats["page"], parts = split(got["page"], stats["coloured"])
    for name, value in parts.items():
        write_json(os.path.join(out_dir, "part", name + ".json"), value)
    return stats


def write_page(dest, data):
    page = open(VIEWER, encoding="utf-8").read()
    if PLACEHOLDER not in page:
        sys.exit(f"{VIEWER}: the data placeholder is gone")
    # `</` cannot end the script element early once escaped; JSON.parse reads `<\/` as `</`.
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    page = page.replace(PLACEHOLDER, f'<script id="forge-data" type="application/json">{payload}</script>')
    os.makedirs(os.path.dirname(os.path.abspath(dest)), exist_ok=True)
    tmp = dest + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(page)
    os.replace(tmp, dest)
    return os.path.getsize(dest)


def project_page(dest, name, page, site):
    return write_page(dest, {"site": site, "project": name, "forge": page, "projects": None})


NOT_FOUND = """<!doctype html>
<meta charset="utf-8">
<title>Nothing here · Mochi forge</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 240 200'%3E%3Cg fill='none' stroke-linecap='round'%3E%3Cg stroke='%235BCEFA' stroke-width='14'%3E%3Cpath d='M120 74 V30'/%3E%3C/g%3E%3Cpath stroke='%23F5A9B8' stroke-width='16' d='M42 140 C42 92 78 66 120 66 C162 66 198 92 198 140 C198 170 166 182 120 182 C74 182 42 170 42 140 Z'/%3E%3C/g%3E%3C/svg%3E">
<style>
 body { margin:0; background:#fff; color:#1f2328; font:14px/1.5 -apple-system,
   BlinkMacSystemFont, "Segoe UI", "Noto Sans", Helvetica, Arial, sans-serif; }
 .pride { height:2px; background:linear-gradient(90deg,#5BCEFA 0 20%,#F5A9B8 20% 40%,
   #fff 40% 60%,#F5A9B8 60% 80%,#5BCEFA 80% 100%); }
 main { max-width:560px; margin:14vh auto; padding:0 24px; }
 h1 { font-size:20px; margin:0 0 8px; } p { color:#656d76; margin:0 0 16px; }
 a { color:#0f6f9c; }
</style>
<div class="pride"></div>
<main>
  <h1>Nothing here</h1>
  <p>That page is not part of this forge.</p>
  <p><a href="/">Back to the projects</a></p>
</main>
"""


def main(argv):
    out_dir, specs, title, descs, api = None, [], "Mochi forge", {}, None
    change_cap, keep_blame, keep_raw, clone, replay = -1, True, True, None, False
    clones, front, daemons, caches, apis, disks = {}, "mochi", {}, {}, {}, set()
    raw_trees = {}
    sorries = {}
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--title":
            title = argv[i + 1]; i += 2
        elif a == "--desc":
            k, _, v = argv[i + 1].partition("=")
            descs[k] = v; i += 2
        elif a == "--changes":
            change_cap = int(argv[i + 1]); i += 2
        elif a == "--api":
            k, eq, v = argv[i + 1].partition("=")
            if eq and "/" not in k:
                apis[k] = v
            else:
                api = argv[i + 1]
            i += 2
        elif a == "--clone":
            k, eq, v = argv[i + 1].partition("=")
            if eq and "/" not in k:
                clones[k] = v
            else:
                clone = argv[i + 1]
            i += 2
        elif a == "--listed":
            specs.append(("listed",) + tuple(argv[i + 1].split("=", 1))); i += 2
        elif a == "--raw-from":
            k, _, v = argv[i + 1].partition("=")
            raw_trees[k] = v; i += 2
        elif a == "--daemon":
            k, _, v = argv[i + 1].partition("=")
            daemons[k] = v; i += 2
        elif a == "--cache":
            k, _, v = argv[i + 1].partition("=")
            caches[k] = v; i += 2
        elif a == "--sorry":
            k, _, v = argv[i + 1].partition("=")
            sorries[k] = v; i += 2
        elif a == "--front":
            front = argv[i + 1]; i += 2
        elif a == "--no-blame":
            keep_blame = False; i += 1
        elif a == "--no-raw":
            keep_raw = False; i += 1
        elif a == "--replay-flags":
            replay = True; i += 1
        elif a == "--disk":
            disks.add(argv[i + 1]); i += 2
        elif a.startswith("-"):
            sys.exit(__doc__)
        elif out_dir is None:
            out_dir = a; i += 1
        else:
            specs.append(a); i += 1
    if not out_dir or not specs:
        sys.exit(__doc__)
    if not forge_hl.HAVE_PYGMENTS:
        print("note: no Pygments, so the code is plain. Install python3-pygments for colours.")

    generated = time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime())
    index_projects = []
    for spec in specs:
        if isinstance(spec, tuple):
            _, name, summary = spec
            try:
                with open(summary, encoding="utf-8") as f:
                    index_projects.append(json.load(f))
            except (OSError, ValueError) as e:
                print(f"note: {name} is not listed ({e})")
            continue
        name, _, repo = spec.partition("=")
        if not repo:
            name, repo = os.path.basename(os.path.abspath(name)), name
        # the diff lines are read inside the block and the file removed when it ends; what the
        # rest of this loop reads from `got` (including the diffs' count) is in memory
        with gather(repo, name, change_cap, keep_blame, keep_raw, daemons.get(name),
                    caches.get(name), replay, name in disks,
                    raw_tree=raw_trees.get(name)) as got:
            apply_sorries(got, read_report(sorries.get(name)))
            here = os.path.join(out_dir, name)
            stats = write_files(here, got)
        # every workspace the store knows and which are stale (docs/disk.md): the
        # server's event log, as `mochi workspace list --json` reads it
        ws = run_mochi(["workspace", "list", "--json"], cwd=repo, capture_output=True, text=True)
        if ws.returncode == 0:
            write_json(os.path.join(here, "workspaces.json"), json.loads(ws.stdout))
        page = got["page"]
        site = {"title": title, "generated": generated, "root": "../", "api": apis.get(name, api),
                "clone": clones.get(name, clone), "blameBase": "blame/" if got["blame"] else None,
                "hlBase": "hl/" if stats["hl"] else None,
                "outlineBase": "outline/" if got["outline"] else None,
                "changeBase": "change/" if got["diffs"] else None,
                "readsBase": "reads/" if got["reads"] else None, "partBase": "part/",
                "rawBase": "raw/" if got["raw"] else None,
                "bundleUrl": "bundle.json" if stats["bundle"] else None,
                "bundleBytes": stats["bundle"]}
        size = project_page(os.path.join(here, "index.html"), name, stats["page"], site)
        cs = page["changes"]["changes"]
        fs = page["files"]["files"]
        print(f"{name}: {len(cs)} changes, {len(fs or [])} files, {len(got['blame'])} blamed, "
              f"{len(got['outline'])} outlined, {len(got['diffs'])} change files, "
              f"page {size // 1024} kB, raw {stats['raw'] // 1024} kB, "
              f"colours {stats['hl'] // 1024} kB ({stats['plain']} plain), "
              f"bundle {stats['bundle'] // 1024} kB")
        for n in got["notes"]:
            print(f"  note: {n}")
        rm = next((n for n in README_NAMES if (got["blame"].get(n) or {}).get("hunks")), None)
        entry = {
            "readme": {"path": rm, "lines": [ln["text"] for h in got["blame"][rm]["hunks"] for ln in h["lines"]]}
            if rm else None,
            "name": name, "title": name, "desc": descs.get(name, got["desc"]),
            "href": name + "/", "agents": stats["page"]["agents"], "counts": stats["page"]["counts"],
        }
        write_json(os.path.join(here, "summary.json"), entry)
        index_projects.append(entry)

    # the front page: one project's README above the list (C30), its images from that project's raw/
    fp = next((e for e in index_projects if e.get("name") == front and e.get("readme")), None)
    front_data = dict(fp["readme"], project=front, href=fp.get("href") or front + "/") if fp else None
    listed = [listing(e) for e in index_projects]
    size = write_page(os.path.join(out_dir, "index.html"), {
        "site": {"title": title, "generated": generated, "root": "#/", "api": api,
                 "clone": clone, "rawBase": front + "/raw/" if fp else None},
        "project": None, "forge": None, "projects": listed, "front": front_data})
    with open(os.path.join(out_dir, "404.html"), "w", encoding="utf-8") as f:
        f.write(NOT_FOUND)
    print(f"index: {len(index_projects)} projects, {size // 1024} kB -> {out_dir}/index.html")


if __name__ == "__main__":
    main(sys.argv[1:])
