#!/usr/bin/env python3
"""Write the multi-project Mochi forge site: a project list at `/` and each
project at `/<project>/` (docs/forge-ui-plan.md, C16).

Every number and every list on the pages is a `mochi forge` answer, copied
verbatim into the page (docs/forge-api.md). This script runs the queries and
reshapes the answers into the lookup tables the page indexes by path; it
computes nothing itself, and neither does the page.

Per project it runs, in this order:

    mochi forge bundle      changes, files, conflicts, every live file's blame,
                            every directory's entries        (one load)
    mochi forge histories   every directory's and file's landed changes (ids)
    mochi forge search M    for each proof marker, for the Proofs tab
    mochi forge change N    for each change, when there are few enough
    mochi forge raws        every live file's bytes, for the raw files

It writes, per project:

    <project>/index.html        the page: changes, files, conflicts, the tree and
                                every path's history
    <project>/blame/<path>.json one file's blame, fetched when that file is opened
    <project>/change/<id>.json  what one change edited, fetched when it is opened
    <project>/raw/<path>        the file itself, byte for byte, so a README's
                                images load and a file can be downloaded
    <project>/bundle.json       the whole bundle answer: the Download bundle link,
                                and the line index the search box fetches

so a page stays small however big the repository is. The files are static;
serving them costs nothing but bytes. Open the site over http, not file://,
or the browser will refuse the fetches.

Usage:
    tools/forge_site.py OUT_DIR NAME=REPO [NAME=REPO ...] [options]

    --title TEXT       the site's name in the header (default "Mochi forge")
    --desc NAME=TEXT   a project's one-line description (default: from its README)
    --clone URL        the forge's clone URL, shown under the Code button
    --markers A,B      proof markers for the Proofs tab
                       (default "sorry,native_decide"; "" to skip)
    --changes N        run `forge change` per change when a project has at most
                       N changes (default 40; 0 to skip, -1 for all)
    --api URL          tell the page a live forge serves this base (C18 mochid)
    --no-blame         no blame files: no file view, no line search
    --no-raw           no raw files: a README's images will not load

Environment: MOCHI_BIN (the mochi binary).
"""
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
MOCHI = os.environ.get("MOCHI_BIN") or os.path.join(HERE, "..", "spec", ".lake", "build", "bin", "mochi")
VIEWER = os.path.join(HERE, "..", "viewer", "forge.html")
PLACEHOLDER = '<script id="forge-data" type="application/json">null</script>'
README_NAMES = ("README.md", "Readme.md", "readme.md", "README", "README.markdown")


def forge(repo, *q):
    """One `mochi forge` query, parsed as standard JSON."""
    out = subprocess.run([MOCHI, "forge", *q], cwd=repo, capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit(f"mochi forge {' '.join(q)} in {repo}: {out.stderr.strip()}")
    return json.loads(out.stdout)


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


def gather(repo, name, markers, change_cap, keep_blame=True, keep_raw=True):
    """Every answer one project's page needs, and a note of what was skipped."""
    notes = []
    b = forge(repo, "bundle")
    blame = {x["path"]: x for x in b["blames"]}
    if not keep_blame:
        notes.append("--no-blame: no file view and no line search")
        blame = {}
    dirs = {d["dir"]: d for d in b.get("dirs", [])}
    hs = forge(repo, "histories")
    histories = {path_str(h["path"]): h["changes"] for h in hs["histories"]}

    proof = {}
    for m in markers:
        proof[m] = forge(repo, "search", m)

    raw = {}
    if keep_raw:
        raw = {path_str(r["path"]): r["raw"] for r in forge(repo, "raws")["raws"]
               if r["raw"] is not None}
    else:
        notes.append("--no-raw: no raw files, so README images will not load")

    changes = b["changes"]
    per_change = {}
    if change_cap != 0 and (change_cap < 0 or len(changes) <= change_cap):
        for c in changes:
            per_change[str(c["id"])] = forge(repo, "change", str(c["id"]))
    elif changes:
        notes.append(f"{len(changes)} changes > --changes {change_cap}: "
                     f"change pages show written keys only")

    # The page carries every answer but the blames: those are one file each,
    # fetched when a file is opened, so the page stays small.
    readme = next((n for n in README_NAMES if n in blame), None)
    forge_block = {
        "changes": {"changes": changes},
        "files": {"files": b["files"]},
        "conflicts": {"conflicts": b["conflicts"]},
        "blame": {readme: blame[readme]} if readme else {},
        "dirs": dirs,
        "histories": histories,
    }
    if proof:
        forge_block["proof"] = proof
    return forge_block, notes, readme_desc(blame), (b if keep_blame else None), blame, per_change, raw


def write_page(dest, data):
    page = open(VIEWER, encoding="utf-8").read()
    if PLACEHOLDER not in page:
        sys.exit(f"{VIEWER}: the data placeholder is gone")
    # `</` cannot end the script element early once escaped; JSON.parse reads `<\/` as `</`.
    payload = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    page = page.replace(PLACEHOLDER, f'<script id="forge-data" type="application/json">{payload}</script>')
    os.makedirs(os.path.dirname(os.path.abspath(dest)), exist_ok=True)
    tmp = dest + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(page)
    os.replace(tmp, dest)
    return os.path.getsize(dest)


def write_json(dest, value):
    os.makedirs(os.path.dirname(os.path.abspath(dest)), exist_ok=True)
    with open(dest, "w", encoding="utf-8") as f:
        json.dump(value, f, ensure_ascii=False)
    return os.path.getsize(dest)


def write_bytes(dest, data):
    os.makedirs(os.path.dirname(os.path.abspath(dest)), exist_ok=True)
    with open(dest, "wb") as f:
        f.write(data)
    return len(data)


def write_lazy(out_dir, bundle, blame, per_change, raw):
    """One JSON per live file and per change, the file itself under raw/, and
    the whole bundle answer. Returns the bundle's size in bytes, which the page
    shows before fetching it, and the bytes written under raw/."""
    raw_bytes = 0
    for path, nums in raw.items():
        raw_bytes += write_bytes(os.path.join(out_dir, "raw", path), bytes(nums))
    for cid, answer in per_change.items():
        write_json(os.path.join(out_dir, "change", cid + ".json"), answer)
    if bundle is None:
        return 0, raw_bytes
    for path, answer in blame.items():
        write_json(os.path.join(out_dir, "blame", path + ".json"), answer)
    return write_json(os.path.join(out_dir, "bundle.json"), bundle), raw_bytes


def project_page(dest, name, forge_block, site):
    return write_page(dest, {"site": site, "project": name, "forge": forge_block,
                             "projects": None})


def main(argv):
    out_dir, specs, title, descs, api = None, [], "Mochi forge", {}, None
    markers = ["sorry", "native_decide"]
    change_cap, keep_blame, keep_raw, clone = 40, True, True, None
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--title":
            title = argv[i + 1]; i += 2
        elif a == "--desc":
            k, _, v = argv[i + 1].partition("=")
            descs[k] = v; i += 2
        elif a == "--markers":
            markers = [m for m in argv[i + 1].split(",") if m]; i += 2
        elif a == "--changes":
            change_cap = int(argv[i + 1]); i += 2
        elif a == "--api":
            api = argv[i + 1]; i += 2
        elif a == "--clone":
            clone = argv[i + 1]; i += 2
        elif a == "--no-blame":
            keep_blame = False; i += 1
        elif a == "--no-raw":
            keep_raw = False; i += 1
        elif a.startswith("-"):
            sys.exit(__doc__)
        elif out_dir is None:
            out_dir = a; i += 1
        else:
            specs.append(a); i += 1
    if not out_dir or not specs:
        sys.exit(__doc__)

    generated = time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime())
    index_projects = []
    for spec in specs:
        name, _, repo = spec.partition("=")
        if not repo:
            name, repo = os.path.basename(os.path.abspath(name)), name
        block, notes, desc, bundle, blame, per_change, raw = gather(
            repo, name, markers, change_cap, keep_blame, keep_raw)
        bundle_bytes, raw_bytes = write_lazy(
            os.path.join(out_dir, name), bundle, blame, per_change, raw)
        site = {"title": title, "generated": generated, "root": "../", "api": api,
                "clone": clone, "blameBase": "blame/" if blame else None,
                "changeBase": "change/" if per_change else None,
                "rawBase": "raw/" if raw else None,
                "bundleUrl": "bundle.json" if bundle_bytes else None,
                "bundleBytes": bundle_bytes}
        size = project_page(os.path.join(out_dir, name, "index.html"), name, block, site)
        cs = block["changes"]["changes"]
        fs = block["files"]["files"]
        print(f"{name}: {len(cs)} changes, {len(fs or [])} files, {len(blame)} blame files, "
              f"{len(per_change)} change files, {len(raw)} raw files "
              f"({raw_bytes // 1024} kB), {len(block['dirs'])} dirs, "
              f"page {size // 1024} kB, bundle {bundle_bytes // 1024} kB")
        for n in notes:
            print(f"  note: {n}")
        index_projects.append({
            "name": name, "title": name, "desc": descs.get(name, desc), "href": name + "/",
            "changes": block["changes"], "files": block["files"], "conflicts": block["conflicts"],
            "agents": sorted({c["agent"] for c in cs if c.get("agent") and c.get("landed")}),
        })

    size = write_page(os.path.join(out_dir, "index.html"), {
        "site": {"title": title, "generated": generated, "root": "#/", "api": api,
                 "clone": clone},
        "project": None, "forge": None, "projects": index_projects})
    print(f"index: {len(index_projects)} projects, {size // 1024} kB -> {out_dir}/index.html")


if __name__ == "__main__":
    main(sys.argv[1:])
