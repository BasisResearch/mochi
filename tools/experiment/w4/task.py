#!/usr/bin/env python3
"""W4: make a sorried task from a pinned Lean project: PFR (a blueprint project) or a held-out one.

  task.py build OUT --pfr DIR --commit C --graph graph.json --proofs proofs.jsonl
                    (--nodes L1,L2,... | --files F1,F2,...) [--name NAME]
  task.py build OUT --project mochi --src-dir DIR --commit C --proofs proofs.jsonl --files F1,... [--only ...]
                    (held-out: Mochi's own spec/, no Mathlib, written after the models' training cutoff;
                    PREREG amendment 2026-12-10)
  task.py check OUT --pfr DIR      (after `facts`: statements unchanged, every proof a sorry)

build writes
  OUT/src/            the task repository: the project at C, trimmed to the PFR import closure of
                      the scope's modules (PFR.lean imports only those; PFRPalomar dropped), with
                      every obligation's proof replaced by `:= by sorry`. Everything before a
                      proof's `declVal` (docstring, attributes, name, binders, type) is byte-identical:
                      the ranges come from Lean's own parser (SorryOut.lean, proofs.jsonl).
  OUT/orig/           the same trimmed repository with the proofs in place (the reference)
  OUT/task.json       the scope: obligations (name, file, line, original proof lines, blueprint
                      label, the blueprint nodes in scope it uses), modules kept, the pin, leakage note

Scope modes. --nodes: the Lean theorems named by those blueprint nodes (`\\lean{...}`). --files: every
theorem and lemma in those modules (helper lemmas too, so no proof structure is left in place).
"""
import argparse, collections, json, pathlib, re, shutil, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
SORRY = b":= by\n  sorry"
LEAK = ("PFR's proofs are public (github.com/teorth/pfr, Apache-2.0, since 2023) and in Mathlib-adjacent "
        "training data; models may have seen them. Results measure coordination, not novel proving.")


LEAK_MOCHI = ("Held out: Mochi's spec/ was written from 2026-11 on, after the models' training cutoff (2026-06), "
              "and the agents cannot reach it during a run (no web tools, egress allowlist, other copies on the "
              "box unreadable to the agents' user). Results measure coordination and proving on unseen proofs.")
ROOT = "PFR"      # the project's root module; --project mochi sets "Mochi"


def imports(path):
    return re.findall(r"^\s*(?:public\s+)?import\s+(" + ROOT + r"(?:\.\w+)+)", path.read_text(), re.M)


def mod_file(m):
    return m.replace(".", "/") + ".lean"


def closure(src, files):
    keep, todo = set(), list(files)
    while todo:
        f = todo.pop()
        if f in keep:
            continue
        keep.add(f)
        todo += [mod_file(m) for m in imports(src / f)]
    return keep


def trim(tree, keep):
    """Drop PFR modules outside `keep`, PFRPalomar, and their mentions in PFR.lean and lakefile.toml."""
    for f in (tree / "PFR").rglob("*.lean"):
        if str(f.relative_to(tree)) not in keep:
            f.unlink()
    shutil.rmtree(tree / "PFRPalomar", ignore_errors=True)
    root = tree / "PFR.lean"
    lines = [l for l in root.read_text().splitlines(keepends=True)
             if not (m := re.match(r"\s*import\s+(PFR(?:\.\w+)+)", l)) or mod_file(m.group(1)) in keep]
    root.write_text("".join(lines))
    lf = tree / "lakefile.toml"
    t = lf.read_text()
    t = t.replace('defaultTargets = ["PFR", "PFRPalomar"]', 'defaultTargets = ["PFR"]')
    t = re.sub(r'\n\[\[lean_lib\]\]\nname = "PFRPalomar"\nroots = \[[^\]]*\]\n?', "\n", t)
    lf.write_text(t)


def trim_mochi(tree, keep):
    """Mochi's spec/: keep the `Mochi` library's modules in `keep`; drop every other library, executable,
    the C shim and their roots; a lakefile with the one library; the toolchain of $E2ENV (v4.34.0, on which
    spec/ builds unchanged)."""
    for f in (tree / "Mochi").rglob("*.lean"):
        if str(f.relative_to(tree)) not in keep:
            f.unlink()
    for f in tree.glob("*.lean"):
        if f.name not in ("Mochi.lean", "lakefile.lean"):
            f.unlink()
    for d in sorted((tree / "Mochi").rglob("*"), key=lambda d: -len(d.parts)):
        if d.is_dir() and not any(d.iterdir()):
            d.rmdir()
    for d in ("c", "CoveLink"):
        shutil.rmtree(tree / d, ignore_errors=True)
    (tree / "pinned").unlink(missing_ok=True)
    (tree / "Mochi.lean").write_text("".join(f"import {m[:-5].replace('/', '.')}\n" for m in sorted(keep)))
    (tree / "lakefile.lean").write_text("import Lake\nopen Lake DSL\n\npackage mochi\n\n@[default_target]\nlean_lib Mochi\n")
    (tree / "lean-toolchain").write_text("leanprover/lean4:v4.34.0\n")


def sorry_out(tree, obligations):
    by_file = collections.defaultdict(list)
    for o in obligations:
        by_file[o["file"]].append(o)
    for f, os_ in by_file.items():
        b = (tree / f).read_bytes()
        for o in sorted(os_, key=lambda o: -o["val_start"]):
            assert b[o["val_start"]:o["val_start"] + 1] in (b":", b"|", b"w"), (o["name"], b[o["val_start"]:o["val_start"] + 10])
            b = b[:o["val_start"]] + SORRY + b[o["val_end"]:]
        (tree / f).write_bytes(b)


def task_lines(out, obligations):
    """Each obligation's line in the task tree (`task_line`), where its proof is now one line."""
    for o in obligations:
        orig = (out / "orig" / o["file"]).read_bytes()
        b = (out / "src" / o["file"]).read_bytes()
        i = b.index(orig[o["cmd_start"]:o["val_start"]])
        o["task_line"] = b[:i].count(b"\n") + 1 + orig[o["cmd_start"]:o["val_start"]].count(b"\n")


def build(a):
    g = json.load(open(a.graph)) if a.graph else {"nodes": []}
    proofs = [json.loads(l) for l in open(a.proofs)]
    byname = {p["name"]: p for p in proofs}
    label_of = {x: n["label"] for n in g["nodes"] for x in n["lean"]}
    if a.nodes:
        labels = a.nodes.split(",")
        nodes = {n["label"]: n for n in g["nodes"]}
        names = [x for l in labels for x in nodes[l]["lean"] if x in byname]
        missing = [x for l in labels for x in nodes[l]["lean"] if x not in byname]
        if missing:
            print(f"task: not theorems in the repo (left alone): {missing}", file=sys.stderr)
    else:
        fs = set(a.files.split(","))
        names = [p["name"] for p in proofs if p["file"] in fs]
        labels = sorted({label_of[x] for x in names if x in label_of})
    if a.only:                       # a subset of the nodes' theorems, by full name
        only = a.only.split(",")
        bad = [x for x in only if x not in names]
        if bad:
            raise SystemExit(f"task: --only names not in the scope: {bad}")
        names = [x for x in names if x in only]
    obligations = [dict(byname[x]) for x in dict.fromkeys(names)]
    out = pathlib.Path(a.out)
    if out.exists():
        raise SystemExit(f"task: {out} exists")
    out.mkdir(parents=True)
    orig = out / "orig"
    orig.mkdir()
    if a.src_dir:                    # a plain tree (held-out project), copied as it is
        shutil.copytree(a.src_dir, orig, dirs_exist_ok=True, ignore=shutil.ignore_patterns(".lake", ".mochi"))
    else:
        tar = subprocess.run(["git", "-C", a.pfr, "archive", a.commit], check=True, capture_output=True).stdout
        subprocess.run(["tar", "-x", "-C", str(orig)], input=tar, check=True)
    keep = closure(orig, {o["file"] for o in obligations})
    (trim_mochi if a.project == "mochi" else trim)(orig, keep)
    shutil.copytree(orig, out / "src", symlinks=True)
    sorry_out(out / "src", obligations)
    task_lines(out, obligations)
    inscope = set(labels)
    nodes = {n["label"]: n for n in g["nodes"]}
    for o in obligations:
        o["proof_lines"] = o["end_line"] - o["line"] + 1
        o["label"] = label_of.get(o["name"])
        n = nodes.get(o["label"]) if o["label"] else None
        o["blueprint_uses_in_scope"] = sorted(set(n["uses"] + n["proof_uses"]) & inscope) if n else []
    mochi = a.project == "mochi"
    task = {"name": a.name or out.name, "project": a.project,
            "source": "https://mochi.kirancodes.me (spec/)" if mochi else "https://github.com/teorth/pfr",
            "commit": a.commit,
            "toolchain": (orig / "lean-toolchain").read_text().strip(),
            "scope": {"mode": "nodes" if a.nodes else "files", "nodes": labels,
                      "files": sorted({o["file"] for o in obligations})},
            "modules_kept": sorted(keep), "obligations": obligations,
            "difficulty": {"proof_lines_total": sum(o["proof_lines"] for o in obligations),
                           "proof_lines_max": max(o["proof_lines"] for o in obligations)},
            "leakage": LEAK_MOCHI if mochi else LEAK}
    if mochi:
        task["about"] = ("This repository is a Lean 4 project with no dependencies beyond Lean's core library: "
                         "the specification and proofs of a version-control system.")
        task["build_hint"] = f"`lake build {obligations[0]['file'][:-5].replace('/', '.')}` builds one module"
    if a.why:
        task["selection"] = a.why
    json.dump(task, open(out / "task.json", "w"), indent=1)
    print(f"{out}: {len(obligations)} obligations in {len(task['scope']['files'])} files, "
          f"{len(keep)} modules kept, {task['difficulty']['proof_lines_total']} proof lines")


def check(a):
    """The sorried tree's statements equal the original's, by Lean's own facts (`leanfacts dump`
    on both, made by w4/facts.sh into OUT/facts-orig.jsonl and OUT/facts-src.jsonl)."""
    out = pathlib.Path(a.out)
    task = json.load(open(out / "task.json"))
    ld = lambda f: {d["name"]: d for d in map(json.loads, open(out / f))}
    o, s = ld("facts-orig.jsonl"), ld("facts-src.jsonl")
    obl = {x["name"] for x in task["obligations"]}
    bad = [n for n in o if n not in s or s[n]["stmt"] != o[n]["stmt"]
           or (o[n]["kind"] != "theorem" and s[n]["value"] != o[n]["value"])]
    orig_sorry = [n for n in o if o[n]["sorry"]]
    not_sorried = [n for n in obl if n in s and not s[n]["sorry"]]
    res = {"declarations": len(o), "statements_changed": bad, "orig_sorry": orig_sorry,
           "obligations": len(obl), "obligations_without_sorry": not_sorried,
           "sorry_in_src": sum(d["sorry"] for d in s.values()),
           "ok": not bad and not orig_sorry and not not_sorried}
    print(json.dumps(res, indent=1))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=("build", "check"))
    ap.add_argument("out")
    ap.add_argument("--pfr")
    ap.add_argument("--project", choices=("pfr", "mochi"), default="pfr")
    ap.add_argument("--src-dir", help="a plain source tree instead of `git archive` of --pfr")
    ap.add_argument("--commit")
    ap.add_argument("--graph")
    ap.add_argument("--proofs")
    ap.add_argument("--nodes")
    ap.add_argument("--files")
    ap.add_argument("--name")
    ap.add_argument("--only", help="keep only these theorems (comma-separated full names)")
    ap.add_argument("--why", help="why this scope was picked, recorded in task.json")
    a = ap.parse_args()
    if a.project == "mochi":
        ROOT = "Mochi"
    sys.exit(build(a) if a.cmd == "build" else check(a))
