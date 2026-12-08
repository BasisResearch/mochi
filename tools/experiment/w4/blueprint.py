#!/usr/bin/env python3
"""W4: the dependency graph of a leanblueprint (PFR's), read from its LaTeX.

  blueprint.py PFR_DIR [--out graph.json]

A node is one `definition|lemma|proposition|theorem|corollary` environment with a `\\label`. Its
edges are the `\\uses{...}` in the statement (statement uses) and in the `proof` environment that
follows it (proof uses), as leanblueprint's own dependency graph draws them. `lean` is the
`\\lean{...}` list (fully qualified Lean names), `leanok` whether the statement says it is
formalised, `proof_leanok` whether its proof does. The output is the graph leanblueprint renders,
without running plasTeX.
"""
import argparse, json, pathlib, re, sys

ENVS = ("definition", "lemma", "proposition", "theorem", "corollary")
BEGIN = re.compile(r"\\begin\{(" + "|".join(ENVS) + r"|proof)\}")


def strip_comments(s):
    return re.sub(r"(?<!\\)%.*", "", s)


def braced(s, cmd):
    """Every argument of \\cmd{...} in s (commas split), in order."""
    out = []
    for m in re.finditer(r"\\" + cmd + r"\{([^}]*)\}", s):
        out += [x.strip() for x in m.group(1).split(",") if x.strip()]
    return out


def parse(pfr):
    nodes, order = {}, []
    for tex in sorted((pfr / "blueprint" / "src" / "chapter").glob("*.tex")):
        s = strip_comments(tex.read_text())
        last = None
        for m in BEGIN.finditer(s):
            env = m.group(1)
            end = s.find("\\end{" + env + "}", m.end())
            body = s[m.end():end]
            if env == "proof":
                if last is not None:
                    last["proof_uses"] += braced(body, "uses")
                    last["proof_leanok"] = last["proof_leanok"] or "\\leanok" in body
                    last = None
                continue
            labels = braced(body, "label")
            if not labels:
                last = None
                continue
            n = {"label": labels[0], "kind": env, "chapter": tex.stem, "lean": braced(body, "lean"),
                 "leanok": "\\leanok" in body, "uses": braced(body, "uses"), "proof_uses": [],
                 "proof_leanok": False}
            nodes[n["label"]] = n
            order.append(n["label"])
            last = n
    for n in nodes.values():
        n["uses"] = sorted(set(n["uses"]))
        n["proof_uses"] = sorted(set(n["proof_uses"]))
    edges = sorted({(a, b, kind) for a, n in nodes.items()
                    for kind, key in (("statement", "uses"), ("proof", "proof_uses"))
                    for b in n[key]})
    dangling = sorted({b for _, b, _ in edges if b not in nodes})
    return {"nodes": [nodes[l] for l in order], "edges": [list(e) for e in edges], "dangling": dangling}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("pfr")
    ap.add_argument("--out")
    a = ap.parse_args()
    g = parse(pathlib.Path(a.pfr))
    js = json.dumps(g, indent=1)
    if a.out:
        pathlib.Path(a.out).write_text(js)
    n = g["nodes"]
    print(f"{len(n)} nodes ({sum(x['kind'] == 'definition' for x in n)} definitions), {len(g['edges'])} edges, "
          f"{sum(bool(x['lean']) for x in n)} with \\lean, {sum(x['proof_leanok'] for x in n)} proofs leanok, "
          f"dangling refs: {g['dangling']}", file=sys.stderr)
