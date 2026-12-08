#!/usr/bin/env python3
"""W4: the blueprint's dependency graph against Lean's own `uses` facts (C17, `leanfacts dump`).

  graphcheck.py graph.json facts.jsonl [--out report.json]

For every blueprint edge a -> b (a's statement or proof `\\uses` b) where both nodes name Lean
declarations in the project, it asks whether some Lean declaration of a reaches some declaration of b
through `uses` (statement and proof references, within the project's declarations): `direct` (one
step), `transitive`, or `absent` (the blueprint claims a use Lean does not make). Conversely, `lean_only`
lists pairs of blueprint nodes where Lean has a direct use and the blueprint has no edge (a missing
`\\uses`). Nodes whose Lean names are not in the project (moved to Mathlib, or definitions elsewhere)
are counted as `outside`.
"""
import argparse, collections, json, pathlib


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("graph")
    ap.add_argument("facts")
    ap.add_argument("--out")
    a = ap.parse_args()
    g = json.load(open(a.graph))
    F = {d["name"]: d for d in map(json.loads, open(a.facts))}
    uses = {n: [m for m in d["uses"] if m in F] for n, d in F.items()}
    lean = {n["label"]: [x for x in n["lean"] if x in F] for n in g["nodes"]}
    owner = collections.defaultdict(set)
    for l, xs in lean.items():
        for x in xs:
            owner[x].add(l)

    reach_memo = {}

    def reach(x):
        if x not in reach_memo:
            seen, todo = set(), list(uses.get(x, []))
            while todo:
                y = todo.pop()
                if y not in seen:
                    seen.add(y)
                    todo += uses.get(y, [])
            reach_memo[x] = seen
        return reach_memo[x]

    res = collections.Counter()
    rows = []
    bp_pairs = set()
    for src, dst, kind in g["edges"]:
        bp_pairs.add((src, dst))
        A, B = lean.get(src, []), lean.get(dst, [])
        if not A or not B:
            res["outside"] += 1
            continue
        if any(b in uses.get(x, []) for x in A for b in B):
            v = "direct"
        elif any(b in reach(x) for x in A for b in B):
            v = "transitive"
        else:
            v = "absent"
        res[v] += 1
        rows.append({"from": src, "to": dst, "kind": kind, "verdict": v})
    lean_only = sorted({(la, lb) for x, ls in owner.items() for y in uses.get(x, []) for lb in owner.get(y, ())
                        for la in ls if la != lb and (la, lb) not in bp_pairs})
    rep = {"blueprint_edges": len(g["edges"]), "verdicts": dict(res), "edges": rows,
           "lean_only": [list(p) for p in lean_only],
           "nodes_in_project": sum(bool(v) for v in lean.values()), "nodes": len(lean)}
    if a.out:
        pathlib.Path(a.out).write_text(json.dumps(rep, indent=1))
    print(json.dumps({k: v for k, v in rep.items() if k not in ("edges",)} | {"lean_only": len(lean_only)}, indent=1))


if __name__ == "__main__":
    main()
