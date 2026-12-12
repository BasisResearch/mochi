#!/usr/bin/env python3
"""No `sorry`, `admit` or `native_decide` in Lean code, as text.

The facts gate (`land` and `resolve`, P1-P3 over Lean's elaborated facts) flags a
declaration whose proof depends on `sorryAx`. It cannot see a `sorry` that never
runs (for example `all_goals sorry` after the goals are closed), because Lean
does not report one. Kiran's rule is about the text, so this check reads the
text: it drops comments (line and nested block) and string literals, then
reports any remaining `sorry`, `admit` (tactic) or `native_decide` token.
Usage: tools/no_sorry_text.py DIR...  (exit 0 clean, 1 found).
"""
import os, re, sys

TOK = re.compile(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])")

def code_only(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth:
            if src.startswith("/-", i): depth += 1; i += 2; continue
            if src.startswith("-/", i): depth -= 1; i += 2; continue
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("/-", i): depth = 1; i += 2; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(" " * 0); i = j + 1; continue
        if src[i] == "'" and i + 2 < n and src[i + 2] == "'":
            i += 3; continue
        out.append(src[i]); i += 1
    return "".join(out)

def main(dirs):
    found = 0
    for d in dirs:
        for root, subs, files in os.walk(d):
            subs[:] = [s for s in subs if s not in (".lake", ".mochi", "lake-packages")]
            for f in files:
                if not f.endswith(".lean"): continue
                p = os.path.join(root, f)
                code = code_only(open(p, encoding="utf-8", errors="replace").read())
                for k, line in enumerate(code.split("\n"), 1):
                    if TOK.search(line):
                        # admit as a tactic only: skip identifiers like `admit d.L`
                        m = TOK.search(line)
                        if m.group(1) == "admit" and not re.match(r"\s*admit\s*$", line): continue
                        print(f"{p}:{k}: {line.strip()}"); found += 1
    print(f"no_sorry_text: {found} found")
    return 1 if found else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:] or ["spec"]))
