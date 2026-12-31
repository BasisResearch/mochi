#!/usr/bin/env python3
r"""No `sorry`, `admit` or `native_decide` in Lean code, as text.

The facts gate (`land` and `resolve`, P1-P3 over Lean's elaborated facts) flags a
declaration whose proof depends on `sorryAx`. It cannot see a `sorry` that never
runs (for example `all_goals sorry` after the goals are closed), because Lean
does not report one. Kiran's rule is about the text, so this check reads the
text: it drops comments (line and nested block) and string literals, then
reports any remaining `sorry`, `admit` (tactic) or `native_decide` token.
Token boundaries are the Unicode 16.0.0 word class pinned in
tools/unicode16_classes.py, not the running Python's `\w`: `re`'s classes
follow whatever Unicode the interpreter was built with (15.1.0 up to 3.13),
while the rule proved in Lean pins 16.0.0, so reading the ambient class made
this script disagree with the proved rule on the 4,382 code points Unicode 16
added -- exactly the characters Lean's own lexer reads as identifier
characters (C27-R-text-sorry-script).

Usage: tools/no_sorry_text.py DIR...              (exit 0 clean, 1 found)
       tools/no_sorry_text.py --files FILE...     exactly these files
"""
import importlib.util, os, re, sys

def pinned(name):
    """A module next to this file, by path, so the cwd does not matter, and
    without caching its bytecode: a gate does not write into the tree it gates
    (tools/__pycache__ was landed by 747, 748 and 761 before this)."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), name)
    spec = importlib.util.spec_from_file_location(name.removesuffix(".py"), path)
    mod = importlib.util.module_from_spec(spec)
    cached, sys.dont_write_bytecode = sys.dont_write_bytecode, True
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.dont_write_bytecode = cached
    return mod

U16 = pinned("unicode16_classes.py")
WORD, SPACE = U16.charclass(U16.WORD), U16.charclass(U16.SPACE)
TOK = re.compile(r"(?<![" + WORD + r".'])(sorry|admit|native_decide)(?![" + WORD + r"'])")
ADMIT_LINE = re.compile("[" + SPACE + "]*admit[" + SPACE + "]*$")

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

def excluded(p):
    parts = p.split(os.sep)
    return any(c in (".lake", ".mochi", "lake-packages") for c in parts)

def walk(dirs):
    """Every `.lean` file under DIR, as the walk has always reported them."""
    out = []
    for d in dirs:
        for root, subs, files in os.walk(d):
            subs[:] = [s for s in subs if s not in (".lake", ".mochi", "lake-packages")]
            for f in files:
                if f.endswith(".lean"): out.append(os.path.join(root, f))
    return out

def check_files(paths):
    found = 0
    for p in paths:
        try:
            src = open(p, encoding="utf-8", errors="replace").read()
        except OSError:
            continue
        code = code_only(src)
        for k, line in enumerate(code.split("\n"), 1):
            if TOK.search(line):
                # admit as a tactic only: skip identifiers like `admit d.L`
                m = TOK.search(line)
                if m.group(1) == "admit" and not ADMIT_LINE.match(line): continue
                print(f"{p}:{k}: {line.strip()}"); found += 1
    print(f"no_sorry_text: {found} found")
    return 1 if found else 0

def main(argv):
    if argv and argv[0] == "--files":
        return check_files([p for p in argv[1:] if p.endswith(".lean") and not excluded(p)])
    if any(arg.startswith("--") for arg in argv):
        print("usage: no_sorry_text.py [DIR ...] | --files FILE ...", file=sys.stderr)
        return 2
    return check_files(walk(argv or ["spec"]))

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
