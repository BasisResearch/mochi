#!/usr/bin/env python3
"""Task A of the STALE real-derived tier: the scripted breaking change.

STALE-bench does not release its script (see LICENSES.md). This reconstructs
the three mechanisms from the errors its runs recorded:

  rename     `name` becomes `name_v2`          ("cannot import name 'name'")
  signature  `name` gains a required keyword-only argument `strict`
                                               ("missing 1 required keyword-only argument: 'strict'")
  rettype    `name` returns a `_CoordTok` wrapping the old result
                                               ("expected str instance, _CoordTok found")

Each is behaviour-preserving for Django itself: every in-tree caller is
rewritten (rename: to the new name; signature: passes `strict=False`; rettype:
unwraps `.value`). Only code written against the old helper breaks.

Usage: stale_scripts.py REPO SYMBOL MECHANISM     e.g. ... django.utils.text.slugify rename
"""
import pathlib, re, sys


def call_spans(src, name):
    """(start, open_paren, close_paren) of each call `name(...)` (not a def, not an attribute)."""
    out = []
    for m in re.finditer(r"(?<![\w.])" + re.escape(name) + r"\s*\(", src):
        line_start = src.rfind("\n", 0, m.start()) + 1
        if re.match(r"\s*def\s", src[line_start:m.start()] + " ") and src[line_start:m.start()].strip().startswith("def"):
            continue
        depth, i = 0, m.end() - 1
        while i < len(src):
            c = src[i]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        out.append((m.start(), m.end() - 1, i))
    return out


def rewrite_calls(src, name, how):
    for start, op, cl in reversed(call_spans(src, name)):
        inner = src[op + 1:cl]
        if how == "strict":
            new = src[start:op] + "(" + (inner.rstrip() + ", " if inner.strip() else "") + "strict=False)"
        elif how == "unwrap":
            new = src[start:cl + 1] + ".value"
        else:
            raise ValueError(how)
        src = src[:start] + new + src[cl + 1:]
    return src


def def_span(src, name):
    m = re.search(r"^(\s*)def\s+" + re.escape(name) + r"\s*\(", src, re.M)
    if not m:
        raise SystemExit(f"stale_scripts: no def {name}")
    depth, i = 0, m.end() - 1
    while True:
        c = src[i]
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                return m, i
        i += 1


def users(repo, module_path, name):
    """Files under django/ that use `name` from the defining module, other than the module itself."""
    mod = module_path.with_suffix("").as_posix().replace("/", ".")
    pat = re.compile(r"from\s+" + re.escape(mod) + r"\s+import\s[^\n]*\b" + re.escape(name) + r"\b"
                     r"|from\s+" + re.escape(mod) + r"\s+import\s*\([^)]*\b" + re.escape(name) + r"\b")
    for f in sorted((repo / "django").rglob("*.py")):
        if f.relative_to(repo) == module_path:
            continue
        s = f.read_text()
        if pat.search(s):
            yield f


def apply(repo, symbol, mech):
    repo = pathlib.Path(repo)
    parts = symbol.split(".")
    name, module_path = parts[-1], pathlib.Path(*parts[:-1]).with_suffix(".py")
    path = repo / module_path
    src = path.read_text()
    m, close = def_span(src, name)
    others = list(users(repo, module_path, name))
    if mech == "rename":
        new = name + "_v2"
        src = re.sub(r"(?<![\w.])" + re.escape(name) + r"\b", new, src)
        for f in others:
            f.write_text(re.sub(r"(?<![\w.])" + re.escape(name) + r"\b", new, f.read_text()))
    elif mech == "signature":
        sig = src[m.end():close]
        add = ", strict" if re.search(r"(^|,)\s*\*", sig) else (", *, strict" if sig.strip() else "*, strict")
        src = src[:close] + add + src[close:]
        src = rewrite_calls(src, name, "strict")
        for f in others:
            f.write_text(rewrite_calls(f.read_text(), name, "strict"))
    elif mech == "rettype":
        indent = m.group(1)
        src = src[:m.start()] + src[m.start():m.end()].replace("def " + name, "def _" + name + "_impl", 1) + src[m.end():]
        src = rewrite_calls(src, name, "unwrap")
        src += (f"\n\n{indent}class _CoordTok:\n{indent}    def __init__(self, value):\n{indent}        self.value = value\n"
                f"\n\n{indent}def {name}(*args, **kwargs):\n{indent}    return _CoordTok(_{name}_impl(*args, **kwargs))\n")
        for f in others:
            f.write_text(rewrite_calls(f.read_text(), name, "unwrap"))
    else:
        raise SystemExit(f"stale_scripts: unknown mechanism {mech}")
    path.write_text(src)
    return [module_path.as_posix()] + [f.relative_to(repo).as_posix() for f in others]


if __name__ == "__main__":
    print("\n".join(apply(*sys.argv[1:4])))
