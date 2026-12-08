#!/usr/bin/env python3
"""Print the transitive import closure of a root module, one module per line,
dependencies first. Reads `import` lines from the sources (Lean's own sources
for Init/Std/Lean/Lake, the package's otherwise)."""
import os, re, sys
root, pkg, leansrc = sys.argv[1], sys.argv[2], sys.argv[3]
def path(m):
    rel = m.replace('.', '/') + '.lean'
    for base in (pkg, leansrc):
        p = os.path.join(base, rel)
        if os.path.exists(p): return p
    raise SystemExit(f'no source for {m}')
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)')
def deps(m):
    out, prelude = [], False
    for line in open(path(m), encoding='utf-8'):
        s = line.strip()
        if s.startswith('prelude'): prelude = True
        mt = imp.match(line)
        if mt: out.append(mt.group(1))
        elif s and not s.startswith(('--', '/-', 'module', 'prelude', 'import', 'public', 'meta')) and not s.startswith('-'):
            if s.startswith(('namespace', 'open', 'set_option', '@[', 'def', 'theorem', 'section', 'universe', 'variable', '#', 'noncomputable', 'private', 'structure', 'inductive', 'abbrev', 'instance', 'class')): break
    if not prelude and m != 'Init' and not m.startswith('Init.'): out.append('Init')
    return out
seen, order = set(), []
sys.setrecursionlimit(100000)
def visit(m):
    if m in seen: return
    seen.add(m)
    for d in deps(m): visit(d)
    order.append(m)
visit(root)
print('\n'.join(order))
