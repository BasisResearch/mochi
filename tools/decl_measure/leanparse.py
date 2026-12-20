"""A Python port of Mochi's spec/Mochi/Search/Lean.lean declaration extractor,
plus the declaration-unit / interface-hash model of docs/decl-redesign.md.

The port is byte-for-byte faithful to `scan`, `isAsciiIdent`, `isSepLead`,
`seqLen`, `rawTokens`, `components`, `tokens`, `words`, `dropAttrs`,
`isIdentStart`, `identPrefix`, `classify`, `PState.step` and `fileDecls`.
It adds what `Search.Decl` does not record and the interface hash needs:
the declaration's attribute words, and the signature/body split.

NOT YET differentially tested against Search.fileDecls itself. Numbers from
this file are provisional until that test exists.
"""

DECL_KEYWORDS = ["def", "theorem", "lemma", "abbrev", "structure", "inductive",
                 "class", "instance", "axiom", "opaque"]
MODIFIERS = ["private", "protected", "noncomputable", "partial", "unsafe",
             "nonrec", "scoped", "local"]
OTHER_COMMANDS = ["namespace", "section", "end", "open", "variable", "universe",
                  "set_option", "attribute", "example", "mutual", "export", "macro",
                  "macro_rules", "syntax", "notation", "infix", "infixl", "infixr",
                  "prefix", "postfix", "elab", "deriving", "import", "initialize",
                  "omit", "include"]
PROOF_KINDS = ["theorem", "lemma", "axiom"]


def unfoldable(kw):
    return kw not in PROOF_KINDS


def scan(d, s, b):
    """Mochi.Search.scan: strip comments and strings. Returns (code, depth)."""
    out = bytearray()
    i, n = 0, len(b)
    while i < n:
        if d == 0 and s:
            if b[i] == 92 and i + 1 < n:
                i += 2; continue
            if b[i] == 34:
                out.append(32); s = False; i += 1; continue
            i += 1; continue
        if d == 0:
            if b[i] == 45 and i + 1 < n and b[i + 1] == 45:
                return bytes(out), 0
            if b[i] == 47 and i + 1 < n and b[i + 1] == 45:
                out.append(32); d = 1; i += 2; continue
            if b[i] == 34:
                s = True; i += 1; continue
            out.append(b[i]); i += 1; continue
        # d >= 1
        if b[i] == 47 and i + 1 < n and b[i + 1] == 45:
            d += 1; i += 2; continue
        if b[i] == 45 and i + 1 < n and b[i + 1] == 47:
            out.append(32); d -= 1; i += 2; continue
        i += 1
    return bytes(out), d


def is_ascii_ident(c):
    return (65 <= c <= 90) or (97 <= c <= 122) or (48 <= c <= 57) or c in (95, 39, 46, 33, 63)


def is_sep_lead(b, i):
    if b[i] == 0xC2:
        return True
    if b[i] == 0xE2 and i + 1 < len(b):
        x = b[i + 1]
        return x in (0x80, 0x81, 0x94, 0x95, 0x96, 0x97, 0x9F) or (0x86 <= x <= 0x8F)
    return False


def seq_len(c):
    return 1 if c < 0xC0 else 2 if c < 0xE0 else 3 if c < 0xF0 else 4


def raw_tokens(code):
    toks, acc, i, n = [], bytearray(), 0, len(code)
    while i < n:
        c = code[i]
        if c < 0x80:
            if is_ascii_ident(c):
                acc.append(c); i += 1
            else:
                if acc: toks.append(bytes(acc)); acc = bytearray()
                i += 1
        elif is_sep_lead(code, i):
            if acc: toks.append(bytes(acc)); acc = bytearray()
            i += seq_len(c)
        else:
            acc.append(c); i += 1
    if acc: toks.append(bytes(acc))
    return toks


def decode(b):
    try: return b.decode("utf-8")
    except UnicodeDecodeError: return ""


def components(b):
    return [decode(p) for p in b.split(b".") if p]


def is_blank_byte(c):
    return c in (32, 9, 13)


def words(code):
    out = []
    for w in code.split(b" "):
        if not w: continue
        for v in w.split(b"\t"):
            if v: out.append(v)
    return out


def drop_attrs(ws):
    """Mochi.Search.dropAttrs: drop leading @[...] words."""
    in_attr = False
    i = 0
    while i < len(ws):
        w = ws[i]
        if not in_attr:
            if w[:2] == b"@[":
                in_attr = not (w[-1:] == b"]")
                i += 1; continue
            return ws[i:]
        else:
            in_attr = not (w[-1:] == b"]")
            i += 1
    return []


def attr_words(ws):
    """The attribute words dropAttrs discards, in order. Not in Search.Decl;
    the interface hash needs them (a @[simp] changes how others elaborate)."""
    out, in_attr, i = [], False, 0
    while i < len(ws):
        w = ws[i]
        if not in_attr:
            if w[:2] == b"@[":
                out.append(decode(w)); in_attr = not (w[-1:] == b"]"); i += 1; continue
            return out
        else:
            out.append(decode(w)); in_attr = not (w[-1:] == b"]"); i += 1
    return out


def is_ident_start(w):
    if not w: return False
    c = w[0]
    if c < 0x80: return is_ascii_ident(c) and c != 46
    return not is_sep_lead(w, 0)


def ident_prefix(w):
    t = raw_tokens(w)
    return t[0] if t else b""


def classify(code):
    """Mochi.Search.classify. Returns (tag, payload) or None."""
    if not code: return None
    if is_blank_byte(code[0]): return None
    ws = drop_attrs(words(code))
    if not ws:
        return ("other", None) if code[0] == 64 else None
    ws2 = ws[:]
    while ws2 and decode(ws2[0]) in MODIFIERS:
        ws2 = ws2[1:]
    if not ws2: return ("other", None)
    k, rest = ws2[0], ws2[1:]
    kw = decode(k)
    if kw == "namespace":
        return ("nsOpen", components(rest[0] if rest else b""))
    if kw == "section": return ("secOpen", None)
    if kw == "end": return ("close", None)
    if kw == "open":
        ns = []
        for w in rest:
            if is_ident_start(w) and decode(w) not in ("in", "hiding", "renaming"):
                ns.append(components(ident_prefix(w)))
            else: break
        return ("opens", ns)
    if kw in DECL_KEYWORDS:
        if kw == "class" and rest and decode(rest[0]) == "inductive":
            rest = rest[1:]
        if not rest: return ("other", None)
        nm = components(ident_prefix(rest[0]))
        if not is_ident_start(rest[0]) or not nm: return ("other", None)
        return ("decl", (kw, nm))
    if ws != ws2: return ("other", None)
    if kw in OTHER_COMMANDS or code[0] == 35: return ("other", None)
    return None


def qualify(ns, n):
    if n and n[0] == "_root_": return n[1:]
    return ns + n


class Decl:
    __slots__ = ("name", "kind", "path", "line", "ids", "ns", "opens", "attrs",
                 "code_lines", "texts")

    def __init__(self, name, kind, path, line, ids, ns, opens, attrs):
        self.name, self.kind, self.path, self.line = name, kind, path, line
        self.ids, self.ns, self.opens, self.attrs = ids, ns, opens, attrs
        self.code_lines = []   # comment-stripped code of each line, in order
        self.texts = []        # raw text of each line, in order


def file_decls(path, lines):
    """Mochi.Search.fileDecls, extended with attrs and per-line code.

    `lines` is a list of (line_id, raw_text_bytes) in file order."""
    depth = 0
    stack = []          # list of (pushed_ns_components, opens_to_restore)
    opens = []
    cur = None
    pend = []           # (line_no, id, is_blank_text, text, code)
    out = []

    def cur_ns():
        ns = []
        for comp, _ in reversed(stack): ns = ns + comp
        return ns

    def flush():
        nonlocal cur, pend
        if cur is not None:
            out.append(cur); cur = None
        pend = []

    for i, (lid, text) in enumerate(lines):
        no = i + 1
        code, depth = scan(depth, False, text)
        c = classify(code)
        tag = c[0] if c else None
        if tag == "decl":
            kw, n = c[1]
            doc = list(pend)
            while doc and doc[0][2]:
                doc = doc[1:]
            ns_now = cur_ns()
            flush()
            attrs = attr_words(words(code))
            ids = [d[1] for d in doc] + [lid]
            texts = [d[3] for d in doc] + [text]
            codes = [d[4] for d in doc] + [code]
            cur = Decl(qualify(ns_now, n), kw, path,
                       doc[0][0] if doc else no, ids, ns_now, list(opens), attrs)
            cur.texts = texts
            cur.code_lines = codes
            pend = []
        elif tag == "other":
            flush()
        elif tag == "nsOpen":
            flush(); stack.insert(0, (c[1], list(opens)))
        elif tag == "secOpen":
            flush(); stack.insert(0, ([], list(opens)))
        elif tag == "close":
            flush()
            if stack:
                _, os_ = stack.pop(0); opens = os_
        elif tag == "opens":
            flush(); opens = opens + c[1]
        else:
            if all(is_blank_byte(ch) for ch in code):
                pend.append((no, lid, all(is_blank_byte(ch) for ch in text), text, code))
            else:
                if cur is None:
                    pend = []
                else:
                    cur.ids = cur.ids + [d[1] for d in pend] + [lid]
                    cur.texts = cur.texts + [d[3] for d in pend] + [text]
                    cur.code_lines = cur.code_lines + [d[4] for d in pend] + [code]
                    pend = []
    flush()
    return out


OPEN_B = {40: 41, 91: 93, 123: 125}


def sig_body(decl):
    """Split a unit's code into (sig, body) at the first top-level `:=`.

    `:=` inside brackets is a default argument, not the start of a body, so
    bracket depth is tracked. No `:=` (axiom, opaque, structure, inductive):
    the whole unit is the signature."""
    depth = 0
    for li, code in enumerate(decl.code_lines):
        j = 0
        while j < len(code):
            ch = code[j]
            if ch in OPEN_B: depth += 1
            elif ch in (41, 93, 125): depth -= 1
            elif depth == 0 and ch == 58 and j + 1 < len(code) and code[j + 1] == 61:
                sig = decl.code_lines[:li] + [code[:j + 2]]
                body = [code[j + 2:]] + decl.code_lines[li + 1:]
                return sig, body
            j += 1
    return list(decl.code_lines), []


def iface_of(decl):
    """docs/decl-redesign.md section 4: everything a dependent's elaboration
    can observe. The body only for unfoldable keywords."""
    sig, body = sig_body(decl)
    return (decl.kind,
            tuple(decl.name),
            (tuple(decl.ns), tuple(tuple(o) for o in decl.opens)),
            tuple(decl.attrs),
            tuple(s.strip() for s in sig),
            tuple(b.strip() for b in body) if unfoldable(decl.kind) else ())


def iface_minus(decl):
    """Arm I-minus: the control with the proof body IN the hash."""
    sig, body = sig_body(decl)
    return (decl.kind, tuple(decl.name),
            (tuple(decl.ns), tuple(tuple(o) for o in decl.opens)),
            tuple(decl.attrs),
            tuple(s.strip() for s in sig), tuple(b.strip() for b in body))


def layer(path, lines):
    """The declaration layer: units keyed by (name, ordinal), plus context ids."""
    ds = file_decls(path, lines)
    seen = {}
    units = []
    in_unit = set()
    for d in ds:
        key = tuple(d.name)
        o = seen.get(key, 0); seen[key] = o + 1
        units.append((key, o, d))
        in_unit.update(d.ids)
    ctx = [lid for lid, _ in lines if lid not in in_unit]
    return units, ctx


def iface_writes(before, after, minus=False):
    """The interface pairs a step writes: for each key whose interface changed,
    the old pair and the new one; nothing for an unchanged interface."""
    f = iface_minus if minus else iface_of
    b = {(k, o): f(d) for k, o, d in before[0]}
    a = {(k, o): f(d) for k, o, d in after[0]}
    out = []
    for key in sorted(set(b) | set(a)):
        x, y = b.get(key), a.get(key)
        if x != y:
            out.append((key, x)); out.append((key, y))
    return out


# ---------------------------------------------------------------------------
# Name resolution.
#
# A token may only name a declaration Lean can see, i.e. one in the import
# closure of the file it is written in. Resolving against every declaration in
# the repository instead is WRONG and not subtly so: `main` is declared in 133
# files of this repository and `mem` in one, so every local variable or binder
# called `main`, `mem`, `f` or `d` resolved to an unrelated declaration. That
# inflated read sets by two orders of magnitude and made arm I flag landings
# arm F did not, which is how the bug was caught -- the refinement check of
# statement (c0), IStale -> Stale, failing on measured data.

def prefixes(n):
    return [tuple(n[:k]) for k in range(len(n) + 1)]


def scopes(d):
    """`Search.Decl.scopes`: the namespaces a token written in `d` resolves in."""
    ps = prefixes(d.ns) + prefixes(list(d.name)[:-1])
    out = list(ps)
    for o in d.opens:
        for p in ps:
            out.append(tuple(list(p) + list(o)))
    return out


def tokens_of(d):
    out = []
    for code in d.code_lines:
        for t in raw_tokens(code):
            if t[0:1].isdigit():
                continue
            n = components(t)
            if n:
                out.append(tuple(n))
    return out


def used_by(d, visible):
    """The declarations `d` names, resolved only against `visible` -- the names
    in the import closure of `d`'s own file."""
    sc = scopes(d)
    s = set()
    for t in tokens_of(d):
        for pfx in sc:
            c = tuple(list(pfx) + list(t))
            if c in visible and c != tuple(d.name):
                s.add(c)
                break
    return s


def used_by_keyed(d, visible_by_name):
    """As `used_by`, but returns (file, name) pairs: the DECLARATION KEY, not
    just the name. `visible_by_name` maps a visible qualified name to the file
    that declares it.

    The file component is not decoration. 133 files of this repository declare
    something called `main`, so a read set keyed on names alone lets a landing
    be flagged by a write to an unrelated file that happens to declare the same
    name -- which showed up as arm I flagging two landings arm F did not, i.e.
    as a failure of statement (c0). Keying on (file, name), as `DKey` does,
    makes the refinement hold by construction: the file is in the reader's
    import closure, so any write to it is an arm F witness too."""
    sc = scopes(d)
    s = set()
    for t in tokens_of(d):
        for pfx in sc:
            c = tuple(list(pfx) + list(t))
            if c in visible_by_name and c != tuple(d.name):
                s.add((visible_by_name[c], c))
                break
    return s


def scan_comments_only(d, b):
    """Strip comments but KEEP string literals.

    `Search.scan` replaces string contents with a space, which is right for
    tokenising but wrong for an interface hash: a string literal is part of a
    definition's elaborated value, so changing one changes what dependents can
    unfold. Measured consequence: Mochi's change 1887 edits a refusal message
    inside a `def` in `spec/Mochid.lean`, and against `scan` the declaration
    looks untouched, so it was counted proof-only when it is not. The elaborator
    (D2) never has this problem — it compares `Expr`s, and two different string
    literals are different expressions."""
    out = bytearray()
    i, n = 0, len(b)
    instr = False
    while i < n:
        if instr:
            out.append(b[i])
            if b[i] == 92 and i + 1 < n:
                out.append(b[i + 1]); i += 2; continue
            if b[i] == 34:
                instr = False
            i += 1; continue
        if d == 0:
            if b[i] == 45 and i + 1 < n and b[i + 1] == 45:
                return bytes(out), 0
            if b[i] == 47 and i + 1 < n and b[i + 1] == 45:
                out.append(32); d = 1; i += 2; continue
            if b[i] == 34:
                out.append(b[i]); instr = True; i += 1; continue
            out.append(b[i]); i += 1; continue
        if b[i] == 47 and i + 1 < n and b[i + 1] == 45:
            d += 1; i += 2; continue
        if b[i] == 45 and i + 1 < n and b[i + 1] == 47:
            out.append(32); d -= 1; i += 2; continue
        i += 1
    return bytes(out), d


def iface_lines(decl, raw_lines):
    """The unit's lines with comments stripped but strings kept, for hashing."""
    out, depth = [], 0
    for lid in decl.ids:
        txt = raw_lines.get(lid)
        if txt is None:
            continue
        code, depth = scan_comments_only(depth, txt)
        out.append(code)
    return out
