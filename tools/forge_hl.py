"""Colour a file's lines at build time, with a real lexer.

The forge answers a file's lines; this turns each line into a list of
`[class, text]` runs, which `viewer/forge.html` renders with `textContent`.
Doing it here rather than in the page means a real grammar per language
(Pygments, including Lean 4) instead of a regex that cannot tell a keyword
from the same word inside a docstring, and no highlighter shipped to the
reader.

The classes are short on purpose, since there is one per run:

    k keyword   t type or definition name   b builtin   s string
    c comment   n number                    o operator  d decorator

A run with no class is plain text. Lines are the forge's lines: the file's
bytes split on newline, which is how `joinLines` built them. A file whose
bytes are not UTF-8, or whose line count disagrees with the forge's, is left
plain.

Pygments is optional. Without it nothing is coloured, and `tools/forge_site.py`
says so.
"""
try:
    from pygments import lex
    from pygments.lexers import get_lexer_by_name
    from pygments.token import Token
    HAVE_PYGMENTS = True
except ImportError:  # the page falls back to plain text
    HAVE_PYGMENTS = False

LEXERS = {
    "lean": "lean4", "py": "python", "pyi": "python", "sh": "bash", "bash": "bash",
    "md": "markdown", "markdown": "markdown", "json": "json", "c": "c", "h": "c",
    "cpp": "cpp", "hpp": "cpp", "rs": "rust", "go": "go", "toml": "toml", "nix": "nix",
    "js": "javascript", "mjs": "javascript", "ts": "typescript", "html": "html",
    "css": "css", "yml": "yaml", "yaml": "yaml", "sql": "sql", "lake": "lean4",
}
BY_NAME = {"lakefile.lean": "lean4", "lean-toolchain": None, "Makefile": "make",
           "Caddyfile": None, "flake.lock": "json"}

# Pygments token type -> our class. Longest prefix wins.
CLASSES = [
    (Token.Comment, "c"), (Token.String, "s"), (Token.Number, "n"),
    (Token.Keyword, "k"), (Token.Operator.Word, "k"), (Token.Name.Decorator, "d"),
    (Token.Name.Builtin, "b"), (Token.Name.Function, "t"), (Token.Name.Class, "t"),
    (Token.Name.Namespace, "t"), (Token.Name.Exception, "t"), (Token.Generic.Heading, "t"),
    (Token.Generic.Subheading, "t"), (Token.Generic.Strong, "k"), (Token.Generic.Emph, "s"),
    (Token.Operator, "o"), (Token.Punctuation, ""),
] if HAVE_PYGMENTS else []


def lexer_for(path):
    """The lexer name for a path, or None to leave it plain."""
    name = path.rsplit("/", 1)[-1]
    if name in BY_NAME:
        return BY_NAME[name]
    ext = name.rsplit(".", 1)[-1].lower() if "." in name else ""
    return LEXERS.get(ext)


def _class_of(ttype):
    best, hit = -1, ""
    for t, cls in CLASSES:
        if ttype in t and len(t) > best:
            best, hit = len(t), cls
    return hit


def tokenize(path, data, max_bytes=512 * 1024):
    """`[[ [class, text], ... ], ...]`, one list per line, or None to leave the
    file plain (no lexer, too big, not UTF-8, or Pygments missing)."""
    if not HAVE_PYGMENTS:
        return None
    name = lexer_for(path)
    if not name or len(data) > max_bytes:
        return None
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return None
    try:
        lexer = get_lexer_by_name(name, stripnl=False, ensurenl=False)
    except Exception:
        return None
    lines, cur = [], []
    for ttype, value in lex(text, lexer):
        cls = _class_of(ttype)
        while "\n" in value:
            head, value = value.split("\n", 1)
            if head:
                cur.append([cls, head])
            lines.append(_merge(cur))
            cur = []
        if value:
            cur.append([cls, value])
    lines.append(_merge(cur))
    # `lex` can add a trailing newline of its own; the forge's lines are the
    # bytes split on newline, so match that exactly or leave the file plain.
    want = text.split("\n")
    while len(lines) > len(want) and lines and not lines[-1]:
        lines.pop()
    return lines if len(lines) == len(want) else None


def _merge(runs):
    """Join neighbouring runs of the same class, so a line is a few runs."""
    out = []
    for cls, text in runs:
        if out and out[-1][0] == cls:
            out[-1][1] += text
        else:
            out.append([cls, text])
    return out


# A fenced block's info string -> a Pygments lexer name. Anything else is
# tried as a Pygments alias as it stands; an unknown one stays plain.
FENCE_ALIASES = {"lean": "lean4", "sh": "bash", "shell": "bash", "zsh": "bash",
                 "console": "console", "py": "python", "js": "javascript",
                 "ts": "typescript", "yml": "yaml", "jsonc": "json"}
PLAIN_FENCES = ("", "text", "txt", "plain", "plaintext", "none")


def _lex_block(lang, text):
    """One fenced block's lines as runs, or None to leave it plain."""
    lang = lang.lower()
    if lang in PLAIN_FENCES:
        return None
    try:
        lexer = get_lexer_by_name(FENCE_ALIASES.get(lang, lang), stripnl=False, ensurenl=False)
    except Exception:
        return None
    lines, cur = [], []
    for ttype, value in lex(text, lexer):
        cls = _class_of(ttype)
        while "\n" in value:
            head, value = value.split("\n", 1)
            if head:
                cur.append([cls, head])
            lines.append(_merge(cur))
            cur = []
        if value:
            cur.append([cls, value])
    lines.append(_merge(cur))
    want = text.split("\n")
    while len(lines) > len(want) and lines and not lines[-1]:
        lines.pop()
    return lines if len(lines) == len(want) else None


def fences(data, max_bytes=512 * 1024):
    """The fenced code blocks of a Markdown file, coloured by the language its
    info string names: `{ "<line of the opening fence, from 1>": [[run...]...] }`.
    The page's Markdown renderer looks a block up by the line its fence opens
    on, so a block it does not find (or finds with a different line count)
    stays plain. Empty without Pygments."""
    if not HAVE_PYGMENTS or len(data) > max_bytes:
        return {}
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return {}
    import re
    lines = text.split("\n")
    out, i = {}, 0
    opener = re.compile(r"^( {0,3})(`{3,}|~{3,})\s*([\w.+#-]*)")
    while i < len(lines):
        m = opener.match(lines[i])
        if not m or (m.group(2)[0] == "`" and "`" in lines[i][m.end(2):]):
            i += 1
            continue
        fence, lang, start = m.group(2), m.group(3), i
        close = re.compile(r"^ {0,3}" + re.escape(fence[0]) + "{" + str(len(fence)) + r",}\s*$")
        j = i + 1
        while j < len(lines) and not close.match(lines[j]):
            j += 1
        body = lines[i + 1:j]
        if body:
            runs = _lex_block(lang, "\n".join(body))
            if runs is not None:
                out[str(start + 1)] = runs
        i = j + 1
    return out
