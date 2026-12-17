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
Scope (C31-R-textgate-scope). By default every `.lean` file under DIR is read:
941 of them here, on every run, before every land. A project may instead say
that the check covers the files a change writes, with `scope written` in
`.mochi/textgate`; then `--change WS` reads only the files `mochi workspace
status WS` reports as changed or added. The setting is read exactly as
`Mochi.Remote.TextGate.parseSetting` reads it (one directive a line, unknown
directives ignored), and absent or unparsed means the full scan, so a project
has to opt in. What the scope leaves out is what the base holds byte for byte,
and the base landed through this same rule: `findingFor_written_complete` in
`spec/Mochi/Remote/TextScope.lean` is that obligation, stated.

Usage: tools/no_sorry_text.py DIR...              (exit 0 clean, 1 found)
       tools/no_sorry_text.py --change WS DIR...  the project's setting decides
       tools/no_sorry_text.py --files FILE...     exactly these files
"""
import importlib.util, json, os, re, subprocess, sys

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

SETTING_FILE = os.path.join(".mochi", "textgate")

def words(line):
    """`Mochi.Search.words`: blanks are space and tab only, empties dropped. A
    trailing CR is part of the word there, so a CRLF setting file does not
    match, and the default stands -- the same on both sides."""
    out = []
    for w in line.split(" "):
        out.extend(x for x in w.split("\t") if x)
    return out

def setting_path(start="."):
    """The project's setting file. The gate reads `.mochi/textgate` beside the
    store, and this script is run from the store OR from inside a workspace, so
    it looks upward: a workspace's own `.mochi` carries no setting, so the walk
    reaches the store's. `$MOCHI_TEXTGATE` names a file outright (the tests)."""
    env = os.environ.get("MOCHI_TEXTGATE")
    if env: return env
    d = os.path.abspath(start)
    while True:
        f = os.path.join(d, SETTING_FILE)
        if os.path.exists(f): return f
        parent = os.path.dirname(d)
        if parent == d: return None
        d = parent

def setting_scope(start="."):
    """`.mochi/textgate` as `TextGate.parseSetting` reads it: the last directive
    wins, anything else is ignored, absent is the default."""
    f = setting_path(start)
    if f is None: return "all"
    try:
        with open(f, encoding="utf-8", errors="replace") as fh:
            text = fh.read()
    except OSError:
        return "all"
    scope = "all"
    for line in text.split("\n"):
        w = words(line)
        if w == ["scope", "written"]: scope = "written"
        elif w == ["scope", "all"]: scope = "all"
    return scope

def ws_dir(ws):
    """`Impl.Agent.wsDir`: a name is `ws/NAME`, anything with a `/` is a path."""
    return ws if "/" in ws else os.path.join("ws", ws)

def resolve_ws(ws):
    """The name `mochi workspace status` takes, and the directory its paths are
    relative to. Run from the store, `WS` is a workspace name beside it; run
    from inside the workspace -- which is where an agent runs this script and
    its DIRs -- `.` names the one it is in, and mochi answers from there too
    (`a workspace command started inside ws/NAME runs from the store's
    directory as if started there`)."""
    if ws in (".", ""):
        return os.path.basename(os.path.abspath(".")), "."
    if os.path.isdir(os.path.join(ws_dir(ws), ".mochi")):
        return os.path.basename(os.path.abspath(ws_dir(ws))), ws_dir(ws)
    if os.path.isdir(os.path.join(ws, ".mochi")):
        return os.path.basename(os.path.abspath(ws)), ws
    return ws, ws_dir(ws)

def written_paths(ws, d):
    """The files the workspace's change writes, from `mochi workspace status`:
    its `changed` and `added`. `None` when the status cannot be had (no client,
    a store that will not answer), and then the caller keeps the full scan --
    an unreadable status may never narrow what the check reads."""
    mochi = os.environ.get("MOCHI", "mochi")
    try:
        r = subprocess.run([mochi, "workspace", "status", ws, "--json"],
                           capture_output=True, text=True, timeout=900)
    except (OSError, subprocess.SubprocessError):
        return None
    try:
        obj = json.loads(r.stdout.strip().split("\n")[-1])
    except (ValueError, IndexError):
        return None
    if not obj.get("ok"): return None
    return [os.path.normpath(os.path.join(d, p)) for p in
            list(obj.get("changed", [])) + list(obj.get("added", []))]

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

def under(p, dirs):
    """A written path the run was asked about: inside one of the DIRs, or the
    DIR itself. Paths are compared by components, so `specs` is not `spec`."""
    pp = os.path.normpath(p).split(os.sep)
    for d in dirs:
        dd = os.path.normpath(d).split(os.sep)
        if dd == ["."] or pp[:len(dd)] == dd: return True
    return False

def main(argv):
    if argv and argv[0] == "--files":
        return check_files([p for p in argv[1:] if p.endswith(".lean") and not excluded(p)])
    ws = None
    if argv and argv[0] == "--change":
        if len(argv) < 2:
            print("usage: no_sorry_text.py --change WS [DIR...]", file=sys.stderr); return 2
        ws, argv = argv[1], argv[2:]
    dirs = argv or ["spec"]
    if ws is None or setting_scope() != "written":
        return check_files(walk(dirs))
    name, d = resolve_ws(ws)
    paths = written_paths(name, d)
    if paths is None:
        print(f"no_sorry_text: no status for {name}, reading every file", file=sys.stderr)
        return check_files(walk(dirs))
    scoped = [p for p in paths if p.endswith(".lean") and not excluded(p)
              and under(os.path.relpath(p, d), dirs)]
    print(f"no_sorry_text: scope written, {len(scoped)} of {len(paths)} written files")
    return check_files(scoped)

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
