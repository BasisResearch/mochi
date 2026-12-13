#!/usr/bin/env python3
"""The board, one file per item: `coord/tasks/<ID>.json`.

Why. Every agent edits the board, so `coord/tasks.json` was the one file the
whole fleet wrote. Line conflicts on it already merge per task and per field
(C15d, `spec/Mochi/Fields/Board.lean`), but a landing that re-creates the file
from an old base makes a *tree* conflict on it, and one unresolved conflict on
the base refuses every later landing (`Agent.undecided`): on 2026-12-11 that
froze the fleet for hours. One file per item means two agents editing
different items write different paths and never meet.

The layout. Each item file holds **one task, in the board's own bytes**:

    json.dumps([task], indent=1, ensure_ascii=False) + "\\n"

That is the layout `Fields.Board.readBoard` reads, so an item file gets the
same proved per-field merge as the whole board did: two agents appending to
one item's `detail` merge as base + main's + the workspace's, and the same
field changed on both sides is a conflict naming the task and the field
(`Impl.Agent.Cli.isBoard` matches `coord/tasks/*.json` as well as the old
`coord/tasks.json`).

The order. The board's order carries meaning (groups, and "Past milestones"
last), so each item file keeps an `"ord"` integer, written last so the task's
own fields keep their order and their bytes. `assemble` sorts by `(ord, id)`
and drops `ord`; an item written without one goes last and `check` says so, so **the assembled board is byte-for-byte the board the
dashboard, the renderer and the forge already read**. A shared order file
would be a hot file again; `ord` is per item, and two agents choosing the same
number is harmless (ties break by id).

Not in the repository. Nothing writes the assembled board into a workspace:
Mochi walks every file it finds (`Impl.Cli.skipDir` skips only `.mochi`,
`.git` and `.lake`), so a generated copy in the tree would be landed and hot
again. `coord/render.sh` assembles into a temporary directory instead.

    board.py assemble DIR [OUT]   the items as one board (stdout, or OUT)
    board.py split BOARD DIR      one file per item (the migration; idempotent)
    board.py check DIR            ids, file names, layout, order, round trip
    board.py path DIR ID          the file item ID lives in
    board.py ids DIR              every id, in board order

`assemble` and `load` are what other tools should call; `coord/tracker.py` and
`coord/render.sh` do.
"""
import json, os, sys

ORD = "ord"
STEP = 10


def item_bytes(task):
    """An item file's bytes: the task as a one-task board."""
    return json.dumps([task], indent=1, ensure_ascii=False) + "\n"


def board_bytes(tasks):
    """The assembled board's bytes, as the board has always been written."""
    return json.dumps(tasks, indent=1, ensure_ascii=False) + "\n"


def file_name(task_id):
    """The file an item lives in. Ids are `[A-Za-z0-9._-]+` (checked)."""
    return str(task_id) + ".json"


def ok_id(task_id):
    return (isinstance(task_id, str) and task_id != "" and ".." not in task_id
            and all(c.isalnum() or c in "._-" for c in task_id))


def read_item(path):
    """The one task an item file holds, with its `ord`. Raises on any other layout."""
    raw = open(path, encoding="utf-8").read()
    d = json.loads(raw)
    if not (isinstance(d, list) and len(d) == 1 and isinstance(d[0], dict)):
        raise ValueError("%s: not a one-task board" % path)
    if item_bytes(d[0]) != raw:
        raise ValueError("%s: not in the board's layout "
                         "(json.dumps([task], indent=1, ensure_ascii=False) + newline)" % path)
    return d[0]


def load(dirpath):
    """Every item, in board order, with `ord` kept. Raises on a bad directory."""
    items = []
    for name in sorted(os.listdir(dirpath)):
        if not name.endswith(".json") or name.startswith("."):
            continue
        t = read_item(os.path.join(dirpath, name))
        if file_name(t.get("id")) != name:
            raise ValueError("%s: holds id %r" % (name, t.get("id")))
        items.append(t)
    ids = [t.get("id") for t in items]
    dup = {i for i in ids if ids.count(i) > 1}
    if dup:
        raise ValueError("ids in more than one file: %s" % ", ".join(sorted(map(str, dup))))
    items.sort(key=lambda t: (t.get(ORD) if isinstance(t.get(ORD), int) else 1 << 30, str(t.get("id"))))
    return items


def assemble(dirpath):
    """The board the dashboard and the renderer read: the items in order, without `ord`."""
    out = []
    for t in load(dirpath):
        t = dict(t)
        t.pop(ORD, None)
        out.append(t)
    return out


def split(board_path, dirpath):
    """One file per item. Keeps each task's bytes; adds `ord` from its place.
    Idempotent: running it again on the assembled board rewrites the same files.
    Returns (written, removed)."""
    tasks = json.load(open(board_path, encoding="utf-8"))
    if not isinstance(tasks, list):
        raise ValueError("%s: not a board" % board_path)
    bad = [t.get("id") for t in tasks if not ok_id(t.get("id"))]
    if bad:
        raise ValueError("ids that are not file names: %s" % bad)
    ids = [t["id"] for t in tasks]
    dup = {i for i in ids if ids.count(i) > 1}
    if dup:
        raise ValueError("ids more than once in the board: %s" % ", ".join(sorted(dup)))
    os.makedirs(dirpath, exist_ok=True)
    written = []
    for i, t in enumerate(tasks):
        t = dict(t)
        t.pop(ORD, None)
        t[ORD] = (i + 1) * STEP
        p = os.path.join(dirpath, file_name(t["id"]))
        b = item_bytes(t)
        if not os.path.exists(p) or open(p, encoding="utf-8").read() != b:
            open(p, "w", encoding="utf-8").write(b)
        written.append(os.path.basename(p))
    keep = set(written)
    removed = []
    for name in sorted(os.listdir(dirpath)):
        if name.endswith(".json") and not name.startswith(".") and name not in keep:
            os.remove(os.path.join(dirpath, name))
            removed.append(name)
    return written, removed


def check(dirpath):
    """What a landing cannot check for us: ids, file names, layout, order, round trip.

    A missing `ord` is a note, not a problem: the item simply goes last
    (`load`), and a new item written without one must never stop the board
    assembling for everyone else.
    """
    items = load(dirpath)                      # ids unique, names match, layout exact
    problems, notes = [], []
    for t in items:
        if not ok_id(t.get("id")):
            problems.append("id %r is not a file name" % t.get("id"))
        if not isinstance(t.get(ORD), int):
            notes.append("%s: no %r, so it goes last; add one to place it"
                         % (t.get("id"), ORD))
    b = board_bytes(assemble(dirpath))
    if json.loads(b) != [{k: v for k, v in t.items() if k != ORD} for t in items]:
        problems.append("the assembled board does not read back as its items")
    return items, problems, notes


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    cmd = argv[1]
    if cmd == "assemble":
        b = board_bytes(assemble(argv[2]))
        if len(argv) > 3:
            open(argv[3], "w", encoding="utf-8").write(b)
        else:
            sys.stdout.write(b)
        return 0
    if cmd == "split":
        written, removed = split(argv[2], argv[3])
        print("split: %d item file(s) in %s%s" %
              (len(written), argv[3], (", %d removed" % len(removed)) if removed else ""))
        return 0
    if cmd == "check":
        try:
            items, problems, notes = check(argv[2])
        except ValueError as e:
            print("board: %s" % e)
            return 1
        for n in notes:
            print("board: note: %s" % n)
        for p in problems:
            print("board: %s" % p)
        if problems:
            return 1
        print("board: %d item(s), one file each, in the board's layout" % len(items))
        return 0
    if cmd == "path":
        print(os.path.join(argv[2], file_name(argv[3])))
        return 0
    if cmd == "ids":
        for t in load(argv[2]):
            print(t.get("id"))
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
