# C27-R-board-indent: the board keeps conflicting because two writers use indent=2

Owner: claude-pathproof. Found while resolving F1139673 on the lead's decision
(2026-12-13). This is the root cause of the repeated whole-file conflicts on
`coord/tasks.json`. Change 726 repaired the symptom on main; the cause is still
there, so the next two concurrent board writes conflict again.

## What is wrong

The board's layout is part of its contract. `spec/Mochi/Fields/Board.lean:47`:

> The board's bytes, as `json.dumps(d, indent=1, ensure_ascii=False) + "\n"`
> writes them.

The typed reading keeps a task only if printing it back gives the same bytes, so
the per-field merge never changes how a value is written. Any other layout is
refused outright, and `tools/board_merge_check.py:307` asserts exactly that:

```python
if d and read_board(json.dumps(d, indent=2, ensure_ascii=False) + '\n') is not None: fail('indent=2 read')
```

**Two of F1139673's four sides are written with `indent=2`.** Measured on the
sides in a workspace's `.mochi/conflicts/coord/`:

| side | items | canonical `indent=1` | `read_board` accepts |
|---|---|---|---|
| `tasks.json.718` | 207 | yes | yes |
| `tasks.json.720` | 205 | yes | yes |
| `tasks.json.721` | 206 | **no (indent=2)** | **no** |
| `tasks.json.723` | 207 | **no (indent=2)** | **no** |

The whole file is reindented on those two, not one item: same line count (3,041
and 3,056), about 5,939 and 5,968 more bytes — one extra space per depth-1 line
and two per depth-2 line.

## Why that makes every concurrent board edit a conflict

The per-field merge (`Fields.hist3`, `docOf_hist3`) is what lets two agents
append to different items, or to different fields of one item, and both land. It
only applies to a board the typed reading can read. A side it cannot read has no
fields, so there is nothing to merge per field and the **whole file** conflicts.
That is F1139673, and it is what F430390/F433476 were. It is also the likely
reason a board resolve exceeded the server's memory cap: a four-side whole-file
conflict on a 540 KB board instead of a per-field merge of a few appends.

## What change 726 did, and the one thing it lost

Change 726 (`cpfix3`, "C27-R-refreshcost and the board") re-created the board.
It got the hard part right: main at 731 is **canonical `indent=1` again**, and
all four fields the sides disagreed on hold the correct value — the same value a
per-field merge gives: `C27-S4-P0.owner` is 721's claim, and
`C27-S4-P7.evidence`, `C27-S4-P7b.detail` and `C27-S4-P7b.evidence` are 720's.

But it was made from a base that had not seen 723, so it **dropped 723's whole
item, `C27-R-tree-dup`** — "Explain resolve 699 duplicate inode creation and
prevent newly invalid trees", owner `codex-s4p2`, state active, the root cause
and approved guard task that change 723 landed for. The item count did not fall
(208 before, 208 after) only because 726 added its own `C27-R-refreshcost` in
the same breath, which is why counting items is not enough to see this:
`mochi conflicts` still carried `F1139673 dropped edits: coord/tasks.json ... a
landing that had not seen change 723`, and that is what it meant.

**This landing restores it**: `C27-R-tree-dup` is appended verbatim from side
723, and none of main's 208 items is touched (checked field by field: 0
changed). 208 -> 209, canonical layout, and both main's and 723's orders remain
sublists of the result.

## What to do

1. **Find the two writers.** Changes 721 (`codex-s4p3`) and 723
   (`s4-tree-guard`) wrote the board with `indent=2`. Whatever they used — a
   hand-rolled `json.dump(..., indent=2)`, an editor, a helper — must write
   `json.dumps(d, indent=1, ensure_ascii=False) + "\n"`. Note
   `coord/tracker.py:137` writes *other* files with `indent=1` but without
   `ensure_ascii=False`; it does not write the board, so it is not the culprit,
   but it is the same trap one step away.
2. **Give the fleet one board writer.** `tools/board_land_test.sh:35` already
   has the one-liner; a `coord/board.py set ID FIELD`, or the C15d board-split's
   `tools/board.py` (one file per item, same bytes), would mean no agent
   hand-writes the layout again.
3. **Gate it.** A landing whose `coord/tasks.json` is not byte-identical to its
   own canonical reprint should be refused at the landing, not discovered at the
   next conflict. The predicate is already in the verified core (`Fields.Board`)
   and in `read_board` in `tools/board_merge_check.py`.
4. **Resolve the board per field, never by taking a side.** At item granularity
   the obvious rule ("the side whose text is a superset, else the newest") picks
   the newest side for every contested item here and silently loses three real
   edits — 721's `C27-S4-P0` claim and 720's `C27-S4-P7`/`P7b` evidence — because
   a side that changes one field and appends another has no superset item text.
   `pathproof-slice/board_merge_F1139673.py` does it per field, reports every
   choice, and stops rather than guess; `tools/board_merge_check.py 27 400` ran
   400 merges with 0 failures beside it.

Until (1) is done, treat any board landing as liable to conflict.
