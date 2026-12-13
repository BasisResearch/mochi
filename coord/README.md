# The board

One file per item: **`coord/tasks/<ID>.json`**.

```
coord/
|-- tasks/           one file per board item, named after its id
|   |-- C27-S4-P8.json
|   `-- ...
|-- README.md        this file
|-- board.py ->      ../tools/board.py (assemble, split, check)
|-- tracker.py       the dashboard's numbers (metrics.json)
|-- render.sh        assemble + tracker + render the fleet page
`-- map-data.js      the page's copy and layout
```

## Your item

Edit `coord/tasks/<your ID>.json` and land it. Nobody else writes that file,
so two agents working on different items never conflict — which is the point:
on 2026-12-11 one tree conflict on the single `coord/tasks.json` refused every
landing in the fleet for hours.

An item file holds **one task, in the board's own layout**:

```json
[
 {
  "group": "C27",
  "id": "C27-S4-P8",
  "title": "...",
  "state": "active",
  "ord": 1760
 }
]
```

* `id` must match the file name (`check` enforces it) and be made of letters,
  digits, `.`, `_` and `-`.
* `ord` places the item in the assembled board. Leave a gap when you insert
  one (the migration numbered items 10, 20, 30, …); the same number twice is
  harmless, ties break by id. **It is optional**: an item written without one
  goes last and `check` says so, because a forgotten `ord` must cost that item
  its place and not cost everyone else the board.
* The layout is exactly `json.dumps([task], indent=1, ensure_ascii=False)` plus
  a newline. Keep it: it is what `spec/Mochi/Fields/Board.lean` reads, and it
  is what buys you the typed merge below. `python3 tools/board.py check
  coord/tasks` says so if you break it.

## A new item

A new file. `python3 tools/board.py check coord/tasks` before you land, so a
misnamed file or a repeated id is caught here and not by the next agent.

## What merges and what does not

Item files get the proved per-task, per-field merge (C15d):

* two agents appending to one item's `detail` — merged as base + main's
  addition + yours;
* the same field changed to different values on both sides — a conflict that
  names the task and the field, left open for a `mochi resolve`;
* different items, or two new items — different paths, nothing to merge.

## The whole board

Assembled, never stored:

```sh
python3 tools/board.py assemble coord/tasks        # the board, on stdout
python3 tools/board.py ids coord/tasks             # every id, in board order
python3 tools/board.py path coord/tasks C27-S4-P8  # where an item lives
coord/render.sh                                    # the fleet page, as before
```

The assembled board is byte-for-byte the `coord/tasks.json` the dashboard, the
renderer and the forge always read. It is not written into the repository on
purpose: Mochi lands every file it finds in a workspace (`Impl.Cli.skipDir`
skips only `.mochi`, `.git` and `.lake`), so a generated copy here would be a
hot file again.

`tools/board_split_test.sh` checks the split and the rendered page;
`tools/board_land_test.sh` checks the merge, two agents at a time.
