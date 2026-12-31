# C27-R-cove-reimport-modes: Cove's file modes, and what the live store actually holds

coveimport. Opened 2026-12-16 as "re-import Cove with modes, verify, plan the cut-over";
**closed 2026-12-31 after checking the result on the live project end to end.** The work
shipped while the Mochi project was frozen, so this file is now the verification and the
record, not a plan. The plan it used to hold is deleted rather than kept: the cut-over
happened, and the steps it named (`mochid serve --hot`, `mochid-project`'s cove case) no
longer exist on the one checked commit path.

## What shipped, and who did which part

| | |
|---|---|
| the import point | this item: the live store's 124 changes map exactly onto git's first-parent chain `d6a974d01bd1..5c739eb9f`, so `mogi import -n 124` reproduces it and nothing had been landed in Mochi that was not in git |
| the mode-carrying store | this item: `mogi import -n 124 --mochi --window 256 <cove-git> 5c739eb9f` → 124 content changes plus change 125, `mogi` / "git: file modes of 5c739eb9f196…"; log sha256 `68320dd3…`, objects `28bec748…` |
| the swap | [C27-R-cove-modes-reimport-swap](tasks/C27-R-cove-modes-reimport-swap.json), itemsc |
| the 19 catch-up commits | [C27-R-cove-incremental-import](tasks/C27-R-cove-incremental-import.json), codex-s4p5, seeded from this item's store at change 125, on the box 17 Dec |

Change 125 on the live project is this item's change, intent for intent.

## The live project is git's tree, to the byte and to the mode

Checked today, 2026-12-31, against the current tip rather than against the one the import
stopped at: `mochi clone https://mochi.kirancodes.me/cove` (read-only; the live project was
not written to), then `mochi workspace new probe --base head` **in the clone**, against a
`git archive cf0033111` checkout.

| | git `cf0033111` | Mochi `cove` head (change 146) |
|---|---:|---:|
| paths | 1,360 | **1,360** |
| plain files | 1,287 | **1,287** |
| executables | 72 | **72** |
| symlinks | 1 | **1** |
| paths only on one side | — | **none, either way** |
| content mismatches | — | **0 of 1,360** |
| mode/kind mismatches | — | **0 of 1,360** |

`diff -r --no-dereference` between the two checkouts reports **nothing at all**.
`terminfo/78` is a real symlink on both, pointing at `x`. So a `mochi clone` of `cove` is now
a runnable Cove tree, which is what both this item and fuzz's
[C27-R-cove-modes-reimport](tasks/C27-R-cove-modes-reimport.json) existed to get.

## Two readings to correct, one of them mine

**The log's apparent duplicates are not duplicates.** Changes 133/134 carry the same git
hash, and so do 145/146, which reads as the same commit imported twice. It is not: 134 and
146 are **mode-only** changes — `mode: +x cove/hyperdrive/run.sh` and
`mode: +x cove/hyperdrive/beats.sh` — landed by the incremental importer, which appends
" (file modes)" to the content change's intent rather than writing an intent of its own. I
read them as duplicated content first and checked before reporting it; `mochi show 134`
settles it. Worth a line somewhere in the tool: two log lines that differ only by a suffix
past the column where the log truncates are indistinguishable in `mochi log`.

**Modes now arrive per commit, not once at the head.** `mogi import` still lands one
`doChmods` for the head (`spec/Mogi.lean`), which is what made change 125; the incremental
path lands one per commit whose modes move. Both are `FState.doChmods`; only the batching
differs.

## What the rip-out deleted from this item's old plan

* `mochid serve --hot` — `--hot` is now a **refused** serve arg (`badServeArg`), and
  `mochid-project` no longer special-cases `cove`; it sets `--private` from the registry's
  fifth field instead. `cove 7879 kiranandcode/cove cove` has no fifth field, so cove is
  public, as before.
* The note that `workspace new --base head` may land a merge change: main is one head and
  `merge-heads` is gone.
* The claim that the artefact directory holds nothing but `log` and `objects`: my own
  `mochi log` in it left a `lock` and a `footprint/`. The two sha256s above still hold for
  `log` and `objects`; anyone copying such a store should copy those two files by name,
  which is what the old plan's copy step did anyway.

## The GitHub mirror, as it now stands

Mochi's `cove` main and GitHub's `cove` branch are both at `cf0033111` — GitHub has not
moved since 16 Dec and Mochi has caught up — so the revert this item raised in
[C27-D-cove-mirror-github-revert](tasks/C27-D-cove-mirror-github-revert.json) cannot
happen from today's state: the next successful mirror run finds the parent's tree equal to
the export's and pushes nothing. That item is `done`. The general hazard it names is not
cove-specific and is not fixed by cove being level: **any** project whose Mochi main falls
behind its GitHub branch still mirrors as a content revert that both guards allow, because
`shrink` tests how *much* the export drops, never whether the export's tree is an
*ancestor* tree of the parent's.
