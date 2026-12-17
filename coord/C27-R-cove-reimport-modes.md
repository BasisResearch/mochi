# C27-R-cove-reimport-modes: re-importing Cove with file modes, and the cut-over

coveimport, 2026-12-16, on the lead's task (approved by Kiran). **Nothing on the box has
been touched and nothing will be: the live `cove` project is the lead's to swap.** This
item is the new store, the evidence that it is git's tree to the byte *and to the mode*,
and the cut-over plan.

Background: [C27-R-cove-import.md](C27-R-cove-import.md) is fuzz's original import, made
with a modes-unaware `mogi` before protocol 4 stored modes, which is why the live project's
68 executables and its one symlink are plain files today.

## 1. Where the live store ends, checked rather than assumed

The re-import point is not a guess. The live store's 124 changes map exactly onto git:

| | |
|---|---|
| change 1 | `d6a974d01bd1`, the kitty merge-base, as a snapshot of its whole tree |
| changes 2–124 | the 123 first-parent commits `d6a974d01bd1..5c739eb9f` on `origin/cove`, one each |

Checked by diffing the full (change → git hash) list from
`mochi log -n 200 --remote https://mochi.kirancodes.me/cove` against
`git log --first-parent --reverse d6a974d01bd1..5c739eb9f`: identical for all 124. Only
change 124's hash differs in the live log, as `5c739eb9f` rather than `5c739eb9f196`,
because the lead typed it.

**So nothing has been landed in Mochi that is not in git.** 123 changes came from fuzz's
`mogi import -n 123` (agent = the git author) and change 124 is the lead's own landing of
`5c739eb9f` (agent `lead`). There is no Mochi-only work to carry over by hand.

`-n 124` is the right boundary for the same reason fuzz's `-n 123` was: the 124th
first-parent ancestor of `5c739eb9f` **is** `d6a974d01`, and the 125th is `26882b77e`.

## 2. The import

```
mogi import -n 124 --mochi --window 256 ~/coveimport/cove-git 5c739eb9f
```

run in an empty directory, under
`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, with `mogi` built at base
1799 in `ws/coveimport/spec`.

| | |
|---|---:|
| result | **124 commits imported as changes**, then `change 125 landed` |
| wall | 9:02 (353 s user + 90 s system, 81 % of one CPU) |
| peak RSS | **3,600,884 kB (3.4 GB)** |
| store | **48,076,747 B** — `objects` 48,069,997, `log` 6,750 |

The 9 minutes are this machine's load, not the import: the laptop sat at load 33–45 on 24
cores for the whole run with three other agents' Lean builds on it. fuzz measured the same
shape of import at 1:56 on a quiet machine.

### The modes arrive as their own change, so the store has 125 changes, not 124

This is the one thing about the new store a reader has to know, and it is by design, not a
surprise: `Mogi.lean` imports the commits as content-only changes and *then* lands the
head's modes as **one change whose only edits are mode changes** (`FState.doChmods`, agent
`mogi`, intent `git: file modes of <head>`). Intermediate changes carry no modes; only the
head's modes are recorded, which is all the mirror and a checkout ever read.

So the new store's log is:

```
  125 mogi           git: file modes of 5c739eb9f19660c9a2d3d7446bf748ebd89e1b96
  124 Kiran Gopinathan Cove: approval dialog, ... (git 5c739eb9f196)
  123 Kiran Gopinathan Cove: accept focus from the SearchLib launcher ... (git 9c4d7dad840a)
  ...
    1 Kovid Goyal    ... (git d6a974d01bd1)
```

`diff` of the live log against the new one over changes 1–124 reports **exactly one line**:
change 124's agent is `lead` in the live store and `Kiran Gopinathan` (git's author) in the
new one, with the full rather than the abbreviated hash in the intent. Changes 1–123 are
identical, text for text. **No content differs.** The cut-over therefore renames one
change's author from the lead to Kiran and adds change 125; nothing else about the history
moves.

## 3. The new store is git's tree, to the byte **and to the mode**

Checked out through the project's own daemon (`mochid serve` on a copy, then
`mochi workspace new probe --base 125 --remote http://127.0.0.1:PORT`), against a
`git archive 5c739eb9f` checkout of the same commit.

| | git | Mochi |
|---|---:|---:|
| paths | 1,301 | **1,301** |
| plain files (`100644`) | 1,230 | **1,230** |
| executables (`100755`) | 70 | **70** |
| symlinks (`120000`) | 1 | **1** |
| paths only on one side | — | **none, either way** |
| content mismatches | — | **0 of 1,301** |
| mode/kind mismatches | — | **0 of 1,301** |

Content is compared as SHA-256 of the bytes for a file and of the link target for a
symlink; the kind is `link` / `exe` / `file` from `lstat`. `terminfo/78` is a real symlink
on both sides and both point at `x`.

Second, independent method, the one fuzz used: `diff -r --no-dereference` between the two
checkouts reports **nothing at all**, and the two directory sets are equal. On fuzz's
modes-unaware import that same command printed one line — "`terminfo/78` is a symbolic link
while … is a regular file". That line is now gone, which is the whole point of this item.

**So all 70 executable bits and the symlink are in the store, not only on GitHub.** The
numbers differ from the task's "68 executables" only because the task counted at change
123's tree (`9c4d7dad8`); change 124 adds two more scripts. At `5c739eb9f`, which is what
the live store's main actually holds, git says 70.

## 4. The things about the swap that could have bitten, checked

**The project identity does not change.** `ProjectGuard.projectId` is the hash of change
1's object, and change 1 is the same import of the same commit, so:

```
projectId(live, https://mochi.kirancodes.me/cove/api/project)  4ed9789ba5b9742fec318b7bebff5b69a0fb66d1476cae93086b25de911120ad
projectId(new store, mochid serve on a copy)                   4ed9789ba5b9742fec318b7bebff5b69a0fb66d1476cae93086b25de911120ad
```

Equal. So no existing clone or workspace of `cove` is refused by the cross-project guard
(C27-R-cross-project-land) after the swap, and no client needs anything new.

**The store serves.** `mochid serve` on a copy: **ready in 10.4 s**, parent 772 MB,
`/api/project` answered in 2 ms, a `workspace new --base 125` answered in 15.0 s at a
1,932 MB peak. (fuzz measured 4.7 s / 0.71 GB for the same shape of store on a quiet
machine; this laptop was at load 33–45 throughout, so read these as upper bounds.)

**Nothing was landed in Mochi since the import that is not in git**, so there is nothing to
replay by hand. §1 is the evidence.

## 5. What is NOT in the new store, said plainly

`origin/cove` has moved on: 19 further first-parent commits, tip `cf0033111`, all Kiran's
own (the `cove/hyperdrive/` project, the Cove medic, shoggoth chores, account switching).
They are deliberately **not** imported, so that the new store is content-identical to the
live one and the cut-over is a pure modes fix with one new change.

That has a consequence for the GitHub mirror which is **not** mine to fix and which must be
settled before the mirror is unblocked: a mirror push of Mochi's current main would revert
those 19 commits on GitHub, and neither of `mochi-github-sync`'s guards fires.
[C27-D-cove-mirror-github-revert](tasks/C27-D-cove-mirror-github-revert.json) has the
arithmetic; itemsc owns the mirror itself.

## 6. The cut-over plan

**I do not write to the box** (C27-D-boxaccess: `root@2.29.250.90`, `mochi-box` and
`root@mochi-box` all answer `Permission denied (publickey,password)` for this machine's
keys, re-tested today). Everything below is for whoever has box access. **The live `cove`
project stays as it is until the lead says OK.**

### The artefact

```
~/coveimport/store/.mochi on the Framework (vibux)
  log         6,750 B      sha256 68320dd39fdc0a09979353a464b9746360391815749c6d4facf2b4826be5aae4
  objects    48,069,997 B  sha256 28bec7487a2853b0b0e0f4c790d0ea5d0e7329f3076c209c80696f749bd11716
  total      48,076,747 B
```

Nothing else: no `lock`, no `footprint`, no `.mochi-flags`, no `events.jsonl`. Those are
all rebuilt by the daemon, and the old store's copies of them describe the **old** log, so
they must not be carried across.

Two ways to get it onto the box; both end at the same bytes:

* **Copy it.** 46 MB from the Framework. Needs someone with access to both.
* **Re-run the import on the box**, which needs no transfer at all: the box already has a
  clone of the repository at `/srv/mirrors/cove`. The command is deterministic, so the
  two sha256s above are the acceptance test for the re-run:

  ```sh
  mkdir -p /srv/mochi-seeds/cove-modes && cd /srv/mochi-seeds/cove-modes
  /srv/mochid/bin/mogi import -n 124 --mochi --window 256 /srv/mirrors/cove 5c739eb9f
  sha256sum .mochi/log .mochi/objects          # must match the two above
  ```

  The determinism is fuzz's measurement, not an assumption: two imports of the same commits
  at `--window 256` and `--window 16` produced byte-identical `objects` and `log`. It holds
  **for one `mogi` build**, so if the box's `mogi` is older than base 1799 the sums may
  differ — deploy head first, or copy the artefact.

### Cut over

```sh
# 0. stand the mirror down first, so the hourly timer cannot fire mid-swap.
systemctl stop mochi-github-sync@cove.timer
# record what is being replaced, and check nobody is mid-landing
/srv/mochid/bin/mochi log -n 1 --remote http://127.0.0.1:7879     # expect 124
curl -s http://127.0.0.1:7879/api/project                         # 4ed9789ba5b9...
tail -5 /srv/projects/cove/.mochi/events.jsonl                    # who holds a workspace

# 1. prove the new store serves, on a spare port, BEFORE touching the live one.
#    --hot is what mochid-project passes for cove, so test with it.
cd /srv/mochi-seeds/cove-modes
/srv/mochid/bin/mochid serve --hot --port 7979 --token-file /etc/mochid/tokens/cove &
curl -s http://127.0.0.1:7979/api/project                         # 4ed9789ba5b9... (same)
/srv/mochid/bin/mochi log -n 1 --remote http://127.0.0.1:7979     # expect 125
kill %1      # mochid holds the store lock for its whole life; the next one would block

# 2. swap.
systemctl stop mochid-project@cove
mv /srv/projects/cove /srv/projects/cove.pre-modes-20261216       # moved aside, never deleted
mkdir -p /srv/projects/cove
cp -a /srv/mochi-seeds/cove-modes/.mochi /srv/projects/cove/.mochi
chown -R mochi:mochi /srv/projects/cove
systemctl start mochid-project@cove

# 3. check, in this order.
systemctl is-active mochid-project@cove
journalctl -u mochid-project@cove -n 20
#   expect: "boot rows: certified at boot for 125 landings"
#           "flags table: shared boot replay for 125 landings (0 flagged)"
#           "ready on 127.0.0.1:7879 (... hot paths on behind the runtime checkers (--hot) ...)"
curl -s https://mochi.kirancodes.me/cove/api/project               # 4ed9789ba5b9...
curl -s -o /dev/null -w '%{http_code}\n' https://mochi.kirancodes.me/cove/   # 200
mochi log -n 3 --remote https://mochi.kirancodes.me/cove
#   expect 125 mogi "git: file modes of 5c739eb9f19660c9a2d3d7446bf748ebd89e1b96"
# and then the point of the whole exercise, from a client:
mochi workspace new modecheck --base head --remote https://mochi.kirancodes.me/cove
find ws/modecheck -type f -perm -u+x -not -path '*/.mochi/*' | wc -l   # expect 70
readlink ws/modecheck/terminfo/78                                      # expect x
mochi workspace rm modecheck --remote https://mochi.kirancodes.me/cove

# 4. the forge pages are still the old main's until something triggers a rebuild:
/srv/mochid/bin/mochi-after-land cove

# 5. leave mochi-github-sync@cove.timer STOPPED until C27-D-cove-mirror-github-revert
#    is settled. Starting it is a separate decision, not part of this swap.
```

### Rollback

```sh
systemctl stop mochid-project@cove
rm -rf /srv/projects/cove
mv /srv/projects/cove.pre-modes-20261216 /srv/projects/cove
systemctl start mochid-project@cove
/srv/mochid/bin/mochi log -n 1 --remote http://127.0.0.1:7879     # back to 124
curl -s http://127.0.0.1:7879/api/project                         # 4ed9789ba5b9...
/srv/mochid/bin/mochi-after-land cove
```

Rollback is cheap and total because the old store is **moved aside, not deleted**, and
because the project id is the same in both directions, so no client sees an identity change
either way.

**The one thing rollback cannot undo** is a landing made on the new store after the swap:
it exists only there. So either do not land on `cove` between the swap and acceptance, or
accept that a rollback means replaying those landings. This is the only irreversible edge
in the plan and it is why the window should be short.

### What a reader of the project will notice afterwards

1. One new change, **125**, by `mogi`, which carries the 70 executable bits and the symlink.
2. Change **124**'s author reads `Kiran Gopinathan` instead of `lead`. Same content.
3. A fresh `mochi workspace new` or `mochi clone` of `cove` now gives a **usable Cove
   checkout**: `build-terminfo`, `autoformat`, `benchmark.py` and the other 67 scripts are
   executable, and `terminfo/78` is a symlink. That is the consequence §2 of fuzz's plan
   asked for a decision about, now simply fixed.
4. A workspace someone already holds at **base 124** is against a change whose object has
   changed. Anyone holding one should make a new workspace rather than refresh.
   `summary.json` shows `cove` has no open conflicts, and the box's
   `/srv/projects/cove/.mochi/events.jsonl` says whether any workspace exists at all.
