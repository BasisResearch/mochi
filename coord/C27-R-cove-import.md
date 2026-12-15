# C27-R-cove-import: importing Cove into Mochi's `cove` project

fuzz, 2026-12-14, on the lead's task (approved by Kiran). **The plan, posted before
anything is done to the box. I do not write to the box; the lead does the box side.**

Source: `git@github.com:kiranandcode/cove.git`, branch `cove`. Cloned on the Framework
over HTTPS (the SSH key for that account is not on this machine; the sealed
fine-grained token in `vibux-git-credential` is), at
`.worker/c27-fuzz/cove/repo`, 79 MB of `.git`.

Registry line (`docs/mochid.md` "Projects"): `cove 7879 kiranandcode/cove cove`.
Store `/srv/projects/cove`, daemon `mochid-project@cove`, currently an empty store.

## The repository, measured rather than assumed

| | |
|---|---:|
| commits reachable from `cove` | 19,079 |
| merge-base with kitty master, `d6a974d01` | 2026-08-09 |
| commits since the merge-base | **143** |
| …of those, along **first parents** | **122** |
| merge commits among them | 9 |
| files at the tip | 1,295 |
| of those, mode `100644` | 1,226 |
| mode `100755` (executable) | **68** |
| mode `120000` (symlink) | **1** (`terminfo/78`) |
| mode `160000` (submodule/gitlink) | **0** |
| tip commit / tree | `9c4d7dad8` / `051536b35fe325194b5045c445418c36c127422e` |

## 1. How mogi imports, and the shape I propose

`mogi import [-n N | --history] [--check | --mochi [--window K]] <git-dir> [<rev>]`.
Each git commit becomes one Mochi change, recorded the way `mochi snapshot` records a
directory, **taken along first parents, oldest first** (`spec/Mochi/Git/History.lean`).
Three shapes are possible:

| shape | command | changes | verdict |
|---|---|---:|---|
| squash | `mogi import --mochi GITDIR cove` | 1 | the tip's tree only, no Cove history in Mochi. The fallback. |
| **base + Cove's own** | **`mogi import -n 123 --mochi --window K GITDIR cove`** | **123** | **proposed** |
| full history | `mogi import --history --mochi GITDIR cove` | 19,079 | **rejected** |

**Why `-n 123` is exactly the lead's "base snapshot plus Cove's commits".** I checked
the boundary rather than trusting the arithmetic: the 123rd first-parent commit back
from `cove` **is** `d6a974d01`, the merge-base (the 124th is `26882b77e`). The first
imported commit is recorded with snapshot semantics, so it lands the merge-base's
**entire tree** as change 1; the other 122 land on top of it. So change 1 is kitty at
the fork point and changes 2–123 are Cove's own work.

**Why not the full history.** C27-R-bootcreep established that boot is about
`records^2.3` and that no proved-equal shell change removes it; production `mochi` at
~1,300 records takes about a minute to boot, and C27-R-client-ux measured the local
client at 4.5–4.8 GB on an 880-change clone. 19,079 records is not a store anyone could
serve or clone. This is not a close call.

**`--window K` is not a history choice.** It only bounds how many commits are held at a
time ("K commits at a time (default 256), so memory stays bounded"), so it trades peak
memory for passes. With 123 commits the default is a single window; I will measure peak
RSS at `--window 256` and at a small window and report both. It does not change the
store that comes out.

**122, not 143.** Nine merge commits are in Cove's 143, so 21 of those commits sit on
side branches and are not on the first-parent line. **No content is lost** — a merge
commit's tree already contains the merged work, and the import records trees — but
Mochi's history will have 122 changes, not 143, and the side commits' individual steps
will not appear as separate changes. Flagging it because "143" is in the task and the
store will say 123.

## 2. The GitHub mirror: it is a fast-forward, by construction, and the first run
pushes nothing

This was the part the lead asked to be sure about, so here is the mechanism rather than
a reassurance. From `tools/site/mochid/mochi-github-sync`:

```sh
if out=$($BIN/mogi export "$MIRROR" --branch mochi-export); then
  git -C "$MIRROR" fetch -q origin "$BRANCH"
  tree=$(git -C "$MIRROR" rev-parse 'mochi-export^{tree}')
  parent=$(git -C "$MIRROR" rev-parse FETCH_HEAD)          # GitHub's current `cove`
  tree=$(keepmodes "$MIRROR" "$tree" "$parent")
  if [ "$(git -C "$MIRROR" rev-parse "$parent^{tree}")" != "$tree" ]; then
    c=$(git -C "$MIRROR" commit-tree "$tree" -p "$parent" -m "mochi main: $last" ...)
    git -C "$MIRROR" push -q origin "$c:refs/heads/$BRANCH"
```

**Mochi's history is never replayed to GitHub.** `mogi export` writes main's files as
**one parentless commit** on a scratch branch (`spec/Mochi/Git/Export.lean`: "a `git
fast-import` stream with those files (mode `100644`: Mochi does not record executable
bits) and one parentless commit"). The script then uses only that commit's **tree**,
and commits it with **GitHub's current `cove` tip as its parent**. The pushed commit's
parent *is* the existing tip, so the push is a fast-forward whatever the import did to
Mochi's history. Nothing can force-push and no GitHub commit can be orphaned.

**And the first run after this import will push nothing at all.** The last imported
commit is the tip, so main's tree is the tip's tree; every exported blob is therefore
byte-identical to the parent's blob at that path, so `keepmodes` restores all 68
executable bits and the symlink, the computed tree equals `parent^{tree}`, the `if` is
false and the script exits without committing or pushing. That is the case the script's
own comment names: "an import's first mirror pushes nothing (keepmodes)". I will prove
this locally by running the export and the keepmodes/tree comparison against the real
`cove` tip before anyone seeds the box — it is checkable without the box, and it is in
step 2 below.

### Three consequences of hosting Cove in Mochi that are worth a decision

1. **Modes live only on GitHub.** Mochi records path and bytes, never modes
   (`Git/History.lean`: "a Mochi workspace has no modes, so the executable bit and the
   symlink flag are lost"). So anyone who clones Cove **from Mochi** gets all 1,295
   files as plain `100644`: `build-terminfo`, `autoformat`, `benchmark.py` and 65 other
   scripts are not executable, and `terminfo/78` is a regular file containing its
   target path instead of a symlink. For a kitty fork whose build runs those scripts,
   that is a real difference between a Mochi clone and a git clone. It does not affect
   the mirror's correctness; it affects whether Mochi is usable as Cove's working
   checkout.
2. **The first Mochi-side landing that edits one of those 68 scripts drops its
   executable bit on GitHub.** `keepmodes` restores a mode only where the blob is
   *unchanged*, so an edited script arrives on GitHub as `100644`. Same for `terminfo/78`
   if its content ever changes. This is a consequence of (1), not a separate bug, and it
   starts the first time someone lands a change to a script.
3. **No submodules, so nothing vanishes.** The import drops gitlinks entirely
   ("submodule entries (gitlinks) have no content and are left out"), which would have
   silently deleted those paths from the mirrored branch. `cove`'s tip has none, so this
   does not arise — worth recording because it is the one case where the mirror could
   have removed content from GitHub while still being a fast-forward.

## 3. What I will check locally before anyone touches the box (step 2 of the task)

In a scratch store on the Framework, every step under
`systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0`:

1. `mogi import -n 123 --check` — mogi's own round trip: it exports every imported Mochi
   tree back to git objects and compares hashes.
2. `mogi import -n 123 --mochi --window K` into an empty store; `mochi log` must read it
   and show 123 changes.
3. **Tree equality against git, path by path:** `mochi show PATH` byte-for-byte equal to
   `git show cove:PATH` for **all 1,295 paths**, with no path extra or missing. (This is
   the M3 property of `tools/fuzz/mogifuzz.py`, run here on the real repository.)
4. **The mirror rehearsal:** `mogi export` into a clone of the real repository, then the
   script's own `keepmodes` and tree comparison against the real `cove` tip — to confirm
   the computed tree equals the tip's tree, i.e. that the first mirror run pushes
   nothing. (`KEEPMODES_ONLY=1 mochi-github-sync REPO TREE PARENT` runs that function on
   its own, which is how I will call it without the box's environment.)
5. Store size on disk, and a `mochid serve` boot on it: time to ready and peak RSS,
   under the 4 GB cap, so the lead knows what the box will do.

## 4. What the lead does, after reading this and my step-2 report

Not me, and not in this change: add the registry line, put the store in
`/srv/mochi-seeds/cove/.mochi`, land, deploy, restart `mochid-project@cove`, and add
`/var/lib/mochi/.ssh/mirror-cove.pub` as a **write** deploy key on
`kiranandcode/cove` (`docs/mochid.md` "Add a project"). The deploy key must be able to
push `cove`, or the hourly timer will log "push to GitHub failed (deploy key not
authorised?)" — harmlessly, since it never forces.

## Results: the import is done locally and every check passes

All on the Framework, every step under
`systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0`, with
`mochi`/`mochid`/`mogi` built at base 1292 in `ws/fuzz/spec`. Scratch store at
`.worker/c27-fuzz/cove/store256`; nothing was written to the box.

| step | result | wall | peak RSS |
|---|---|---:|---:|
| `mogi import -n 123 --check` | **123 commits, 2,265 objects, 0 failed** | 1:02 | 0.50 GB |
| `mogi import -n 123 --mochi --window 256` | **123 changes** | 1:56 | 3.45 GB |
| `mogi import -n 123 --mochi --window 16` | 123 changes, **store byte-identical** to the above | 2:46 | 2.88 GB |
| `mochi log` on the store | reads it, 123 changes, change 123 is `9c4d7dad840a` | — | — |
| `mogi export` of main | 1,295 files | 0:21 | 2.86 GB |
| `mochid serve` boot | **ready in 4.7 s**, forge answers 200 | 4.7 s | **0.71 GB** |
| `mochi workspace new probe --base head` | **1,295 files** | — | 0.81 GB (daemon) |

**Store size: 48,092,149 B (46 MB)** — `objects` 47,931,139 B, `log` 6,642 B — against
81,379,000 B for the git `.git` of the same branch.

The two imports being **byte-identical in both `objects` and `log`** is the check on my
own claim that `--window` is only a memory knob: it is, measured, not assumed. Window
256 is faster, window 16 costs 0.6 GB less. Either fits the 4 GB cap; the import runs
here, not on the box, so this is only about re-running it.

### The tree is git's tree, every path

Two independent ways, because the lead asked for the per-path property and the tree
hash is the decisive one:

1. **Per-path diff of the exported tree against the real `cove` tip:**
   `git diff-tree -r cove^{tree} mochi-export^{tree}` reports **69 paths**, and in
   every one of the 69 the **blob hash is unchanged** — 68 are `100755 → 100644` and 1
   is `120000 → 100644`. **No path differs in content**, and no path is extra or
   missing (1,295 both sides).
2. **A full recursive byte diff of the two real checkouts** — the Mochi workspace
   `mochi workspace new probe --base head` produced, against a git checkout of `cove`:
   1,295 files each, and `diff -r --no-dereference` reports **exactly one line**:

   ```
   File gitco/terminfo/78 is a symbolic link while file cl/ws/probe/terminfo/78 is a regular file
   ```

   Its bytes are equal on both sides (`x`), so even that is a type difference, not a
   content one.

### The mirror: rehearsed, not argued

Run with the real function from `tools/site/mochid/mochi-github-sync`
(`KEEPMODES_ONLY=1`), against the real `cove` tip:

```
export tree      bcd17a273f8a2b29f03ed4894b61180ce1977e27
keepmodes tree   051536b35fe325194b5045c445418c36c127422e
cove tip tree    051536b35fe325194b5045c445418c36c127422e      <- equal
```

So after the import the hourly mirror finds `parent^{tree}` equal to the tree it
computed, its `if` is false, and it **commits nothing and pushes nothing**. The
fast-forward question is settled twice over: by construction (the pushed commit's parent
is always GitHub's current tip) and by the first run being a no-op.

### What a Mochi checkout of Cove is missing, measured

* **68 executable files become non-executable.** git's tip has 68 at `100755`; the Mochi
  workspace has **0 files with the executable bit**. `build-terminfo` is byte-identical
  and `-rw-r--r--`. Anyone building Cove from a Mochi workspace has to `chmod +x` those
  68 or invoke them through their interpreter.
* **`terminfo/78` is a regular file holding `x`** instead of a symlink to `x`.

Neither affects the mirror (keepmodes restores both as long as the blob is unchanged),
and neither loses a byte. They affect whether a Mochi workspace is a usable Cove
checkout, which is the decision in §2 of this plan.

### One operational note from doing it

`mochid serve` holds the store lock for its whole life, so a leftover daemon on the
same store makes the next one block for ever with no output beyond its two boot-cache
lines, looking exactly like a slow boot. I measured "no boot in 6 minutes" twice before
spotting that my own first daemon still had the lock; the real boot is 4.7 s. Worth
knowing on the box: if `mochid-project@cove` ever seems not to come up, check for a
second process on `/srv/projects/cove` before concluding the store is the problem.

## Ready for the lead

The store is at `.worker/c27-fuzz/cove/store256/.mochi` on the Framework (46 MB), it
loads, it serves in under five seconds at 0.71 GB, a workspace off it is git's tree to
the byte, and the first mirror run will push nothing. I have not touched the box.
