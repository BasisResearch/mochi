# Every repository of Kiran's: the Framework's part of the inventory

HOST, 2026-12-18, at change 1885. This is step 5 of the brief, as far as this machine can
take it. **No repository has been imported and none will be until the lead approves the
list.**

**Tangnano is not here and is not in the import order.** Its own lead (`cove-20742`) is
importing it into a private local store, `~/Documents/code/tangnano-mochi`, on Kiran's
word, and it must not reach the public forge, the dashboard mirror or the front door
unless Kiran says so. My notes on the import at that size are in
`vibux:~/.local/share/tangnano-coord/mochi-notes.txt`, not in this plan.

## What this covers, and what it does not

Only `vibux`. The Air, the MBP and `aws-dev` are not covered, and neither is GitHub:
from this machine `ssh aws-dev`, `ssh kirans-macbook-pro`, `ssh root@2.29.250.90` and
`ssh mochi-box` all answer "Permission denied (publickey)", and `gh auth status` says
"not logged into any GitHub hosts". That is by design — `~/vibux/CLAUDE.md` says this
machine holds no GitHub credentials and should hold no secrets — so the other three
machines and the GitHub list have to be inventoried from a machine that can reach them,
or this machine has to be given read-only access. Board `H0-ssh-access`.

## Everything is private until shown otherwise

The lead's rule: a repository nobody can confirm is already public is private by
default — list it, do not publish it. I checked each GitHub remote by fetching
`https://github.com/<owner>/<repo>` with no credentials, where 200 means anyone can see
it and 404 means private or absent:

| Publicly visible | Not visible without a credential |
|---|---|
| `kiranandcode/cove`, `kiranandcode/claude-code.el`, `kiranandcode/tldraw-pdf-annotator`, `BasisResearch/mochi` | `kiranandcode/cove-os`, `kiranandcode/covewm`, `kiranandcode/vibefox`, `kiranandcode/eliza-code.el`, `kiranandcode/wayland-reconnect` |

So of the 33 repositories below, three of Kiran's are public and the rest are either
private or have no remote at all. `~/vibux/CLAUDE.md` confirms it independently:
"GitHub (private): this repo is `github.com/kiranandcode/cove-os`, and covewm's `cove`
branch is `github.com/kiranandcode/covewm`".

Several remotes are upstreams rather than Kiran's own: `YaLTeR/niri` (covewm),
`mpv-player/mpv` (cove-player), `tasks/tasks` (tasks-fork),
`ValveSoftware/source-sdk-2013`, `storytold/effectcraft` (amvcraft),
`anthropics/rattle`. Those being public says nothing about Kiran's branch in them being
public, and in every case the branch is the work.

## The list

Size is two numbers, because they differ by three orders of magnitude and only one of
them is the import cost. `git_history` is `git count-objects -vH` size-pack; `tree` is
`du -sh` of the working directory, which is almost entirely build output. `dirty` is
`git status --porcelain` lines.

| Repository | Branch | Last commit | Commits | git history | tree | dirty | Remote |
|---|---|---|---:|---:|---:|---:|---|
| `~/vibux` | main | 2026-11-28 | 395 | 113 MiB | 699M | 7 | none local (`cove-os`, private) |
| `code/covewm` | vibux/writemacs-embed | 2026-11-03 | 3006 | 23 MiB | 31G | 0 | YaLTeR/niri (upstream) |
| `code/covewm-arrow-interaction` | vibux/arrow-tool-stays | 2026-10-06 | 2974 | loose | 1.3G | 0 | `code/covewm` |
| `code/vibemacs` | writemacs-linux | 2026-11-04 | 134 | 55 MiB | 384M | 1 | a `/tmp` bundle |
| `code/writemacs` | main | 2026-11-04 | 147 | 37 MiB | 237M | 0 | a `/tmp` bundle |
| `code/writemacs-forks/vibefox` | main | 2026-10-13 | 42 | 92 KiB | 216K | **131** | kiranandcode/vibefox (private) |
| `code/writemacs-forks/zotero` | writemacs-linux | 2026-11-03 | 16322 | 240 MiB | 3.8G | 0 | a local bare repo |
| `code/writemacs-forks/plstexify` | writemacs | 2026-10-13 | 32 | 437 KiB | 2.4M | 0 | a local bare repo |
| `code/writemacs-forks/tldraw-pdf-annotator` | writemacs | 2026-11-01 | 15 | 216 KiB | 850M | 0 | kiranandcode/… (public) |
| `code/vibefox-writemacs` | writemacs | 2026-11-03 | 74 | 1.3 MiB | 6.2M | 0 | kiranandcode/vibefox (private) |
| `code/claude-code.el` | main | 2026-04-11 | 343 | 304 MiB | 373M | 15 | kiranandcode/… (public) |
| `code/eliza-code.el` | explaintome | 2026-07-27 | 7 | loose | 1.6M | 8 | kiranandcode/… (private) |
| `code/wayland-reconnect` | vibux/reconnect | 2026-10-04 | 2733 | 3.9 MiB | 14M | 0 | kiranandcode/… (private) |
| `code/cove-player` | cove | 2026-10-12 | 4 | 7.3 MiB | 24M | 0 | mpv-player/mpv (upstream) |
| `code/cove-files-upstream` | cove | 2026-10-12 | 3 | loose | 45M | 0 | none |
| `code/wwid` | vibux | 2026-09-26 | 22 | 483 KiB | 6.7G | 0 | none |
| `code/draw-maxxing` | framework-3d | 2026-12-03 | 71 | 165 MiB | 334M | 0 | none |
| `code/kiran-3d` | master | 2026-10-07 | 7 | loose | 1.6G | **113** | none |
| `code/amvcraft` | vibux/amv-workbench | 2026-10-11 | 1 | 10 MiB | 34G | **66** | storytold/effectcraft (upstream) |
| `code/kiran-source-sdk` | vibux/kiran-mcp | 2026-10-11 | 2 | 108 MiB | 587M | 0 | ValveSoftware/… (upstream) |
| `code/tasks-fork` | vibux/bulk-capture | 2026-10-12 | 15521 | 172 MiB | 760M | 0 | tasks/tasks (upstream) |
| `code/task-service` | main | 2026-10-13 | 42 | loose | 129M | 12 | none |
| `code/task-integrations` | main | 2026-10-12 | 9 | loose | 752K | 0 | none |
| `code/vibux-tri` | main | 2026-09-24 | 8 | 492 KiB | 230M | 0 | none |
| `Documents/code/mochi` | main | 2026-12-07 | 371 | 2.9 MiB | 225M | 0 | none (Mochi's own git era) |
| `Documents/code/super-sat` | main | 2026-11-28 | 1 | loose | 6.0M | 0 | a local bare repo |
| `Documents/code/causallib-ref` | tangnano | 2026-11-29 | 150 | 8.7 MiB | 8.5G | 0 | a `/tmp` bundle |
| `Documents/code/rattle` | main | 2026-12-17 | 1 | 149 MiB | 959M | 0 | anthropics/rattle (upstream) |
| `coveimport/cove-git` | master | 2026-08-13 | 19018 | 89 MiB | 119M | 0 | kiranandcode/cove (public) |
| `~/org` | master | 2026-09-24 | 249 | 119 MiB | 290M | **75** | NearlyFreeSpeech (private) |
| `~/.emacs.d` | master | 2026-09-24 | 251 | 1.5 MiB | 2.8G | 35 | NearlyFreeSpeech (private) |
| `.codex/.tmp/plugins`, `.codex-hooktest/.tmp/plugins` | master | 2026-09-11 | 1 | 23 MiB | 89M | 0 | none (tool scratch, not projects) |

`loose` means `size-pack` is 0 because the repository has never been packed; those
histories are small and I did not measure loose bytes.

## What the numbers say

**The histories are small and the trees are not.** Every git history here is megabytes:
the largest is `claude-code.el` at 304 MiB and most are under 50 MiB. The 31 GB of
`covewm` and the 34 GB of `amvcraft` are build output, which no import touches. So the
import cost of this whole machine is a few hundred megabytes of history, not the 90 GB
`du` suggests. That is the opposite of what I expected before measuring, and it is the
one number that decides whether this is a weekend or a month.

**Uncommitted work is the real risk, and there is a lot of it.** `vibefox` 131 files,
`kiran-3d` 113, `~/org` 75, `amvcraft` 66, `~/.emacs.d` 35, `claude-code.el` 15,
`task-service` 12, `eliza-code.el` 8, `~/vibux` 7, `vibemacs` 1. An import reads git and
only git, so every one of those lines is work that would not arrive and that nobody
would notice was missing. Three of those trees have not been committed to since October.
This is why the inventory comes before the loop.

**Four of these are not projects.** The two `plugins` repositories under `.codex` are
tool scratch; `cove-files-upstream`, `cove-player`, `kiran-source-sdk` and `rattle` are
upstream checkouts whose only Kiran content is a thin branch; `causallib-ref` is a
reference checkout for tangnano. They want excluding or folding into their parents, not
their own project.

## A proposed import order, for the lead to approve or change

Nothing here is an argument for doing it; it is the order I would do it in if told to.

1. **`~/vibux`** — Kiran's own system, 395 commits, 113 MiB, 7 dirty files. First because
   it is hers, it is active, it is small, and it is the one whose history she reads.
2. **`Documents/code/mochi`** — the git-era history of Mochi itself, 371 commits, 2.9 MiB.
   Second because it is the smallest meaningful thing and because its content is already
   in the canonical store, so a mismatch is immediately visible against something known.
   It may be redundant for exactly that reason; the lead should say.
3. **`code/writemacs` and `code/vibemacs`** — the Emacs fork pair, 147 and 134 commits.
   Together because they move together.
4. **`code/wayland-reconnect`, `code/wwid`, `code/draw-maxxing`, `code/vibux-tri`,
   `code/task-service`, `code/task-integrations`** — small, self-contained, no upstream.
5. **`code/claude-code.el`, `code/eliza-code.el`, `code/vibefox-writemacs`,
   `code/writemacs-forks/*`** — the Emacs and writing tools. `vibefox` has 131
   uncommitted files and should not move until they are committed or explicitly abandoned.
6. **`code/covewm`** — 3006 commits with an upstream, and the branch is the work. It
   wants the Cove treatment: pick a merge base, import first-parent from there, and keep
   the upstream relationship in the intent lines. `covewm-arrow-interaction` is a
   worktree-like clone of it and should not be a separate project.
7. **The upstream-heavy ones (`amvcraft`, `kiran-source-sdk`, `tasks-fork`, `rattle`,
   `cove-player`, `cove-files-upstream`, `kiran-3d`, `causallib-ref`)** — last, or never.
   Each is an upstream checkout with a thin branch, and importing the upstream's history
   into Mochi buys nothing.
8. **`~/org` and `~/.emacs.d`** — these are already synced by `vibux-sync` to
   NearlyFreeSpeech and between Kiran's machines, and `~/org` is her notes. Moving them
   to Mochi means deciding what happens to `vibux-sync`, which is a bigger decision than
   an import. I would leave them until everything else is done, and I would not assume
   they should move at all.

Per repository, the import is the Cove procedure (`docs/git-incremental-import.md`), not
a bulk one: a pinned first-parent range, the per-commit checkout compared against
`git archive` for bytes and mode, and a JSON record. The gap to watch is the one
`docs/mochid.md` already names — the **GitHub mirror** writes mode `100644` — so for
anything with exec bits that matters, the mirror is where they are lost, not the import.

## Before any of this runs

* `H0-ssh-access`: the other three machines and GitHub.
* `H12-private-default`: every project above is private by default, and Mochi's
  per-project hosting has no private mode today. The forge, the project list and the
  GitHub mirror are all public by construction. Importing a private repository into a
  project on the public forge publishes it. **That has to be solved before the first
  import, not after**, and it is the reason this document stops at a list.
