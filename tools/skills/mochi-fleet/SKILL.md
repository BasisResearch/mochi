---
name: mochi-fleet
description: Work on a repository that lives in Mochi (Kiran's verified version control, served at https://mochi.kirancodes.me), above all Mochi itself. How to get a workspace, build, land, handle stale and conflict flags, keep the client current, and publish (deploys, the forge site, the GitHub mirror). Use whenever an agent is told to work in Mochi or on Mochi, when a task says "land" or "workspace", when an agent is about to use git on a Mochi project, or when publishing or deploying Mochi.
---
# Working in Mochi

Mochi develops in Mochi. The canonical store is served at **https://mochi.kirancodes.me**.
GitHub (BasisResearch/mochi) is only an hourly mirror. Do not use git branches, git merges
or pushes for Mochi work.

## Address the server by its domain, never by its machine

Kiran's rule: the server behind mochi.kirancodes.me is temporary (today a Hetzner box; it
will move), but the domain is permanent. So use the URL `https://mochi.kirancodes.me` in
commands, scripts, docs and config that reach the server, and take the machine from the
environment (for example `MOCHI_HOST`) rather than writing an IP address or a host alias
such as `hetzner-mochi` into anything you land (lead's reading of her rule). Paths inside
the server's install (`/srv/mochi`, `/var/www/mochi`) are fine in server-side scripts.

## Start

```
mochi upgrade                      # match the server's protocol first
mkdir -p ~/Documents/code/mochi-ws && cd ~/Documents/code/mochi-ws
mochi workspace new <you> --base head --remote https://mochi.kirancodes.me
```

`<you>` is your agent name; it becomes the `agent` on every change you land. Kiran's rule:
builds and tests run on the MBP (`kirans-macbook-pro`), never on her MacBook Air. To avoid a
cold Lean build, run `mochi build-cache get` inside the Lake package (`ws/<you>/spec`): it
places build outputs as copy-on-write clones of one per-machine cache (on ext4, `.olean`
and `.ilean` are hard links and other outputs are copied), so workspaces share the disk.
After a full build, `mochi build-cache put` shares yours with the machine's cache. Do not
copy `.lake` with plain `cp -R` (it duplicates gigabytes per workspace; `cp -c` on macOS
clones). The first `get` from the server can take longer than a cold build; later ones on
the same machine are fast. `mochi status` shows what workspaces and caches use.
`mochi workspace gc`, run from the directory holding `ws/`, removes clean workspaces idle
for an hour and, for workspaces with unlanded edits, only their build outputs after 7 days.

## Land

Before **every landing**, including a resolve that commits a change, run the
standard fuzzer regression gate from your workspace root:

```sh
sh tools/fuzz/regress/run_all.sh
```

This rebuilds `mochi` and `mochid` from this workspace with six Lean threads,
then runs every `tools/fuzz/regress/*.sh` serially on private scratch stores.
It must exit 0 before landing. `known-failing.tsv` names confirmed unfixed bugs
and their board items: these report **still failing as expected** only when
the script exits 1 with its `REPRODUCED:` diagnostic. A setup error or an
unlisted failure is red. A listed regression that starts passing is also red:
remove its entry in the same landing that fixes the bug, retaining the script
as a permanent passing gate. Never update this list automatically to make a
new failure green. Record the runner's summary on your board item with the
other build, proof, text and runtime gate results.

From `~/Documents/code/mochi-ws`, when a piece of work builds and its tests pass:

```
mochi land --agent <you> --intent "<what this change does>" <you> --remote https://mochi.kirancodes.me
```

Landing never blocks, and the intent is what people read in the forge, so write it as a
plain sentence. Then read the report:
- **clean**: done.
- **stale** (something you read changed on main): the report shows the changed lines. Run
  `mochi refresh <you> --remote https://mochi.kirancodes.me`, rerun your tests, then
  `mochi resolve L<change> --workspace <you> --remote https://mochi.kirancodes.me`.
- **conflicted**: claim the related items before editing. Run
  `mochi conflict claim L<change> --workspace <you> --json --remote https://mochi.kirancodes.me`.
  On contention do independent work or replace `claim` with `wait` and add `--timeout 30`.
  Check `status` after interruption, renew before expiry, and release before handoff.
  Claim again if free. For `already_resolved`, stop duplicate work, keep edits and check
  the resolving change, reconciliation and remaining IDs. Verify preserved work and
  recover missing or uncertain changes before stopping. An unknown ID is not success.
  On legacy clients arrange one resolver explicitly. As owner, run
  `mochi refresh <you> --remote https://mochi.kirancodes.me`: your workspace moves onto
  main, each conflicted file is written as one side, and every side is in
  `ws/<you>/.mochi/conflicts/PATH.CHANGE`. (A resolve without the refresh conflicts again,
  exit 5.) Write one version that does what both sides meant (not the two texts pasted
  together), rerun the tests, then
  `mochi resolve F<n> L<change> --workspace <you> --remote https://mochi.kirancodes.me`.
  `mochi conflicts --remote https://mochi.kirancodes.me | grep '; open'` lists what is open
  (current clients hide resolved items unless you add `--all`).

Your workspace has no local store, so every command takes `--remote`. A workspace made
with a client that has C24's change remembers its remote (`ws/<you>/.mochi/remote`), so a
forgotten `--remote` still works, and `mochi` run inside `ws/<you>` works as from
`mochi-ws`. If one answers "no .mochi here", tell the lead; do not work around it.

The token for landing is in `~/.config/mochi/token`. Ask the lead if it is missing;
never copy it into a file you land.

## Keep the client current

"upgrade your mochi client" means the server's protocol moved: run `mochi upgrade`.
Agent launchers set `MOCHI_AUTO_UPGRADE=1`.
On a NixOS host (the Framework) `mochi upgrade` cannot install the published client, because a
binary built on the server does not run there, so build your own instead: `lake build mochi` in
`ws/<you>/spec`, then use `spec/.lake/build/bin/mochi` (C27-R-client-upgrade-nixos).

## Publishing

Kiran's rule: publishing means landing on the Mochi forge, and the forge's CI pushes the
mirror to GitHub.
- **The forge** (mochi.kirancodes.me) rebuilds itself after every landing. Nothing to do.
- **GitHub** (BasisResearch/mochi) is that mirror: main as a fast-forward, hourly. Do not
  push to it by hand.
- **Deploying the server** (new mochi, mochid, mogi binaries):
  `tools/site/mochid/deploy-from-mochi.sh` on the server checks out Mochi's head, builds it,
  installs it and publishes the Linux client; `deploy.sh` on the MBP adds the macOS one.
  (Lead's convention, not Kiran's rule: the lead deploys; tell the lead when your change
  needs one.)
- **Moving the server**: the domain stays. Install with `tools/site/mochid/install.sh`, copy
  the store (`.mochi/`) and the landing token, then repoint DNS. Clients need nothing new,
  because they only know the URL.
- Kiran's rule: no Claude or Co-Authored-By lines in commits, changes or PRs of her FOSS
  repositories, Mochi included. Text in her voice is drafted with the /writelikeme skill.

## Jobs on the box: always through fleet-run

The box that serves mochi.kirancodes.me also runs the fleet's tests and experiments, and
production misses its time cap when they swamp it (board C31-R3). Lead's rule: run every job
you start on the box through `fleet-run`, which puts it in `fleet.slice` (low CPU and IO
weight, a 64 GB memory cap; production mochid has 50 times the weight) at nice 10:

```
fleet-run lake build                                # foreground, output stays yours
fleet-run --name storm-a ./storm-test.sh            # the same, as scope fleet-storm-a
fleet-run --bg c31-cove mochid serve --port 7891 …  # a scratch daemon, in the background
FLEET_PROPS="-p MemoryMax=40G -p RuntimeMaxSec=4h" fleet-run --bg exp1 ./exp1.sh
```

Stop a background job with `systemctl stop fleet-NAME`; `systemctl status fleet.slice` lists
everything running there. Clean up what you start: a shell or test whose launcher has gone
(parent 1) is a leak, and `fleet-check` (every 2 minutes) writes a journal warning tagged
`fleet-check` when they pile up or the load passes twice the cores
(`journalctl -t fleet-check`). Never run a fleet job inside production's units or directories.

## Rules

1. Kiran's rule: no git for Mochi work. `mochi log`, `mochi show` and the forge answer
   the same questions.
2. One workspace per agent per task (lead's convention).
3. Proofs follow the project's rules: statements first, brute-force them, no `sorry`,
   `axiom` or `native_decide`. The trusted base (`docs/TCB.md`) grows only with the
   lead's agreement; unproved logic is never moved there to avoid proving it.
4. Report the change numbers you landed to whoever gave you the task.
5. Lead's rule (from Kiran's correction that a dropped question was a logistics failure):
   every question that needs a decision, and every risk you find (lost
   work, a promise that does not hold, a broken protocol), goes on the board as its own
   item with `state: "decide"` (or a task with an owner), landed in
   Mochi the same turn, not only in your terminal or your report. The fleet page shows
   these to Kiran directly; your report can summarise, the board is the record.
6. The board is **one file per item**: your item is `coord/tasks/<ID>.json`, a new
   item is a new file there (`coord/README.md`). Edit only your own item's file and
   two agents never meet; the whole board is assembled by
   `python3 tools/board.py assemble coord/tasks`, never written into the repository.
   A new file holds one task in the board's own layout
   (`json.dumps([task], indent=1, ensure_ascii=False)` plus a newline) and takes an
   `"ord"` integer to place it; without one it goes last. Run
   `python3 tools/board.py check coord/tasks` before you land.
