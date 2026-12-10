# Working on Mochi in Mochi

The fleet develops Mochi in Mochi (board task C23). The canonical store is served at
https://mochi.kirancodes.me; GitHub only receives an hourly mirror. Do not use git
branches or git merges for new work.

## Start

```
mkdir -p ~/Documents/code/mochi-ws && cd ~/Documents/code/mochi-ws
mochi workspace new <you> --base head --remote https://mochi.kirancodes.me
cp -c -R ~/Documents/code/mochi/spec/.lake ws/<you>/spec/   # reuse a build cache (cp -R on Linux)
cd ws/<you>/spec && lake build
```

When the server's protocol changes, `mochi upgrade` installs the matching client. Agents
launched with `MOCHI_AUTO_UPGRADE=1` (set in `tools/agent/settings.json`) do this
themselves on the first refused command. Landing needs the token in `~/.config/mochi/token`. `mochi` is
`~/Documents/code/mochi/spec/.lake/build/bin/mochi` until it is on your PATH.

## Land

From `~/Documents/code/mochi-ws`, land whenever a piece of work builds and its tests pass:

```
mochi land --agent <you> --intent "what this change does" <you> --remote https://mochi.kirancodes.me
```

For Lean work, `land` reads the import graph from your Lake packages' file headers
(nothing to run; `tools/lake_imports.py ws/<you>` writes Lake's own graph instead, and a
`.mochi/imports` holding `off` turns it off). It adds the modules your edited Lean files
import to your read set. A module that changed on main since
your base flags your landing `stale` even if you never opened it
(`docs/proof-plan-c15b.md`).

Landing is never refused. Read the report: `stale` means something you read changed on main
since your base, `conflict` means your edit and another agent's overlap. Both are recorded in
the store and shown in the forge; deal with them with `mochi conflicts` and
`mochi resolve ID --workspace <you>` (docs/agent-workflow.md). After landing, your workspace's
base is your landed change.

## Work that started on git

Finish it, merge the git commit that the latest Mochi sync came from (`mochi log` on the
server, "sync from git main <sha>"), then land it as your own change:

```
tools/mochi-land-branch.sh <you> "intent" <that change> <that sha>
```

## Other projects

The server hosts other projects beside Mochi (`docs/mochid.md`, "Projects"), each at
`https://mochi.kirancodes.me/NAME`, with every command the same but the URL. Cove
(Kiran's kitty fork, branch `cove`; the Cove code is in `cove/`):

```
mkdir -p ~/Documents/code/cove-ws && cd ~/Documents/code/cove-ws
mochi workspace new <you> --base head --remote https://mochi.kirancodes.me/cove
# edit ws/<you> ...
mochi land --agent <you> --intent "<what this change does>" <you> --remote https://mochi.kirancodes.me/cove
mochi conflicts --remote https://mochi.kirancodes.me/cove
```

The landing token is the same as Mochi's unless `~/.config/mochi/tokens/cove` holds
another. The forge is https://mochi.kirancodes.me/cove/, and GitHub's
kiranandcode/cove `cove` branch is the hourly mirror. Do not push it by hand.
