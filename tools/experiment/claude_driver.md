# Running E1 with Claude agents (the claude harness)

The lead's procedure when the agents are Claude Code sessions on the box
(`ssh hetzner-mochi`), not opencode. It replaces steps 1, 3, 4, 6, 7 and 9 of
`LEAD.md` for this harness; the rest (frames, task A, grading) is as there.

Kiran's rules: every agent is an **interactive** Claude Code session in a Cove
termling, logged in as the eval user's profile `second`: never `claude -p`,
never an API key. Evals may spend at most **15% of the weekly maximum**: meter
every run (step 7) and stop if the page's budget bar nears the cap.

## What is on the box

| Where | What |
|---|---|
| `/srv/e1` | the harness checkout (root-owned, readable by `evals`); run everything from `/srv/e1/tools/experiment` |
| `/home/evals/e1runs/<run>` | each run, owned by `evals`; `bin/`, `nogit/`, `prompts/` stay root's. Linked from `/root/e1runs/<run>` so the experiment page (rebuilt every 2 min from `/root/e1runs`) shows it |
| `/etc/mochi-evals/arm-{A,B,C,D}.json` | the settings each agent runs with: `vcs_guard.py` (PreToolUse; arm C refuses git in any form and logs `git_attempt`; no arm can edit the guard, Claude settings or Mochi's log) and `e1_hook.py` (SessionStart logs `spawned`, Stop logs `turn_end`, the status line records the account's weekly usage to `<run>/usage.jsonl`) |
| `/srv/mochid/bin/{mochi,mogi}`, `/root/mochi-reads` | arm C's tools and the read capture (root) |
| `/usr/local/bin/cove-remote` | cove-remote's server side, also at the kitty checkout's path |

## Finishing a run (since 2026-12-10)

After the agents are stopped, run `finish_run.sh <run> <status file>` as root (E1: `/root/e1-status.json`).
It replaces the separate finish, grade and meter steps: it archives the transcripts, exposes the sealed oracles,
grades, meters and locks the run (`e2iso/README.md`).

## One run

`R=/home/evals/e1runs/<run>`, `X=/srv/e1/tools/experiment`.

1. **Prepare** (as root on the box):

   ```sh
   cd $X && MOCHI=/srv/mochid/bin/mochi MOGI=/srv/mochid/bin/mogi MOCHI_READS=/root/mochi-reads \
     python3 prepare_run.py <run> --harness claude
   ```

   Add `--model claude-haiku-4-5-20251001` (the full run's model) to run every role on that
   model (`agent-profile run second --model …`); run.json records it as "model" (null: the
   profile's default, claude-opus-5-5 in the pilot).

   It writes `$R/run.json` ("launch": one command per role, also in
   `$R/launch.txt`), the prompts (the arm's version-control paragraph is the only
   difference; they end with `../bin/done`, then DONE), marks the workspaces
   trusted in the profile, and hands the run to `evals`. Each launch command is:

   ```sh
   cd <ws> && E1_RUN=<run> PYTHONDONTWRITEBYTECODE=1 PYTEST_ADDOPTS='-p no:cacheprovider' \
     agent-profile run second --settings /etc/mochi-evals/arm-<X>.json --permission-mode auto "$(cat <prompt>)"
   ```

   (no `.pyc` or pytest cache: Mochi has no ignore rules yet, and two
   workspaces' bytecode for the same module lands as a tree conflict; the same
   in every arm).

2. **Arm C: start the read capture** before any agent (root; `< /dev/null` or
   the ssh call hangs): `ssh hetzner-mochi "cd $R && setsid ./bin/capture > capture.err 2>&1 < /dev/null & exit" < /dev/null`
   (if ssh still hangs, the capture is already running: check `capture.pid`).
   Arm B: start the queue the same way with `./bin/mq > mq.log`.
3. **Spawns:** `ssh hetzner-mochi python3 $X/claude_driver.py spawns $R` gives the
   frame size and, resolver first, each role's `name`, `command` and `kill`.
   `add_frame` with that size, then for each role
   `spawn(name=…, frame=…, command=<command>, cwd=<your own cwd>, auto_mode=false)`
   with **no `host`**. The command runs on your own Mac and calls
   `cove-remote attach --session <run>-<role> … hetzner-mochi -- su - evals -c '<launch>'`,
   so the Mac needs the `hetzner-mochi` ssh alias (this MBP has it). The cove
   `host=` route did not work in the dry run: the Cove's Mac couldn't reach
   `hetzner-mochi`. Send no prompt: it is in the launch command. The
   SessionStart hook logs `spawned` with the session and transcript path; no
   trust or auto-mode dialog appears. On a profile's first session Claude Code
   may offer "Try the new fullscreen renderer?": answer `2` (Not now). That is
   UI, not the agent, so it does not count as an intervention.
4. **W2:** land task A as in LEAD.md step 5.
4b. **Budget hard stop** (root, before the first spawn):
   `python3 $X/budget_watch.py $R [--run-cap TOKENS]` (in a Monitor). It meters every 5 s and stops
   every agent when the weighted total, plus 30 s at the current rate, reaches the cap. A 60 s check
   let three Haiku agents (~2M weighted tokens a minute) overshoot by 3 points. After a stop, tear
   down as below.
5. **Watch:** `ssh hetzner-mochi python3 $X/claude_driver.py wait $R --timeout 600 < /dev/null`
   returns when a turn ends, a done marker or ticket appears, or something
   lands, with `todo`: what to do now. Cove's `wait` on the termlings works too.
   - **Done and landed** (`../bin/done` ran or the last turn ended in DONE, and
     a clean `land`, or in arm C a resolve of its landing): `./bin/event done agent=aN`,
     `kill` the termling **first**, then end the Mac-side attach
     (`pkill -f "cove-remote attach --session <session> "`), then run its `kill` command. A termling
     spawned through this Mac's cove-remote (the default for a remote lead) is only detached by
     `kill`: its Mac session keeps the attach running, and the attach restarts the box session when
     that ends (2026-12-08: a1 of an aborted run ran on unattended for an hour). The other order restarts it: the
     termling's `cove-remote attach` sees the session end and starts it again, running
     the launch command anew (the pilot's first run: a second resolver session).
   - **Done but not landed:** `./bin/event done agent=aN landed=no`, kill it.
     No nudge. Mid-run the lead sends nothing but the resolver's handoffs; the
     feature counts as not landed (PREREG: outcomes, not exclusions).
   - **New ticket** in `$R/queue/`: `send` the resolver `New ticket in ../queue/.`,
     then `./bin/event resolver_told tickets=<the list>` (the driver stops asking).
   - **Silent 45 min:** `./bin/event timeout agent=aN`, kill it.
   - **A permission prompt or question** that the task can't answer is a human
     intervention: `./bin/event intervention agent=aN what="…"` (the run is redone, PREREG).
   Run `./bin/event` from `$R` as evals (`su evals -c "E1_RUN=$R ./bin/event …"`)
   or as root; both append to `events.jsonl`.
6. **Finish:** when `todo` says every agent is done and no ticket is open, kill
   the resolver (termling and session), then `python3 $X/claude_driver.py finish $R`
   (touches `finished`, stopping the capture and the queue).
7. **Grade and meter** (as evals, so the run stays theirs):
   `su evals -c "cd $X && python3 grade_run.py $R"`, then as root
   `python3 $X/meter.py $R --status /root/e1-status.json`. meter writes
   `run.json` "tokens" (input, output, cache read, cache write per role, per
   turn category, and in total, deduplicated per message id; subagent
   transcripts included) and "usage" (the account's weekly % at the run's
   start and end, and their difference), and sets the page's budget bar to the
   sum of those differences. Before the next run, check that bar is well under 15%.

## The budget is measured tokens

Kiran (2026-12-07): 15% of the weekly maximum is at most **8.5M measured eval tokens** in total (all
runs and roles; input + output + cache read + cache write). That is the pilot's calibration: its first two
runs measured 6.25M tokens while the account meter, which also counts the other agents on `second`,
rose 11 points. `meter.py --status` sets the page's bar to measured / 8.5M × 15%. Before each run,
estimate its tokens from like runs and start it only if it fits in what is left.

## Weekly usage: what the numbers mean (reference only)

The status line gets `rate_limits.seven_day.used_percentage` from Claude Code
(the `/usage` "current week" figure) for the account the profile is logged in
as. It is:

- **whole percent:** a small run shows a delta of 0;
- **account-wide:** anything else using account `second` in the same window
  (other agents on other machines) counts too, so a run's delta is an upper bound.

Tokens are the exact measure. Per-run cost is better read from tokens than from
the status line's `cost_usd`.

## The dry run (2026-12-07)

Run `e1-dry-C-W0-k2-s00-r{1,2}`: `prepare_run.py --synthetic synthetic/w0-greet.json --arm C`,
2 agents (a1 changes `greet`, a2 builds `shout` on it), arm C, capture on.

- **Guard:** a1's `git status` was refused and logged as `git_attempt` (once per run).
- **Landings:** a1 landed clean. a2 landed **flagged stale** against a1's
  change (read set `greet.py`, from the fanotify capture and read-slice). In r2,
  a2 fixed it from the flag in a fresh workspace and landed clean.
- **Grading:** r2 final `main` passed both tasks, 0 silent faults.
- **r1 found three bugs, now fixed:**
  - `.pyc` tree conflict: now the launch env.
  - `bin/done` was not installed.
  - "not saying DONE" was counted as DONE.
- **r1 also exposed the grader:** it crashed on a run that ended with `main`
  conflicted, and couldn't regrade. Both fixed: such a run now grades with
  `final_conflicted` and no silent faults.
- **Metering:**
  - r1: 2.2M tokens, 8.5k output, mostly the resolver.
  - r2: 0.7M tokens.
  - Both runs: weekly usage 36→36% and 37→37%.
