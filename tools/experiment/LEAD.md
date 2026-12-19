# Running E1: the lead's procedure

The lead is one Claude session in a Cove termling (the `cove` and `cove-team`
skills). It runs the schedule one run at a time, spawning interactive termlings;
**never `claude -p`**. Do not start any run before the pilot is cleared.

Two harnesses (docs/c13-spec.md, "Models and harness"):
- **opencode** (the main grid, the default): every agent is an opencode TUI session
  against the local llama-server (Qwen4-35B-A3B) on the box `root@2.29.250.90`.
  The agents run as their own isolated user, `e1oc` (`e1oc/box.sh`; PREREG amendment 2026-12-18), never as
  root. Runs live in `/home/e1oc/e1runs` and are linked from `/root/e1runs`, where
  https://mochi.kirancodes.me's experiment page reads them every 2 minutes
  (`run.json` and every `events.jsonl` under the run).
- **claude** (`prepare_run.py --harness claude`; the pilot runs this way): every
  agent is an interactive Claude Code session of the eval user `evals` (profile
  `second`) on the box, with the per-arm guard settings, spawned by the lead in a
  Cove termling through cove-remote. Runs live in `/home/evals/e1runs`, with
  arm C's read capture and stale flags as on the box. **Follow
  `claude_driver.md`**; it replaces steps 1, 3, 4, 6, 7 and 9 below.

## Once per machine

```sh
cd tools/experiment
./fetch.sh                                   # pinned sources into data/
python3 tasks.py --check && python3 schedule.py --check   # unchanged since preregistration
uv venv .venv && uv pip install -e data/cooperbench       # W1 grading (CooperBench's grader)
```

## One run

`R=/home/e1oc/e1runs/<run>` (claude harness: `tools/experiment/e1runs/<run>`), the next
run in `schedule.json` (the pilot first, in order). Commands below run on the box
(`ssh root@2.29.250.90`), from a checkout's `tools/experiment`.

1. `python3 prepare_run.py <run>`. It uses the frozen binaries in `/opt/e1oc/bin` (build 1869 for the whole study).
   One run at a time: every process of `e1oc` belongs to the current run.
   It refuses arm C without `mochi` (and, on Linux, `mochi-reads`) and arm D
   without `jj`; then stop and report, do not improvise. It writes `$R/run.json`
   with `status: prepared`; `bin/agent` sets `running`, `bin/event finished`
   `finished`, and `grade_run.py` `graded`.
   Arm C: no `.git` anywhere in the run's Mochi repository `$R/mochi`; the
   workspaces are `$R/mochi/ws/<role>` (in `run.json` "workspaces"), and
   `bin/agent` puts `$R/nogit` first on the agent's PATH (a `git` that refuses
   and logs `git_attempt`).
   **opencode, arms A and C (not W2): `oc_drive.py` does steps 3 to 8 on the box**, so no connection has to stay up:
   `systemd-run --unit=e1-drive --collect -p KillMode=process python3 -B $PWD/oc_drive.py $R`. Put each agent on the
   board as a read-only view: `ssh -t <box> tmux -L e1 attach -f read-only,ignore-size -t aN` (and `resolver`).
2. Board: `add_frame(title="<run>", w=40+660·cols, h=80+500·rows, near="me")`,
   cols = min(4, k+1), rows to fit k agents and the resolver.
3. Arm B only: start the queue in the background, `(cd $R && nohup ./bin/mq > mq.log 2>&1 &)`.
   Arm C only: start the read capture before any agent, `(cd $R && nohup ./bin/capture > capture.err 2>&1 &)`
   (it stops itself when `$R/finished` appears; `../bin/land` refuses while it is not running).
4. Spawn the resolver, then each agent, all into the run's frame.
   - opencode: `spawn(name="<run> aN", frame=…, command="ssh -t root@2.29.250.90 $R/bin/agent aN")`
     (and `… bin/agent resolver`). `bin/agent` starts opencode in the role's
     workspace, as `e1oc`, with the prompt file's text and `--auto` (no permission prompts),
     its sessions in `$R/.opencode/<role>`, and logs `spawned`.
   - claude: see `claude_driver.md` (`claude_driver.py spawns $R` gives each spawn).
   The prompt is the file's text, verbatim. Same model and settings for every termling.
5. W2 only, right after the last agent is spawned: land the scripted task A
   with `(cd <run.json workspaces.taskA> && ../bin/land)` (arm B: wait for
   `../bin/land --status` to show it merged). Then `./bin/event taskA_landed`.
6. Loop on `wait(mode="any")`; opencode has no hooks, so use `python3 oc_status.py $R --wait 580` instead, which
   returns when an agent ends its turn or is gone, or a ticket appears. Run every `./bin/event` as the agents'
   user (`setpriv --reuid e1oc --regid e1oc --init-groups --no-new-privs $R/bin/event …`): root must not write
   in a directory running agents can change.
   - An agent says DONE: check it has a `land` event with no `conflicts` (arm C:
     in `$R/mochi/.mochi/events.jsonl`, `"workspace":"aN"`; or a `resolve` that
     resolved its landing).
     If so, `./bin/event done agent=aN`, then `kill` it. If not, `send` it
     "Your change is not on main yet: run ../bin/land." (once; log
     `./bin/event nudge agent=aN`).
   - A new file in `$R/queue/` (check after every wait): `send` the resolver
     "New ticket in ../queue/."
   - A permission prompt or a question: answer only from the task. Anything
     else is a human intervention: `status(needs_you, …)`, and log
     `./bin/event intervention agent=aN what="…"`.
   - 45 minutes of wall-clock since an agent was spawned, still working or not: `./bin/event timeout agent=aN`,
     kill it (PREREG's per-agent timeout). opencode: start `oc_limit.py $R` on the box right after the spawns; it
     does this and records each agent's total time and whether it was still making progress.
7. When every agent is done or timed out and `$R/queue/` has no open ticket,
   `kill` the resolver, `touch $R/finished` (this stops arm B's queue), and
   `./bin/event finished`.
   opencode: `./finish_oc.sh $R` does this step after the termlings are killed, and steps 8 and 9.
8. Grade: `python3 grade_run.py $R` (writes `$R/outcome.json`), with the normal
   PATH. Arm C: it makes `$R/export.git` with `mogi export` (main) and the
   landed changes' trees; nothing in the run itself uses git.
9. Leave `$R` in place: it holds the repository, the events and the outcome.
   Tokens: `$R/tokens.json` (opencode, from `oc_tokens.py`); claude harness: `meter.py $R --status /root/e1-status.json`
   (into run.json and the page's budget bar). Then the next run.

Run directories sit under a directory named `e1runs` (the default root is
`/root/e1runs` on the box, else `tools/experiment/e1runs`; another root must
also be named `e1runs`), so `coord/tracker.py runs` can attribute every
transcript or opencode session to its run and role.
