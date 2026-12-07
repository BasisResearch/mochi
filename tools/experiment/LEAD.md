# Running E1: the lead's procedure

The lead is one Claude session in a Cove termling (the `cove` and `cove-team`
skills). It runs the schedule one run at a time, spawning interactive termlings;
**never `claude -p`**. Heavy runs go on the MBP (docker, Django test suites).
Do not start any run before the pilot is cleared (board task C13 for arm C).

## Once per machine

```sh
cd tools/experiment
./fetch.sh                                   # pinned sources into data/
python3 tasks.py --check && python3 schedule.py --check   # unchanged since preregistration
uv venv .venv && uv pip install -e data/cooperbench       # W1 grading (CooperBench's grader)
```

## One run

`R=e1runs/<run>`, the next run in `schedule.json` (the pilot first, in order).

1. `python3 prepare_run.py <run>`. It refuses arm C until `mochi land` exists
   and arm D until `jj` is on PATH; then stop and report, do not improvise.
2. Board: `add_frame(title="<run>", w=40+660·cols, h=80+500·rows, near="me")`,
   cols = min(4, k+1), rows to fit k agents and the resolver.
3. Arm B only: start the queue in the background, `(cd $R && nohup ./bin/mq > mq.log 2>&1 &)`.
4. Spawn the resolver, then each agent, all into the run's frame:
   `spawn(name="<run> resolver", frame=…, cwd="$R/resolver", command="claude", prompt=<$R/prompts/resolver.md>)`,
   `spawn(name="<run> aN", frame=…, cwd="$R/aN", command="claude", prompt=<$R/prompts/aN.md>)`.
   After each spawn: `(cd $R && ./bin/event spawned agent=aN session=<session>)`.
   The prompt is the file's text, verbatim. Same model and settings for every termling.
5. W2 only, right after the last agent is spawned: land the scripted task A
   from `$R/taskA` with `(cd $R/taskA && ../bin/land)` (arm B: wait for
   `../bin/land --status` to show it merged). Then `./bin/event taskA_landed`.
6. Loop on `wait(mode="any")`:
   - An agent says DONE: check `$R/events.jsonl` has a `land_clean` for it.
     If so, `./bin/event done agent=aN`, then `kill` it. If not, `send` it
     "Your change is not on main yet: run ../bin/land." (once; log
     `./bin/event nudge agent=aN`).
   - A new file in `$R/queue/` (check after every wait): `send` the resolver
     "New ticket in ../queue/."
   - A permission prompt or a question: answer only from the task. Anything
     else is a human intervention: `status(needs_you, …)`, and log
     `./bin/event intervention agent=aN what="…"`.
   - Nothing for 45 minutes from an agent: `./bin/event timeout agent=aN`, kill it.
7. When every agent is done or timed out and `$R/queue/` has no open ticket,
   `kill` the resolver, `touch $R/finished` (this stops arm B's queue), and
   `./bin/event finished`.
8. Grade: `python3 grade_run.py $R` (writes `$R/outcome.json`).
9. Leave `$R` in place: it holds the repository, the events and the outcome;
   the transcripts are under `~/.claude/projects/*e1runs*`. Then the next run.

Run directories sit under a directory named `e1runs` (the default root is
`tools/experiment/e1runs`; another root must also be named `e1runs`), so
`coord/tracker.py runs` can attribute every transcript to its run and role from
Claude's transcript folder name.
