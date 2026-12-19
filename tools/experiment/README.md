# E1: Mochi vs git for parallel agents (the harness)

The design is `docs/experiment-plan.md`; what is fixed before any run is `PREREG.md`.

| File | What it does |
|---|---|
| `fetch.sh` | clones CooperBench and STALE-bench at pinned commits into `data/` (gitignored) |
| `LICENSES.md` | their licences, and what each supplies versus what we construct |
| `tasks.py` → `tasksets.json` | the task sets: W1 CooperBench, W2 STALE real-derived, W3 controls; k = 3, 5, 8 |
| `schedule.py` → `schedule.json` | every run (workload × k × set × arm × repetition) in its fixed random order, and the pilot |
| `stale_scripts.py` | W2's task A: the scripted rename / signature / return-type change (reconstructed) |
| `prepare_run.py` | materialises one run: repository, workspaces, prompts, `bin/` tools |
| `runtools.py` | the run's `bin/land` (per arm), `bin/handoff`, `bin/mq` (arm B's queue), `bin/event`; all log to `events.jsonl` |
| `LEAD.md` | the lead termling's procedure: Cove frames, spawn, wait, steer, grade (never `claude -p`) |
| `claude_driver.md`, `claude_driver.py` | the claude harness: Claude Code agents as `evals` on the box; spawns, status/wait (completion from `../bin/done` and the Stop hook), finish |
| `e1oc/box.sh` | the opencode agents' isolated user on the box: apply, check, probe, rollback |
| `oc_drive.py` | an opencode run of arm A or C from start to grade, on the box |
| `oc_series.sh` | several such runs, one after another; stops if the harness fails |
| `oc_limit.py` | an opencode run: the 45-minute per-agent timeout, and each agent's state when it ended |
| `oc_status.py`, `finish_oc.sh`, `oc_tokens.py` | an opencode run: where its agents stand; stop, grade, count and lock it; its tokens |
| `meter.py` | tokens per role and run from the agents' transcripts, and the weekly-usage share, into run.json and the page's budget |
| `guard/` | the per-arm Claude Code settings (`/etc/mochi-evals`): `vcs_guard.py` and `e1_hook.py` (spawned / turn_end / weekly usage) |
| `synthetic/` | dry-run task sets (workload W0, `prepare_run.py --synthetic`), never in the schedule |
| `grade_run.py` | grades a finished run into `outcome.json` |
| `w4/` | E2, workload W4: PFR (Lean) with proofs replaced by `sorry`, its blueprint graph, the facts gate and grader (`w4/README.md`; `prepare_run.py --w4`) |
| `analysis/analyze.py` | the preregistered analysis (`--selftest` plants effects and checks it finds them) |
| `../../coord/tracker.py runs` | tokens per run and role, from the transcript folders |

Status (2026-12-05): set up only, no runs. Arm C waits on board task C13, and
arm D needs `jj`. The pilot waits for C13.

Self-checks, all light: `python3 tasks.py --check`, `python3 schedule.py --check`,
`python3 analysis/analyze.py --selftest`.
