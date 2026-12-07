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
| `grade_run.py` | grades a finished run into `outcome.json` |
| `analysis/analyze.py` | the preregistered analysis (`--selftest` plants effects and checks it finds them) |
| `../../coord/tracker.py runs` | tokens per run and role, from the transcript folders |

Status (2026-12-05): set up only, no runs. Arm C waits on board task C13, and
arm D needs `jj`. The pilot waits for C13.

Self-checks, all light: `python3 tasks.py --check`, `python3 schedule.py --check`,
`python3 analysis/analyze.py --selftest`.
