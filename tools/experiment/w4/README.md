# E2: workload W4, parallel proof filling on PFR

Plan: `docs/experiment-plan.md`, "Workload 4". The harness is E1's (`prepare_run.py --w4`,
`runtools.py`, `grade_run.py`, `meter.py`, `budget_watch.py`, `/etc/mochi-evals` guards, user `evals`);
this directory adds the task and its grader. Nothing here calls a model.

## Source, pinned

- **PFR** (github.com/teorth/pfr, Apache-2.0) at **`6569112`** (2026-09-17, "bump mathlib to db1c574"),
  Lean **v4.34.0**, Mathlib **`db1c5741`**. Not PFR's head (`33488bf`, v4.37.0-rc1): C17's elaborator
  (`leanfacts`) runs Lean in process and must import the project's oleans, so the project's toolchain
  has to be one Mochi builds with. `6569112` is PFR's last v4.34 commit; Mochi's `spec/` builds
  unchanged on v4.34.0 (it pins v4.34.1), and that build is `/opt/e2-env/bin/leanfacts`.
- Build on the box (32 threads), `lake exe cache get` then `lake build PFR`: toolchain 16 s, Mathlib
  cache 50 s, PFR's 73 modules 72 s. Disk: `.lake` 7.4 GB (Mathlib's oleans most of it), toolchain 2.9 GB.
- **Leakage:** PFR's proofs have been public since 2023 and models may have seen them. W4 measures
  coordination (landings, conflicts, statement drift, tokens), not proving ability. Recorded in
  every task.json and outcome.json.

## On the box

| Where | What |
|---|---|
| `/srv/e2/pfr` | the PFR checkout at the pin, built |
| `/opt/e2-env/lean`, `/opt/e2-env/packages` | the toolchain and the prebuilt Lake packages (Mathlib, ...), root-owned, read-only; every workspace's `.lake/packages` links here |
| `/opt/e2-env/bin/{leanfacts,mochi,mogi}` | `leanfacts` (C17, v4.34.0 build), the deployed `mochi`/`mogi` |
| `/srv/e2/graph.json` | the blueprint graph (`blueprint.py`) |
| `/srv/e2/proofs.jsonl` | every theorem's proof span (`SorryOut.lean`, Lean's parser) |
| `/srv/e2/tasks/<name>` | a task (`task.py build`, `prep_task.sh`) |
| `/srv/e2/harness` | the harness checkout W4 runs use (not `/srv/e1`, which E1's live runs use) |

## Files

| File | What it does |
|---|---|
| `blueprint.py` | the blueprint's dependency graph from its LaTeX (`\label`, `\lean`, `\uses`, `\leanok`): 218 nodes, 497 edges |
| `SorryOut.lean` | `lake env lean --run SorryOut.lean F`: each theorem/lemma's full name and the byte range of its proof (`declVal`), from Lean's own parser |
| `task.py build` | a task: obligations (by blueprint nodes or whole files), the repository trimmed to their import closure, each proof replaced by `:= by sorry`, everything before it byte-identical |
| `prep_task.sh` | Mochi stores of the original and sorried trees with the facts cache seeded, `leanfacts dump` of both, `task.py check` (every statement's elaborated hash unchanged), the pin policy (`pin` every declaration), `src.git` |
| `graphcheck.py` | the blueprint's edges against Lean's `uses` facts |
| `grade.py` | W4's grader (from `grade_run.py`): `lake build`, then C17 facts of the final main against the original's |
| `selftest.sh`, `selftest_edit.py` | the harness self-test with scripted agents: both arms, a proof race, a weakened pinned statement |

## A run

As E1's claude harness (`claude_driver.md`), with `--w4 TASK` and a W4 run id:

```sh
cd /srv/e2/harness/tools/experiment
MOCHI=/srv/mochid/bin/mochi MOGI=/srv/mochid/bin/mogi MOCHI_READS=/root/mochi-reads \
  python3 prepare_run.py e1-pilot-C-W4-k3-s01-r0 --harness claude --w4 /srv/e2/tasks/pfr-s1 --arm C
```

Every agent gets the same obligation list. Only the version-control paragraph differs: arm A is E1's
git paragraph; arm C is E1's Mochi paragraph plus the obligation queue (`../bin/obligations`,
`../bin/claim`, `../bin/release`: C14 P6, `mochi obligations/claim/release`) and one sentence on the
facts gate. Arm C's `../bin/land`, under a per-run lock, builds the workspace's files in the harness's own
directory (`RUN/hbuild/<ws>`, a copy of its build of main, `hbuild/main`, made at prep), then runs `mochi
land` with `MOCHI_LEANFACTS`: `mochi land` runs `leanfacts statements WS RUN/hbuild/<ws>` (the pinned
statements' fingerprints and the workspace's facts, from those `.olean` files) and, when that cannot say,
`leanfacts write-all` (elaborating). The land report carries the P1-P3 verdict, with `"fingerprint": true`
when the fingerprints were used (`.mochi/pinned` pins every declaration of the original). After a clean
landing `leanfacts promote` makes the workspace's nodes main's; after any other, the harness rebuilds main.
`events.jsonl` times each part: `w4_build`, `statement_check` (how, ms), `w4_promote`, `w4_main` (PREREG
amendment 2026-12-09). The agent's own `.olean` files are never read. Landing never blocks; a flagged
landing is still on main.

To try a `leanfacts` before deploying it, give `prepare_run.py` `E2_LEANFACTS=PATH` (and `MOCHI=PATH` for
`mochi`); the run's `run.json` records both.

Grading (`grade_run.py RUN`, as evals): the run passes when the final main builds, no declaration uses
`sorryAx`, every original declaration keeps its elaborated statement hash (and every definition its
value hash), and every declaration's axioms are within propext, Classical.choice and Quot.sound with no
new `axiom`. `silent_faults` counts statements changed on the final main (W4's analogue of E1's H2).

## leanfacts on a Mathlib-sized project

One process cannot extract PFR: each module's elaboration re-imports its Mathlib closure, and the
compacted regions it reads are never freed (`docs/proof-plan-c17.md`, "Memory"): 74 GB and still
going on full PFR before it was stopped. `LEANFACTS_BUDGET_MB` (this change) makes a pass checkpoint
the incremental cache after each elaborated module and stop with exit 75 once anonymous memory passes
the budget; a driver reruns until 0. With budget 1 (one module per pass) a pass peaks at 5-8 GB and
takes about 55 s, most of it the base import. Budgets above that were unreliable under a cgroup cap
(one pass reached 70 GB before its check fired); the scripts use 1. Seeding a store's cache from
another (`SEED=`, and the sorried tree from the original) makes only changed modules re-elaborate.

## Measured (2026-12-08)

- **Blueprint graph vs Lean** (`graphcheck.py` on the full PFR facts, 1424 declarations, 72 one-module
  passes, 84 min): of 497 blueprint edges, 320 are direct Lean uses, 105 transitive, 40 absent (the
  Lean proof goes another way; 33 of them proof edges) and 32 touch a node outside the project (moved
  to Mathlib). Lean has 472 direct uses between blueprint nodes that the blueprint does not draw,
  mostly uses of definition nodes. `/srv/e2/graphcheck.json`.
- **Tasks** (`/srv/e2/tasks`): `pfr-dry3`, blueprint `data-process`, `data-process-unc`,
  `data-process-unc-one` (3 theorems, 24 proof lines, 27 modules, 526 declarations); `pfr-s1`, the
  largest connected blueprint component inside `Entropy/Basic` and `RuzsaDist` (32 nodes, 41 theorems,
  486 proof lines: 19 of at most 5 lines, 17 of 6-20, 5 longer; 33 modules, 735 declarations). Both
  `check.json` ok: every declaration's elaborated statement unchanged, every obligation a sorry.
- **Self-test without a model** (`selftest.sh`, runs `e1-dry-{A,C}-W4-k2-s00-r9x`): arm A, a proof
  race conflicts in git and a weakened pinned statement lands silently; arm C, the race's second proof
  is dropped proof-irrelevantly (`p4_dropped`), the weakening lands flagged (`pinned_changed`), git
  is refused and logged. The grader finds the weakened statement in both. Arm C's landing spent
  about 2.5 min in `leanfacts write` (main and workspace); with `leanfacts write-all` and the base
  cache it is about 8 s (`docs/proof-plan-c17.md`, "Landing speed"). The first `leanfacts` call of a
  run (`prepare_run.py`'s, before any agent starts) writes the base cache, about 1 min.
- **Agent dry run, arm C** (`e1-dry-C-W4-k2-s00-r1`, Opus 5.5, auto mode, budget run cap 0.8M): a1
  claimed all three obligations at once, proved them in about two minutes and landed clean (gate
  exact, ok); a2 waited on the queue; budget stop at 0.87M weighted tokens (767k cache read, 98k
  cache write, 4.9k output). Graded passed: 3/3, statements unchanged, standard axioms. Arm A's dry
  run is prepared (`e1-dry-A-W4-k2-s00-r1`) and not run: the eval budget was at its cap.

## Held-out tasks (2026-12-10)

`task.py build OUT --project mochi --src-dir DIR --commit mochi:N --proofs proofs.jsonl --files F --only A,B,...`
makes a task from Mochi's own `spec/` (no Mathlib, written after the models' training cutoff). It keeps the
`Mochi` library's import closure and nothing else, and sets the toolchain to v4.34.0. The prompt uses
`task.json`'s `about` and `build_hint` (no blueprint). Prep with `E2ENV=/opt/e2-env-1210` (frozen binaries,
see its README). Tasks: `mochi-dry2` (2 easy proofs, dry runs), `mochi-recover`, `mochi-boot`,
`mochi-linesorder` (6 proofs each). Plan and sizing: `docs/e2-plan.md`.
