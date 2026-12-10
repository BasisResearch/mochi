# E2 plan: git vs Mochi on held-out work

Written 2026-12-10 by e2-pfr. Status: **proposed**, waiting on Kiran (board D15). Nothing here has run
except two dry runs (0.47M tokens). The protocol is `tools/experiment/PREREG.md`, amendment 2026-12-10.

## Why the pilot can't be the comparison

The pilot pair (`e1-1209-{A,C}-W4-k2-s00-r1`, three hard PFR lemmas): arm A (git) closed 2 of 3 at its
2.25M cap, arm C (Mochi) closed 3 of 3 at 1.78M. Three problems make it unusable for a claim:

1. **The proofs were reachable.** PFR's proofs are public and probably in the model's training data.
   On the box, the agents' user `evals` can also read the whole PFR proof text (`/srv/e2/pfr`,
   `/srv/e2/proofs.jsonl`), and it has open network access with WebFetch/WebSearch allowed. The
   pilot transcripts show no agent opening those paths or the web. Even so, proofs written in about
   two minutes are what you'd expect if the models remembered them.
2. **Too little parallelism.** There were 2 agents and 3 lemmas, so in arm C one agent claimed every lemma.
3. **One pair, and arm A was truncated by its cap.**

## The fixed task set

Four task sets: three Lean and one non-Lean. Each has a mechanical success check.

| Id | What | Agents | Work | Success check |
|---|---|---|---|---|
| `mochi-recover` | Mochi `spec/` `Crash/Proof/Recover.lean` | 4 | 6 proofs, 119 lines, one file, 21 modules | `w4/grade.py`: final main builds; no `sorryAx`; every original statement and definition hash unchanged; axioms within propext, Classical.choice, Quot.sound |
| `mochi-boot` | `Swap/Proof/Boot.lean` | 4 | 6 proofs, 138 lines (good_findS uses good_findFrom uses top?_max), 34 modules | same |
| `mochi-linesorder` | `Impl/Fast/Proof/LinesOrder.lean` | 4 | 6 proofs, 178 lines (ordStep_sim uses oinv_ins uses chain_insert; run_fail uses place_ok) | same |
| `W2-k5-s00` | E1's W2: STALE-bench on Django `4b2b4bf` | 5 | a scripted breaking change (task A) plus consumer tasks in shared modules | `grade_run.py`: the STALE oracle and Django's module tests on final main; silent faults = passes alone, fails together |

**Why these are held out.**

- *Lean:* Mochi's `spec/` was written from 2026-11 on, after the models' training cutoff (2026-06), so
  no model has seen these proofs. Each task is trimmed to its import closure, so code that comes later
  in the dependency order (where a copy of a proof could sit) is not in the repository. It is plain
  Lean core, with no Mathlib: the task's main builds in 1-2 s and Mochi's whole library in 63 s on the
  box, against PFR's 72 s plus Mathlib.
- *Non-Lean:* STALE-bench was published in 2026-09 (arXiv 2609.25396), also after the cutoff. E1's
  W1 (CooperBench) is not used. Its gold patches are public and older than the cutoff.
- *Reachability* is closed by the isolation step below (P1). P1 was done on 2026-12-10.

**Why coordination matters.** Four or five agents share one file (Lean) or a few modules (W2), and
the obligations depend on each other. Claims, races, conflicts and stale reads are all likely.

Built on the box: `/srv/e2/tasks/mochi-{recover,boot,linesorder}` (`task.py build --project mochi`, then
`prep_task.sh`). Every `check.json` is ok. W2 is built too (P4).

## Arms

| Arm | Version control | Fixed for the whole study |
|---|---|---|
| A | git: a worktree per agent, `bin/land` rebases and fast-forwards (E1's arm A) | same prompts, model, resolver, grader |
| C | Mochi: a workspace per agent, `bin/land` = `mochi land` plus the facts gate; obligation queue for W4 | `/opt/e2-env-1210`: `mochi`/`mogi` build 302 (copied, so later deploys do not change them), `leanfacts` from change 298 on Lean v4.34.0 |

The lead's brief named build 286. The server was redeployed to **build 302** at 13:03 CET today, a
minute before the dry runs, so the dry runs ran on 302, and 302 is the build frozen above. If a
later build should be used, re-freeze before the first run and record the change on the board, never
during a run.

Model: claude-opus-5-5, interactive Claude Code sessions as in E1. Never `claude -p`, never an API key.

## Runs, caps, metrics, analysis

- **Unit:** a pair = one arm A run and one arm C run of the same task set, run back to back in random
  order (seed 20261210).
- **Caps:** 7M weighted tokens per run (about twice the expected cost) and 75 minutes of wall time per
  run. A run that reaches a cap is an outcome, not an exclusion. Its tokens count as the cap and its
  work counts as what is on main.
- **Primary metric:** tokens per run (all roles, weighted as in E1).
- **Secondary metrics:** tasks closed (obligations proved, or features passing on final main); wall
  time (first spawn to last landing); conflicts; stale flags; handoffs; landing time (per landing:
  build, statement check, `mochi land` or rebase); silent faults.
- **Test:** the paired log ratio log(C/A), one value per pair. Report its mean with a 95% CI and the
  Wilcoxon signed-rank p. A difference is claimed only if both are below α = 0.05, two-sided. Pairs
  where both arms hit the cap count as ties. Tasks closed get a paired difference with a CI, reported
  but not tested.
- **Minimum to claim anything:** 6 pairs (12 runs), and only if all 6 point the same way. That is the
  smallest n where Wilcoxon can reach p < 0.05.
- **Planned:** 8 pairs (16 runs), 2 per task set. If pair-to-pair spread is like E1's (SD of the log
  ratio ≤ 0.25), this has 80% power to detect a token difference of 25% or more. E1's pilot saw 22%.
  12 pairs would detect 20%.

## Cost

Measured: starting a Claude session on the basis profile costs about 90k tokens (cache write plus
read) before any work. A 4-agent run plus its resolver therefore spends about 0.45M on startup.
Calibration: 0.4M tokens per point of basis's week (D14), or about 40M per week. E1's figure for
another account was 1.76 points per 1M, about 57M per week. The figures below use the stricter one.

| Per run | Expected | Cap |
|---|---|---|
| Lean slice (k=4, 6 proofs) | 2.5-5M | 7M |
| W2-k5 (k=5) | 3-5M | 7M |

| Scope | Runs | Tokens | Basis weeks | Claim? |
|---|---|---|---|---|
| (b) 1 pair per task set | 8 | 20-40M (mid 29M; caps 56M) | 0.5-1.0 | no, effect size only |
| **(a) 2 pairs per task set** | **16** | **40-80M (mid 58M; caps 112M)** | **1.0-2.0** | **yes, if ≥25%** |
| (c) 3 pairs per task set | 24 | 60-120M (mid 86M; caps 168M) | 1.5-3.0 | yes, if ≥20% |

Plus prep: one W2 dry run (at most 0.5M).

Wall time: about 1-1.5 h per run, one run at a time on the box. That is 16-24 h of box time for
(a). Tokens are the limit, not time.

## The account problem

**Update 2026-12-10 16:37 UTC** (dashboard): basis is at **81%** (resets 12-14 22:00 UTC), up 7 points since
12:08 UTC, so the fleet still uses about 35-40 points a day on it. The other accounts: one gmail account
at 19% (resets 12-17 03:00 UTC) and three at 98-100%. The box's `evals` user has three logged-in
profiles: `basis`, `kirang01` (100%, resets 12-16 02:00 UTC) and `second` (100%, resets 12-13 17:00 UTC).
The 19% account has no profile on the box. Using it would need a login like D9.

The deploy moved again, to build 349 (16:46 CET). The study stays on the frozen build 302 unless Kiran
asks for a re-freeze, which happens before the first run and never during one.

**No dry run this session.** The brief allowed one of up to 0.5M on basis. Basis is at 81% and the fleet
needs what is left before the reset. The harness already passed on build 302 (arm C, held-out Lean,
graded passed). W2 was prepared and graded with no agents on both arms. What a dry run would still
check is arm A on a held-out Lean task and a W2 run with agents. Both belong on the account and week
the study runs in, so they are the first step of the schedule.

Earlier figures (12:08 UTC):

Basis was at 73% this morning and is at 74% now (2026-12-10 12:08 UTC). It resets 2026-12-14 22:00
UTC. Its 7-day history shows the fleet using about 40 points a day (from 0% on 12-07 to 71% on
12-10). E2 cannot fit on basis alongside the fleet:

- at a 30%-a-week share (about 12M), (a) takes 5-6 weeks;
- a dedicated account at up to 75% a week runs (a) in two weeks.

## Schedule for (a) on a dedicated account

| When | What | Tokens |
|---|---|---|
| before the reset | P2 fingerprint path (P1 and P4 done; no tokens) | 0 |
| after the account's reset | dry runs: W2 arm C and `mochi-dry2` arm A (stop at 0.5M together) | ≤0.5M |
| week 1 | stage 1: 4 pairs (one per task set), random order | ~29M |
| week 2 | stage 2: 4 pairs | ~29M |
| end of week 2 | grade, meter, analysis, `docs/e2-results.md` | 0 |

Nothing is looked at between stages beyond harness health (a failed prepare or grade is rerun, as
PREREG says).

## Prep before any confirmatory run (no tokens)

- **P1 E2-iso: done 2026-12-10 13:38 CET** (`tools/experiment/e2iso`, PREREG amendment "E2-iso"): no web tools, no MCP servers, egress to Anthropic only, held-out copies unreadable to `evals`. E2-iso-transcripts is also done: finished runs' transcripts go to a root-only archive.
- **P2.** On the held-out tasks the statement check fell back to elaboration (10 s, still correct) with "no
  current base file for the workspace's imports", and `leanfacts promote` failed. Replaying it on a copy
  of the dry run (2026-12-10) reproduces the fallback. After `leanfacts write` a new base file appears
  under a different key, so the base file seeded from the task store (`prep_task.sh`) is not the one
  the workspace's imports look up. The key includes the `leanfacts` binary's path and stat
  (`FactsBase.headKey`), and the task's external imports are only `Init`. That narrows the cause but
  doesn't settle it: the earlier guess, a clash between the task's `Mochi.*` names and `leanfacts`'s
  own, is not confirmed. Both arms are unaffected (arm A has no gate). Arm C's landing time includes
  the 10 s. Fix before the first run, or record the fallback in the amendment.
- **P3.** `budget_watch`'s 30 s rate projection stops a small-cap run during startup (dry run r1
  stopped at 9 s). For runs capped at 7M it does not matter. Dry runs use `--margin 5`.
- **P4 (done 2026-12-10, no tokens).** W2 on the box: STALE-bench and CooperBench data copied into
  `/srv/e2/harness/tools/experiment/data`, Django checked out at `4b2b4bf` (`/srv/e2/django`), and the
  test env `/opt/e1-env/django` (Python 3.14, asgiref, sqlparse; Django's utils tests pass).
  `prepare_run.py` now gives W2/W3 agents that env, as W1 gets its per-repo env. `/srv/e2/finish.sh`
  grades W2 with it. Arm A and arm C `W2-k5-s00` runs were prepared in a scratch root and graded
  untouched (the grader ran, nothing landed), then removed. Left: a claude-harness W2 dry run
  (≤0.5M, after the account's reset). Task A (the scripted breaking change) is landed by hand, as in
  `LEAD.md` step 5.

## Dry runs today (build 302, held-out task `mochi-dry2`, arm C)

| Run | Agents | Tokens | Result |
|---|---|---|---|
| `e1-dry-C-W4-k2-s10-r1` | 2 + resolver | 0.27M | budget stop at 9 s (P3), all startup |
| `e1-dry-C-W4-k1-s10-r2` | 1 | 0.20M | claimed both, proved both, landed clean in 14.3 s, graded passed (2/2, statements unchanged, standard axioms) |

Total 0.47M. The basis week went 73% → 74%, inside the fleet's own drift. The agent read only its
workspace; no web, no other copies.
