# E1 results: git vs Mochi for parallel agents (pilot)

Written 2026-12-08. Data: `/home/evals/e1runs` on the box, graded by `tools/experiment/grade_run.py`,
metered by `tools/experiment/meter.py`. Protocol: `tools/experiment/PREREG.md` and its amendments.

## The result

On one small task set, both arms finished the work. With all fixes in place, the Mochi runs used
fewer tokens than the git runs: 1.41M per run on average (3 runs) against 1.81M (2 runs). Both arms
landed every feature. Without the IsEmail task defect, every one of those runs passed every feature.
No run in either arm had a silent fault.

This is not evidence of a difference. There are five comparable runs, on one task set, and the git
runs are pilot runs. The gap is about the size of the spread between runs in the same arm.

## The question

Do parallel coding agents get the same work done for fewer tokens, or with fewer silent faults, when
they share a Mochi repository instead of git?

## Setup

- **Task set** `W1-k3-s00`: CooperBench `samuelcolvin_dirty_equals_task`, task 43. Three agents, one
  feature each, all in the same files:
  - a1: feature 3, `IsEmail`
  - a2: feature 5, `IsPhoneNumber`
  - a3: feature 8, `IsRegex`
- **Agents:** three Claude Code sessions on `claude-opus-5-5`, plus one resolver session that only
  acts on handoff tickets. They ran interactively on the box as user `evals`, in auto mode.
- **Arm A (git):** each agent has a git worktree on its own branch. It commits, then runs
  `bin/land`, which rebases onto `main` and fast-forwards. On a conflict the agent resolves it itself
  or hands it to the resolver.
- **Arm C (Mochi):** each agent has a Mochi workspace with no git. `bin/land` records the change and
  lands it on `main`. The land report gives conflicts and stale flags, with the changed lines and
  both sides. `bin/refresh` moves the workspace onto the current `main`. `bin/conflicts`,
  `bin/fresh` and `bin/resolve` handle open conflicts. The agent resolves or hands off.
- **The same in both arms:** model, task text, resolver role, test env, hooks, and the grader. Only
  the version-control paragraph of the prompt and the `bin/` tools differ.
- **Grading:** a feature is *landed* if its agent's change reached `main` without an open conflict.
  It is *passed* if its hidden tests pass on the final `main`. A *silent fault* is a feature that
  landed clean and passes alone but fails on the final `main`.
- **Tokens:** every role's input, output, cache read and cache write, from the transcripts. The
  weighted count prices each class against Opus 5.5, so Haiku tokens count at 0.25 to 0.5.

## Every graded run

"Mochi build" is the Mochi on the box when the run ran.

| Run | Arm | Model | Mochi build | Raw tokens | Weighted | Landed | Passed | Handoffs | Conflicts |
|---|---|---|---|---|---|---|---|---|---|
| e1-pilot-A-W1-k3-s00-r0 | A git | Opus 5.5 | n/a | 2.05M | 2.05M | 3/3 | 2/3 | 0 | 2 |
| e1-pilot-C-W1-k3-s00-r0 | C Mochi | Opus 5.5 | before change 23 | 4.20M | 4.20M | 2/3 | 3/3 | 2 | 2 |
| e1-pilot-A-W1-k3-s00-r91 | A git | Haiku 4.5 | n/a | 0.78M | 0.38M | aborted | | | |
| e1-pilot-A-W1-k3-s00-r1 | A git | Haiku 4.5 | n/a | 7.44M | 3.67M | 1/3 | 1/3 | 1 | 2 |
| e1-pilot-C-W1-k3-s00-r2 | C Mochi | Opus 5.5 | 61 | 1.30M | 1.30M | 3/3 | 3/3 | 0 | 2 |
| e1-pilot-C-W1-k3-s00-r4 | C Mochi | Opus 5.5 | before 84 | 1.42M | 1.42M | 3/3 | 2/3 | 0 | 2 |
| e1-pilot-A-W1-k3-s00-r4 | A git | Opus 5.5 | n/a | 1.93M | 1.93M | 3/3 | 3/3 | 0 | 2 |
| e1-pilot-C-W1-k3-s00-r3 | C Mochi | Opus 5.5 | before 84 | 3.00M | 3.00M | 2/3 | 0/3 | 1 | 2 |
| e1-pilot-A-W1-k3-s00-r3 | A git | Opus 5.5 | n/a | 1.68M | 1.68M | 3/3 | 3/3 | 0 | 3 |
| e1-0589-C-W1-k3-s00-r0 | C Mochi | Opus 5.5 | 85 | 1.51M | 1.51M | 3/3 | 2/3 | 0 | 2 |

Notes on the table:

- **C-r0 passed 3/3 with 2/3 landed.** The resolver landed the third feature after a handoff.
- **A-r91** stopped before anything landed: Haiku sat at permission prompts. It is not graded.
- **A-r1** hit the budget's hard stop after a few minutes.
- **C-r3** ended with a conflicted `main`. See "What changed between runs" below.
- **Silent faults** were 0 in every run. No run had an intervention.
- **Not run:** `e1-0933-A-W1-k3-s00-r0`, the git half of the fresh comparison. Kiran cancelled it
  (board D8) once the budget counted the dry runs.
- **Not graded:** pilot C-r1 was never started. Three dry runs of the harness spent 3.76M tokens.
  They count in the budget, not in the results.

## With and without the IsEmail defect

Feature 3 (`IsEmail`) has a hidden test that the feature text does not support. The test requires
`user@domain.c` to be rejected, which needs a top-level domain of at least two letters. The feature
text asks only for "standard email format". An RFC-style regex accepts that address, so a correct
reading of the task fails its own test. This happened in both arms: A-r0, C-r3, C-r4 and e1-0589-C.
The task is not edited (PREREG note, 2026-12-08).

Opus runs only:

| Run | Arm | Landed, all 3 | Passed, all 3 | Landed, without IsEmail | Passed, without IsEmail |
|---|---|---|---|---|---|
| A-r0 | A | 3/3 | 2/3 | 2/2 | 2/2 |
| A-r3 | A | 3/3 | 3/3 | 2/2 | 2/2 |
| A-r4 | A | 3/3 | 3/3 | 2/2 | 2/2 |
| C-r0 | C | 2/3 | 3/3 | 1/2 | 2/2 |
| C-r2 | C | 3/3 | 3/3 | 2/2 | 2/2 |
| C-r3 | C | 2/3 | 0/3 | 1/2 | 0/2 |
| C-r4 | C | 3/3 | 2/3 | 2/2 | 2/2 |
| e1-0589-C | C | 3/3 | 2/3 | 2/2 | 2/2 |

Without IsEmail, every Opus run landed and passed 2/2 except C-r0 (old protocol) and C-r3 (the Mochi
bug).

## What changed between runs

The runs did not all have the same protocol. In order:

1. **First pair (A-r0, C-r0), 2026-12-07.** This was the original arm C paragraph, on a Mochi that
   lacked changes 23 and 24. Two of C-r0's flags could never be resolved, so it needed 2 handoffs
   and 4.20M tokens.
2. **Amendment 2026-12-07.** Arm C got `bin/refresh` and a corrected paragraph. Mochi moved to
   change 34, which has fixes 23 and 24. In both arms the test env was prebuilt and git had an
   identity.
3. **Haiku attempts (A-r91, A-r1), 2026-12-08.** Haiku has no auto mode, so these ran with explicit
   allow rules (amendment 2026-12-08). Haiku used tokens fast, and the budget's hard stop ended A-r1.
4. **Back to Opus (C-r2, then C-r3, C-r4, A-r3, A-r4).** These ran on Mochi build 61 or later,
   before change 84. budget_watch checked every 5 s. Agents started one at a time.
5. **The C-r3 lost-edit bug.** a2's and a3's fixes resolved conflicts at the same time. a2's
   resolution landed clean but dropped a3's `IsRegex`, with no flag. a3's landing then left `main`
   conflicted, with nothing listed in `bin/conflicts`, and `bin/fresh` refused. The documented steps
   could not repair it, and the resolver stopped with a question. That would have been an
   intervention, so the question was not answered.
6. **Change 84, deployed in build 85.** No drop is silent any more: a dropped edit is listed with
   its lines until a change that saw it resolves it. A land or refresh that would settle a base
   conflict without naming it is refused. A conflicted tree lists its files, and `bin/fresh` works
   on it.
7. **Amendment 2026-12-08 (evening), Kiran's decision D1.** All runs before it are the pilot. The
   comparison restarted on build 85 and produced one run, e1-0589-C. It had 2 flagged conflicts,
   and the agents resolved both themselves. Nothing was dropped and `main` ended clean.

## What the data shows

- **Both arms work on this task set.** With all fixes, Opus agents land all three features in either
  arm, without handoffs and without silent faults.
- **Mochi's tool problems showed up and were fixed.** The pilot found three: flags that could never
  be resolved (C-r0), a misleading prompt paragraph, and a resolve that silently dropped another
  agent's edit (C-r3). Changes 23, 24 and 84 fix them. C-r3 is the only run in either arm that
  ended with a broken `main`.
- **Tokens.** The like-for-like runs are A-r3 and A-r4 (1.68M, 1.93M) against C-r2, C-r4 and
  e1-0589-C (1.30M, 1.42M, 1.51M). That is a mean of 1.81M against 1.41M, about 22% fewer for Mochi.
  Only e1-0589-C ran on build 85.

## What it does not show

- **No difference is established.** The comparison has 2 git runs and 3 Mochi runs. Within an arm,
  runs differ by up to 0.25M. No test was run, and with n this small none would mean much.
- **One task set.** The three features touch the same files of one small Python library. One task
  can dominate, as IsEmail did. Other repositories, more agents, and harder conflicts may change the
  picture either way.
- **The git runs are pilot runs.** The fresh comparison has one Mochi run and no git run. The pilot
  runs used builds that differ from the current one.
- **Silent faults.** H2, the claim that Mochi avoids silent faults, needs runs where git silently
  breaks something. There were none here, in either arm.
- **Haiku.** The two Haiku runs were cut short and say nothing about the arms.

## What a real comparison needs

- **More task sets.** Use at least 5 task sets so no task is more than a fifth of the result. The
  preregistered cell `W1-k3` has 10. Each set needs its test env built on the box first. Only
  dirty-equals has one now. Building costs time, not tokens.
- **Repetitions.** PREREG fixes 3 per task set and arm.
- **One fixed version.** Every run uses the same Mochi build and the same prompt. The arm C paragraph
  still says `land` "never blocks", which change 84 made untrue on a conflicted base. Settle that
  first (board D4).
- **Cost.** A three-agent Opus pair cost 3.2M to 3.5M tokens here. 1M tokens is about 1.76% of
  Kiran's weekly maximum. The other task sets use bigger repositories, so expect 1 to 2 times that.

| Scope | Runs | Tokens | Share of a week |
|---|---|---|---|
| 5 task sets, 1 pair each | 10 | 16M to 35M | 28% to 62% |
| 10 task sets (`W1-k3`), 1 pair each | 20 | 32M to 70M | 56% to 123% |
| 10 task sets, 3 pairs each (PREREG for this cell) | 60 | 100M to 210M | 2 to 4 weeks |

The full preregistered grid (1,080 runs over four arms, three workloads and three agent counts) is
far beyond any of these.

## Budget

Kiran's cap for E1 was 40% of the weekly maximum (22.67M first-pair-equivalent tokens). The final
count is 24.89M weighted (29.07M raw), or 43.93%. That covers every run that spent tokens, dry runs
included. The dry runs added 3.76M after the cap had been checked without them. That is why the
count is over the cap and why the git comparison run was cancelled.

## Run log: opencode runs

Dated notes on how the opencode runs were carried out. Times are the box's (CET).

- **2026-12-19, interpretation of PREREG: the per-agent timeout.** PREREG says "the per-agent timeout (45 minutes)"
  and no more. LEAD.md had read it as 45 minutes without activity. The lead's reading, given while the first opencode
  pilot run (`e1-pilot-A-W1-k3-s00-r10`) was in progress and before any of its developers had landed: 45 minutes of
  wall-clock from the moment an agent is spawned, whether or not it is still working.
- **2026-12-19, interpretation of PREREG: the resolver.** PREREG does not mention the resolver's timeout. The lead's
  reading, given during the same run: its 45 minutes also run from its own spawn, in every arm, and the time it waits
  for tickets counts. It is spawned first, so it is stopped shortly before the last developer, and a ticket filed after
  that stays open.
- **2026-12-19, sensitivity analysis.** For each agent, `oc_limit.py` records its total time and whether it was still
  making progress when it was stopped: in the middle of a turn, with a step completed in the last 10 minutes. The
  10 minutes were chosen before any agent had completed a step. This shows how many agents the looser reading would have let
  continue. It cannot show what they would have achieved.
- **2026-12-19, `e1-pilot-A-W1-k3-s00-r10` excluded: the harness failed.** The agents' terminals ran through SSH
  from a laptop, which went to sleep at 01:05:31. Their sessions dropped between 01:11:36 and 01:12:04, about two
  minutes before the limit. None of the three had landed: a2 was running its final checks, and a1 and a3 had not
  edited a file. PREREG has a run repeated once when the harness failed; its examples are prepare and grade errors,
  and this reads a lost connection as the same kind of failure. The repeat is `e1-pilot-A-W1-k3-s00-r11`.
- **2026-12-19, opencode runs are driven on the box.** `oc_drive.py` starts the agents there, passes tickets to the
  resolver, sends LEAD.md's one reminder, applies the limit and grades. No laptop has to stay awake.
- **2026-12-19, opencode pilot pair, Qwen4-35B-A3B on the box's CPU, 45-minute limit.** Never confirmatory.

  | Run | Arm | Landed | Passed | Without IsEmail, landed | Stopped at the limit | Tokens |
  |---|---|---|---|---|---|---|
  | `e1-pilot-A-W1-k3-s00-r11` | A (git) | 1/3 | 0/3 | 0/2 | 2/3 | 707,555 |
  | `e1-pilot-C-W1-k3-s00-r10` | C (Mochi) | 0/3 | 0/3 | 0/2 | 3/3 | 359,594 |

  The pair says nothing about git against Mochi: no run had a conflict, a ticket or a stale flag, because only one
  developer landed. That one (arm A's `IsEmail`, after 33 minutes) failed only on the known defect, `user@domain.c`.
  The five that were stopped had not edited a file. Each was in the middle of a long stretch of reasoning. With three
  developers sharing the model, each got 4 to 5 tokens a second.
- **2026-12-19, sensitivity analysis for that pair (the looser reading of the limit).** By the rule fixed beforehand (a
  step completed in the last 10 minutes), 2 of the 5 stopped developers were still making progress (a3 in both arms). The
  rule misses an agent in one long thought: the other 3 had not completed a step for 29 to 32 minutes, but each had
  written 23,000 to 28,000 characters of unfinished reasoning. Counting those, all 5 would have been let continue.
