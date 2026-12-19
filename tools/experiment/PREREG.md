# E1 preregistration

Committed 2026-12-05, before any run. The design is `docs/experiment-plan.md`;
this file fixes what the plan leaves open, and `analysis/analyze.py` implements
it. Changing anything here after the first confirmatory run must be a dated
commit that says what changed and why, and the report must list it.

## Design

- **Arms:** A (git, agents rebase), B (git merge queue), C (Mochi), D (jj).
  Same model, prompts, tasks, agent count, resolver role and test command; only
  the version-control paragraph of the prompts and `bin/land` differ
  (`prepare_run.py`).
- **Workloads** (`tasks.py`, seed 42): W1 CooperBench, W2 STALE real-derived
  (12 Django helpers × 3 mechanisms, task A scripted), W3 independent controls.
  See `LICENSES.md` for what each source supplies and what we construct.
- **Cells:** each workload × k ∈ {3, 5, 8}, 10 task sets per cell, so 30 task
  sets per workload.
- **Repetitions:** 3 per (task set, arm). That is 1,080 runs in total, in the
  random order of `schedule.json` (seed 20261205).
- **Pilot** (never confirmatory): W1-k3-s00, arms A and C, 2 repetitions. It may
  change only two things, by a dated commit before the first confirmatory run:
  the number of task sets per cell and the per-agent timeout (45 minutes).

## Measures (per run; no model calls)

- **Tokens** (H1, H4): every role's input, output, cache-creation and cache-read
  tokens, summed. Source: `coord/tracker.py runs`, deduplicated per message id
  (the maximum of each field), attributed by the run folder name.
- **Silent-fault rate** (H2): silent faults ÷ k. A task is a silent fault if it
  landed with no conflict reported, its tests pass on its own landed commit, and
  they fail on the final `main` (`grade_run.py`). The grader is CooperBench's
  for W1 and the STALE oracle plus Django's module tests for W2 and W3.
- **Merge turns** (H3): assistant messages in the `merge` category. A message is
  `merge` if it is the resolver's, or it runs `git|jj rebase|merge|cherry-pick|mergetool`,
  `mochi conflicts`, or a command containing conflict markers or the word
  `resolve`. It is `vcs` if it runs `../bin/land`, `../bin/handoff`, or a
  `git|mochi|jj` status, log, diff, show, commit, add, snapshot, describe,
  fetch, branch, checkout or switch. Otherwise it is `implement`.
- **Secondary, reported but not tested:**
  - all features landed (yes/no)
  - wall time from the first spawn to the last land, over runs where all landed
  - conflicts, handoffs and human interventions
  - for arm C on W2, stale flags against ground truth: a flag on a task is
    correct if its tests pass on its own commit and fail on the final `main`

## Analysis

1. Per task set and arm, average each measure over the repetitions.
2. Per task set, form the paired difference C − X for X ∈ {A, B, D}. For
   tokens, use the log ratio log(C/X).
3. Take the mean over task sets, with a 95% percentile bootstrap CI over task
   sets (10,000 resamples, seed 20261205). The two-sided bootstrap p is
   2 · min(P(d ≤ 0), P(d ≥ 0)).
4. Apply Holm–Bonferroni across the three contrasts of each hypothesis, at α = 0.05.
5. Report per workload, never pooled across workloads. The test pools a
   workload's 30 task sets across k; the per-k breakdown is descriptive.

## Decision rules

| Hypothesis | Workload | Supported against X if |
|---|---|---|
| H1, total tokens | W1 | Holm p < 0.05 and the CI of log(C/X) lies below 0 |
| H2, silent faults | W2 | Holm p < 0.05 and the CI of the rate difference lies below 0 |
| H3, merge turns | W1 | Holm p < 0.05 and the CI of the difference lies below 0 |
| H4, tool tax | W3 | an estimate, not a test: the ratio C/X with its CI |

H1 counts as a **win against X only if its saving exceeds the tool tax**: with
saving = 1 − ratio_W1(C/X) and tax = ratio_W3(C/X) − 1, the 2.5th percentile of
(saving − tax) over independent bootstraps of W1 and W3 must be above 0.

## Exclusions

- A run with a human intervention, or one where the harness failed (prepare or
  grade error, not an agent's failure), is run once more.
- If it fails again, that task set is dropped from its workload for every arm,
  which keeps the comparison paired.
- Timeouts and agents that never land are outcomes, not exclusions: their
  features count as not landed.
- Every run's directory (repository, events, outcome) and transcripts are kept,
  so all numbers can be recomputed.

## Known limits, stated before the data

- W2's task A is our reconstruction of an unreleased script (`stale_scripts.py`,
  from the paper's recorded errors). W2 and W3 run at one Django base
  (`4b2b4bf`, the newest of the 12 anchors), not at each helper's own anchor.
- W3 is our construction, since neither benchmark has independent tasks at 3,
  5 or 8 agents.
- STALE-bench has no licence (`LICENSES.md`); its instances are used in place
  and not redistributed.
- Arm C waits on board task C13 (`mochi land`, `mochi conflicts`, workspaces).
  `bin/land` for arm C assumes `mochi land --json` reports
  `{change, conflicts, flags}`; if C13 lands a different interface, adapting it
  is the one change to the harness allowed before the first arm-C run.

## Amendments

### 2026-12-07: arm C's paragraph and `bin/refresh` (approved by Kiran)

Made after the pilot's first pair (`e1-pilot-A-W1-k3-s00-r0`, `e1-pilot-C-W1-k3-s00-r0`), which ran
under the original protocol, and before its second pair and any confirmatory run. They go beyond the
two things the Design section lets the pilot change; Kiran approved them. Analysis: `docs/e1-agent-ux.md`.

1. **Arm C gets `bin/refresh`** (`runtools.py refresh` → `mochi refresh <ws> --json`): it moves the
   workspace onto the current `main` and keeps its edits. Why: after a stale-only flag, an agent
   otherwise needs a fresh workspace and its checks to pick up `main`; refresh is one call. It is the
   only new tool.
2. **Arm C's version-control paragraph is corrected** (`prepare_run.py` `VCS["C"]`, agent-ux's draft
   plus one sentence on `bin/refresh`). Why: the old text said `bin/land` "moves this workspace onto
   the new `main`"; it does not: only the base moves, and the files stay the agent's. The new text
   says so, and that the land report carries the changed lines and both sides of each conflict, so
   the agent need not re-read whole files. It drops the pointer to `.mochi/conflicts/`, which the
   report's sides replace.

Recorded with them (not protocol changes, or the same in every arm):

- **Mochi on the box** is head through change 34. It has two fixes the first pair lacked:
  change 23 (a stale flag whose files a resolution re-created could never be resolved, so the
  first pair's L5 and L7 stayed open; replaying that store with the new binary resolves both by
  change 9) and change 24 (`changed` and `sides` in the land report).
- **The model:** the first pair ran the profile's default, `claude-opus-5-5`. The pilot's second pair
  and the full run use `claude-haiku-4-5-20251001` in every arm (`prepare_run.py --model`, recorded in
  run.json), with a small replication on the current model.
- **Hooks:** agent-ux's guidance hooks (`docs/agent-skill.md`) are not approved, so neither arm has them.
  Both arms keep only the harness's own hooks, identical but for the arm letter: the VCS guard
  (PreToolUse) and the measurement hooks (SessionStart and Stop log events, the status line records
  usage), none of which adds anything to the agent's context.
- **Every arm, since the first pair:** the task's test env is prebuilt outside the workspaces
  (`/opt/e1-env/<repo>`, on PATH) with `TZ=UTC` as in CooperBench's grading images, and the eval user
  has a neutral git identity (in the first pair arm A's agents had to work one out).
- **Budget:** measured tokens, at most 8.5M for 15% of the weekly maximum (`meter.py`).

### 2026-12-08: permissions without auto mode, for the Haiku runs (approved by Kiran)

**What changed.** Runs on `claude-haiku-4-5-20251001` launch with `--permission-mode default` and a
per-run settings file, `<run>/prompts/settings.json` (`prepare_run.py --permissions allow`). It holds
the arm's settings, unchanged, plus these permissions:
- `allow`: `Bash`, `Read` and `Edit` under the run directory, and `Read` of the task's test env.
- `additionalDirectories`: the run directory.
- `denyInsteadOfPrompting`: a call no rule allows is denied, never left waiting at a prompt.

It is identical in both arms. The deny rules and the guard and measurement hooks are unchanged.

**Why.** Claude Code does not run Haiku 4.5 in auto mode. The first attempt at the second pair
(`e1-pilot-A-W1-k3-s00-r1`, 2026-12-08) ran its sessions in `default` mode. a1 and the resolver sat
at permission prompts, and answering one would be an intervention, so it was stopped before
anything landed. That attempt is kept as `e1-pilot-A-W1-k3-s00-r91`; its tokens count against the
budget. A detached a1 session also ran unattended from 04:03 to 05:03 before it was found and killed.

**What it means for the comparison.** The pilot's first pair (Opus 5.5) ran in auto mode, whose
classifier could block an action. The Haiku runs have no classifier: what is not allowed is
denied outright. The first pair therefore differs from the Haiku runs in model and in permissions.
Within a pair the two arms are the same.

**Budget.** Measured tokens are now price-weighted: each token class (input, output, cache write,
cache read) counts at its published price on the run's model over its price on `claude-opus-5-5`,
the model the 8.5M cap was calibrated on (`meter.py` `PRICES`). Ratios for Haiku 4.5: 0.25 for
input, output and cache write, 0.5 for cache read (platform.claude.com/docs/en/about-claude/pricing,
2026-12-07).

### 2026-12-08 (evening): Mochi change 84 in arm C; the runs so far are the pilot (approved by Kiran, D1 option a)

**What changed in arm C.** Mochi change 84 ("No silent drops", deployed in build 85 on the box)
alters the tools arm C's agents use. Arm A is unchanged.
- A plain land on a conflicted base is refused. A land or refresh that would settle a conflict in
  its base without naming it is refused, so a later landing can no longer quietly overwrite an open
  conflict.
- Dropped items are listed. An edit to a file that a landing removed or re-created without seeing
  it is listed as dropped, with its lines, in the land report and in `bin/conflicts`. It stays listed
  until a change that saw it removes the file or resolves F<inode> (`no_silent_drop`, proved).
- New refresh rules. A conflicted tree lists its files (`treeConflicts_nil`), and `workspace new`
  (`bin/fresh`) works on a conflicted tree (`lenientTree`). Refresh is refused where it would settle a
  base conflict unnamed.

**Why.** In pilot run `e1-pilot-C-W1-k3-s00-r3`, a2 and a3 resolved their conflicts at the same time.
a2's resolution (change 10) landed clean but dropped a3's `IsRegex`, with no flag. a3's landing then
left `main`'s tree conflicted (change 12) with no item in `bin/conflicts` and `bin/fresh` refusing,
so the documented steps could not repair it. The resolver stopped with a question, which was not
answered. That run is kept as a pilot run affected by the bug.

**The runs so far are the pilot.** Every run before this amendment is a pilot run and none is
confirmatory: `e1-pilot-{A,C}-W1-k3-s00-r*`, including the Haiku attempts (r91, r1), C-r2 to C-r4
and A-r3/A-r4. The comparison starts fresh on the fixed version, with the first runs of the
preregistered schedule on this task set, in schedule order: `e1-0589-C-W1-k3-s00-r0`, then
`e1-0933-A-W1-k3-s00-r0`. Both run on `claude-opus-5-5` in auto mode with `budget_watch.py`, within
Kiran's cap of 40% of the weekly maximum (22.67M first-pair-equivalent tokens over all runs).

**Not changed.** The arm C paragraph of the prompt is the 2026-12-07 one. It still says `mochi land`
"never blocks", which change 84 makes untrue for a conflicted base. The tools' refusal messages say
what to do. Rewording the paragraph is a separate decision (board D4 covers the arm C skill).

### 2026-12-08: a known task defect in W1-k3-s00 (recorded with Kiran; the task is not edited)

CooperBench `samuelcolvin_dirty_equals_task` task 43, feature 3 (`IsEmail`, agent a1 in W1-k3-s00
and also in W1-k8-s03) has a hidden test that the feature description does not support.
`feature3/tests.patch` lists `user@domain.c` among the addresses `IsEmail()` must reject, which
requires a top-level domain of at least two letters. `feature.md` asks only for "standard email
format". An RFC-style regex accepts `user@domain.c`, so a correct-by-the-description a1 fails its
own (solo) test.

It happened in both arms: pilot A-r0, C-r3 and C-r4, and the comparison's `e1-0589-C-W1-k3-s00-r0`.
The task stays as CooperBench published it. Every report on a task set containing this feature
gives results both with it and without it (landed and passing over the other features), and
says which runs it affected.

### 2026-12-09: W4 (E2, PFR) arm C refreshes before the facts gate (approved by Kiran, board D10)

In workload W4, arm C's `bin/land` first runs `mochi refresh` on the workspace (when Mochi allows it),
then `leanfacts write` for main and the workspace, then `mochi land`. Arm A's `bin/land` rebases onto
main before it fast-forwards, so both arms land from an up-to-date base. Without the refresh, a
landing merged from a stale workspace shows false `theorems_lost` and `new_axioms` gate flags (the
facts describe the workspace before the merge); a `pinned_changed` flag is right either way. When
the refresh is refused (the edits conflict with main), the landing goes ahead from the stale base
and its gate verdict is approximate. Each arm C landing logs `w4_land_timing`: lock wait, refresh,
`leanfacts` on main and on the workspace, and `mochi land`, so the statement check's cost is reported
apart from the rest (`outcome.json` `land_timings`). Also recorded with Kiran (D10): PFR's proofs
are public, so the models may have seen them; every W4 task and outcome carries that note.

### 2026-12-09: arm C's statement check on W4 from statement fingerprints and a harness-owned build (approved by Kiran)

**What changed (arm C, W4 only).** Before, `bin/land` ran `leanfacts write-all` (elaborating main's
and the workspace's changed modules) and then `mochi land`, whose gate compared elaborated facts.
Now `bin/land` first builds the workspace's files itself (`runtools.w4_build`, in `RUN/hbuild/<ws>`, a
copy of the harness's build of main, so Lake rebuilds only what the input hashes say changed). Then
`mochi land` runs the statement check (`MOCHI_LEANFACTS`). `leanfacts statements WS BUILT` compares
the pinned statements' fingerprints (type, and every definition they can unfold), read from that
build's `.olean` files, with main's. It computes the workspace's P1-P3 facts from the same files, with
no elaboration. When it cannot say (a failed or stale build, main's nodes out of date, a different
environment), `leanfacts write-all` runs as before. After a clean landing the workspace's nodes and
facts become main's (`leanfacts promote`); after any other landing the harness rebuilds main
(`hbuild/main`, `leanfacts nodes-main`). Prep builds main once (`prepare_run.w4_harness_build`).

**Why.** Speed: the statement check on a one-lemma PFR landing goes from 109-148 s (the deployed
`leanfacts`, two calls) to 4-5 ms for the fingerprint comparison, 1.3 s with Lake's freshness
check, and 5.6 s with P2/P3. The check is also stronger: a pinned statement whose text is unchanged
but which uses a definition made weaker is now flagged (the elaborated type hashes alone missed it).
The agent's own `.olean` files are never read: an agent could hand in a stale or doctored one. The
check reads only `.olean` files the harness built from the workspace's sources.

**What it does not change.** The agents' prompts, tools and paragraph are unchanged. The prompt
still says landing "elaborates the Lean files you changed (a minute or two)", which now overstates
the time. Arm A, the gate's semantics (P1-P3, flag, never block) and the grader are unchanged. Every
fingerprint flag is also a change of meaning, and every landing the elaborated gate flags is still
flagged (`withFp_flagged`).

**Measured separately.** The statement check's own time is logged per landing (`statement_check`,
with how: `fingerprints` or `elaborated`, and ms), apart from the harness build (`w4_build`) and the
maintenance of main's nodes (`w4_promote`, `w4_main`). Reports give landing times with and without
it. Runs before this amendment used the old path. Runs after it use the new path, deployed between
runs, never during one (the deployed `leanfacts` and `mochi` change together, and the run's
`run.json` records the binaries).

**Not isolation.** The harness build runs as the agents' user (`evals`), as the whole run does. It
keeps the agent's build out of the check, but it does not stop an agent that deliberately writes
into `RUN/hbuild`. Agents never use that directory, and the VCS guard does not watch it. A separate
user for the harness's land path is the fix, if that is wanted.

### 2026-12-10: E2's confirmatory design on held-out tasks (proposed by e2-pfr; takes effect only when Kiran approves board D15)

**Why.** The E2 pilot (PFR, `pfr-hard3`) cannot support a claim. PFR's proofs are public and may be
remembered by the model. On the box, `evals` could also read them, and it had web access. There were
too few agents for the queue to matter, and arm A was cut off by its cap. Details: `docs/e2-plan.md`.

**Tasks.** Workload W4 uses held-out tasks made from Mochi's own `spec/` (written after the model's
training cutoff), trimmed to the import closure, with 6 obligations each:
`mochi-recover`, `mochi-boot`, `mochi-linesorder` (`task.py build --project mochi`; built and
checked in `/srv/e2/tasks`). The non-Lean task set is E1's `W2-k5-s00` (STALE-bench, published after
the cutoff). E1's W1 (CooperBench, public gold patches) is not used for E2. k = 4 for W4 and 5 for W2,
plus the resolver in each.

**Isolation (all arms).** No WebFetch or WebSearch, no MCP servers, an egress allowlist for `evals`,
and no copy of a held-out source readable by `evals`. Done and checked before the first confirmatory run.

**Arms.** A (git) and C (Mochi), with the binaries frozen in `/opt/e2-env-1210`: mochi/mogi build
302, leanfacts from change 298 on Lean v4.34.0. They are not changed during the study.

**Runs.** 2 pairs per task set (8 pairs, 16 runs), in two stages of one pair per task set. Within a
pair the arm order is random (seed 20261210).

**Caps.** 7M weighted tokens and 75 minutes per run. Reaching a cap is an outcome.

**Measures.** Primary: weighted tokens per run. Secondary, reported: obligations closed or features
passing, wall time, conflicts, stale flags, handoffs, landing times (per part), silent faults
(statements changed for W4; passes alone, fails together for W2).

**Analysis.** One log(C/A) per pair. The mean has a 95% t CI, and the Wilcoxon signed-rank test is
two-sided. A token difference is claimed only if both give p < 0.05. Pairs where both runs hit the
cap are ties. With 8 pairs this detects a difference of about 25% or more (80% power at an SD of the
log ratio ≤ 0.25). Fewer than 6 pairs cannot support a claim. Secondary measures get paired
differences with CIs and are not tested. Results are reported per task set and pooled, Lean and
non-Lean apart as well as together.

**Not changed.** Graders, prompts (apart from the task text from `task.json`'s `about`/`build_hint`
for held-out projects), bin tools, resolver role.

### 2026-12-10: E2-iso, the eval agents' reach (E1 and E2; applied 2026-12-10 13:38 CET, the lead's decision)

**What changed, for every arm of E1 and E2.** The agents can no longer use the web tools or any MCP server. That
includes the claude.ai connectors (Kiran's Gmail, Drive, Calendar, Docs, Nextcloud), which were connected in
every earlier run. The agents' uid can reach only DNS and Anthropic's addresses. Every copy of a held-out source,
proof or oracle on the box is unreadable to it, and so is every finished run. W2/W3 oracles are no longer in
`run.json`. Details: `e2iso/README.md`.

**Why.** Before this change the agents could read PFR's proofs, every copy of Mochi's sources (including the
forge's), STALE-bench's oracles and CooperBench's hidden tests. Earlier runs' solutions and the W2 oracle in
`../run.json` were also readable, and the agents could reach any host. The E2 pilot's transcripts and the dry
runs show no such access, but nothing stopped it.

**Effect on recorded results.** E1's results (`docs/e1-results.md`) and the E2 pilot ran before the change. Their
reports keep their numbers and are marked as run before E2-iso. Every run from now on runs under it, in both arms.

**Also covered, same day (E2-iso-transcripts).** When a run finishes, its transcripts and the agents' scratch
files go to a root-only archive (`finish_run.sh`, the one finish for E1 and E2), so a later run's agents cannot
read an earlier run's proofs there. E1's harness copy has the same oracle sealing, grader and meter as E2's.

### 2026-12-18: the opencode runs are isolated too (approved by the lead; implements the 2026-12-10 amendment)

**What changed, the same in every arm.** The 2026-12-10 amendment ("E2-iso") requires every later run of E1 to be
isolated, but it was built for the Claude harness's user only. The opencode harness still started its agents as root,
with open network access. No opencode run had been made. From now on its agents run as their own user, `e1oc`
(`e1oc/box.sh`: the user, its rules, the checks and the rollback):

- **Network:** the local model server only. Every other address is refused, loopback included.
- **Files:** no access to the forge's stores, the benchmark data with the hidden tests and oracles, or the other
  evaluation users' files. Finished runs are locked (`finish_oc.sh`). An agent's home, caches and temporary files are
  inside its run, so nothing carries over to a later run.
- **Tools:** opencode's web tools are denied. The agents have no password, no sudo and no Docker.
- **The task's test env** is on PATH with `TZ=UTC` and no cache files, as the Claude harness has had since 2026-12-07.
- **Load:** the agents run in the box's low-priority slice, so production comes first.

**Grading.** W1's tests run in Docker, which the agents' user must not have. So root starts W1's grader, after the
agents are stopped. It runs every git, `mochi` and `mogi` command on the run's repositories as `e1oc`, because git
obeys configuration it finds in a repository. W2's and W3's tests run as `e1oc`. What is graded, and how, is unchanged.

**Tokens** are read from each role's session database (`oc_tokens.py`), with the same four classes and categories.

**One version.** Every run uses the binaries of Mochi build 1869, frozen in `/opt/e1oc`.

**Not changed.** The prompts, task sets, schedule, arms' tools, measures, analysis and decision rules.

### 2026-12-18: the git arms' repository ends at the base commit (approved by the lead; Kiran can veto it before the full run, board E1-D-git-history)

**What changed (arms A, B and D).** `repo.git` was a full clone of the upstream repository with `main` set back to the
task's base commit. It still held upstream's later commits, on no branch, and upstream's other branches (for
dirty-equals, the built documentation in `docs-site`). It now holds only `main` and its history up to the base.
`prepare_run.py` checks this for every run and refuses to prepare one that holds anything more.

**Why.** Upstream later added features that some tasks ask for: W1-k8-s03 assigns `IsIP` and `IsHash`, and upstream
added both after the base. An agent in a git arm could have read the real solution, which arm C's agents cannot.

**Effect on earlier runs.** The pilot task set, W1-k3-s00, was not affected: none of its three features is in any
upstream commit. The other repositories were not checked for such commits; the change removes them everywhere.

**Not changed.** Arm C, which starts from the base tree and has no history, and the prompts, tasks, graders, measures,
analysis and decision rules. The git arms still have the history up to the base, which arm C does not.
