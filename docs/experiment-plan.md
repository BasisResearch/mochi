# Experiment: does Mochi make parallel agent work cheaper or safer than git?

Kiran, 2026-12-05: "create stats on whether this technique is actually helpful or not … a realistic workload that requires parallelisation and will inevitably lead to conflicts … evaluate token usage."

My reading of the stakes: a custom version-control system costs agents something, in unfamiliar tools and extra instructions. Mochi's features have to save more than that. The features in question:

- landing never blocks;
- conflicts are recorded as data;
- changes are flagged as stale when something they read has changed.

## Terms

- **Mochi:** the verified version-control system in this repo.
- **mogi:** Mochi's git import/export tool.
- **The forge:** Mochi's typed query interface for agents (conflicts, flags, provenance).
- **The landing engine:** the proved code that adds a change to `main`.
- **Read set:** the files an agent opened while making its change.
- **Stale flag:** set when a file in the read set changed on `main` after the agent started.
- **Resolver:** an agent whose only job is to resolve conflicts.
- **Termling:** a Claude session in its own terminal on the Cove board.

## Prior work, and what we reuse

I searched the web and PLDB on 2026-12-05.

- **CooperBench** (January 2026) has 600 collaborative coding tasks across 12 libraries and 4 languages. It reports an average 30% drop in success when two agents work together instead of alone. *This is our main workload.*
- **"Passes Alone, Fails Together"** ([arXiv 2609.25396](https://arxiv.org/abs/2609.25396)) benchmarks semantic coordination between parallel agents. Of 417 Django pairs mined from history, only 1 showed interference; constructed tasks over 12 Django helpers showed interference in 97% of runs. *We reuse its constructed tasks as the semantic-conflict workload.* Its finding on mined pairs is also a warning: replayed history rarely produces real conflicts.
- **AgenticFlict** ([arXiv 2604.03551](https://arxiv.org/abs/2604.03551)) has more than 29,000 textual merge conflicts in AI-agent pull requests. *We draw realistic conflict cases from it.*
- **CodeCRDT** (October 2025) uses CRDT coordination, which removes character-level merge failures. It measured semantic conflict rates of 5–10%, rising to 80% on complex tasks. *This is the closest prior system.*
- **"When Are Parallel Subagents Effective for Coding?"** ([arXiv 2611.33893](https://arxiv.org/abs/2611.33893)) studies the same setting.
- **PLDB** turned up merge-resolution work (Dong et al. ASE'23, EditFusion ASE'25, Mori & Hu ASE'25, Sousa et al. OOPSLA'18) but no agent benchmarks.

Before the pilot, read all five papers. Adopt their task formats and graders wherever they fit; build our own only where none does.

## Hypotheses (committed before any run)

- **H1, total tokens:** Mochi uses fewer tokens than git for the same tasks. This counts every agent and the resolver, including input, output and cache traffic.
- **H2, silent faults:** Mochi lands fewer merges that are reported clean but are wrong. "Wrong" means the combined tests fail or a feature is missing.
- **H3, coordination cost:** agents spend fewer turns merging and rebasing. All features land sooner.
- **H4, tool tax:** the overhead of using Mochi on tasks with no conflicts. H1 counts as a win only if its saving exceeds this tax.

## Arms

Every arm gets the same model, prompts, tasks, number of agents and test command. Every arm also gets **the same resolver role**: one resolver agent that takes conflicts the other agents hand off. Only the version-control tools and instructions differ.

| Arm | Version control |
|---|---|
| A | git, one worktree per agent; agents rebase onto `main` and hand textual conflicts to the resolver |
| B | git with a merge queue that rebases and runs tests; failures go to the resolver |
| C | Mochi, one workspace per agent; landing never blocks, conflicts and stale flags go to the resolver |
| D | jj workspaces, whose conflicts are also first-class data |

Comparing C with D separates "conflicts as data", which jj also has, from Mochi's stale flags and proved merge.

## Workloads

1. **CooperBench tasks:** the main result for H1 and H3.
2. **Constructed semantic-conflict tasks** from "Passes Alone, Fails Together": the main result for H2. Each task's grader gives the ground truth for whether a stale flag was correct: a flag is correct if the pair interferes.
3. **Independent control tasks,** one per agent in separate modules: measures H4.

Each workload runs with 3, 5 and 8 agents. Each task set is repeated three times per arm, in random order.

Replayed history from Kiran's repos is an optional extra, not a main workload, because the Django result shows mined history rarely conflicts. It would need full-history imports from every machine (the laptop, the MBP, vibux). mogi's sweep so far imported only each repo's HEAD commit on the laptop, so it provides no history windows.

## Measurements

These are computed from transcripts and repositories, with no model calls.

- **Tokens:** per agent and per arm, from Claude transcripts, deduplicated by message id as in `coord/tracker.py`. Each turn is classified as implementing, merging/resolving, or VCS tool use by the commands it runs.
- **Outcomes:** features landed, final tests passing, and silent faults (per H2: tests fail or a feature is missing after a merge reported clean). Also conflicts met and resolved, and stale flags raised and how many were correct.
- **Time:** wall clock until every feature has landed, plus the number of human interventions.

## Analysis

Comparisons are paired within each task set: C−A, C−B and C−D, with bootstrap confidence intervals over task sets. Results are reported per workload, never pooled. The analysis script and thresholds are committed before the first run. Every run's transcripts and repository states are kept so results can be recomputed.

## Prerequisites (board task C13)

The `mochi` CLI today has `init`, `snapshot`, `log`, `show`, `merge`, `recover`, `search` and `forge`. Arm C also needs:

- a workspace per agent, checked out from a base;
- `mochi land`, which records the read set and reports flags;
- `mochi conflicts`, from the forge;
- a way to hand conflicts to the resolver.

All of it must run through the proved landing engine. Otherwise arm C would test a different system from the one we built.

Done on 2026-12-05 as `mochi checkout`, `mochi land` and `mochi conflicts`, with `snapshot --read` for read sets. The commands, the agent and resolver instructions, what is proved and the limits are in `docs/agent-workflow.md`.

## How to run it

The harness is Kiran's existing Cove orchestration: the cove-team spawn and wait loop, with one frame per run and one termling per agent. Agents are always interactive termlings, never `claude -p`. Tokens come from `coord/tracker.py`, extended to group tokens by run. Heavy runs go on the MBP.

The harness, task sets, schedule and preregistered analysis are in `tools/experiment/` (`README.md`, `PREREG.md`).

**Pilot first:** one CooperBench task set, 3 agents, arms A and C, two repetitions. The pilot sizes the full run, which costs roughly runs × agents × tokens per task.

## Workload 4, later: parallel autoformalization (Kiran, 2026-12-06)

Kiran: "could we pick like an autofoormalization task (like flt bench … maybe smaller) and see if mochi helps for that?" and "let's do the software ones first, but yeah proofs as well".

**Ordering:** workloads 1–3 (software) come first. This workload follows.

**Task:**
- Take a finished Lean blueprint project of about 100–300 lemmas with a known dependency graph.
- Replace every proof with `sorry` and keep the statements fixed.
- K agents fill in the proofs in parallel.
- A run passes when every `sorry` is closed, the statements are unchanged, only the standard axioms are used, and `lake build` succeeds.

**What it tests on top of workloads 1–3:**
- P1, pinned statements: does spec-weakening land in git but get caught in Mochi?
- P2, axiom conservation.
- P5, read sets at declaration level.
- P4, proof-irrelevant merge on lemmas that several agents race to prove.
- P6, obligations as a work queue.

**Prior work:**
- Anthropic's FLT formalization, Sept 2026.
- Choir (arXiv 2609.31903).
- AutoformBench (arXiv 2611.33165).
- FATE (arXiv 2511.02872).

**Prerequisites:**
- Board tasks C14 (P4–P6 through the proved landing engine) and C15 (a shared Lake build cache as derived data).
- A choice of source project, which Kiran will see before any run.
- A Claude-termling replication subset, because Qwen4-35B is weaker at Lean.
