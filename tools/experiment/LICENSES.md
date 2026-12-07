# Licences of the experiment's task sources

Checked 2026-12-05. `fetch.sh` clones both sources at the commits below into
`data/`, which is gitignored. Nothing from them is committed here; `tasksets.json`
holds only identifiers (repo, task id, feature numbers, instance ids).

| Source | Commit | Licence | Evidence |
|---|---|---|---|
| CooperBench, [github.com/cooperbench/CooperBench](https://github.com/cooperbench/CooperBench) (benchmark harness and its `dataset/` tree: 30 tasks, 199 features, 652 pairs) | `63b9d44d9f39a02fccf5bf0052db48a917a011fd` | MIT | `pyproject.toml` (`license = {text = "MIT"}`), README badge and "License" section, `dataset/README.md` front matter (`license: mit`). The repo has no LICENSE file. |
| CooperBench task images, `akhatua/cooperbench-<repo>:task<id>` on Docker Hub | (pulled at grading time) | as above; each image also contains the upstream library under its own licence | `dataset/README.md` |
| STALE-bench, [github.com/illinoisdata/STALE-bench](https://github.com/illinoisdata/STALE-bench), the artefact of "Passes Alone, Fails Together" ([arXiv 2609.25396](https://arxiv.org/abs/2609.25396)) | `f7bc831e4eff08b9652acd893553824636ae3985` | **none stated** | No LICENSE file, no licence in the README. The paper is CC BY 4.0 (arXiv), which covers the paper, not the repo. Without a licence the data is all rights reserved, so we use it in place (fetched, not redistributed) and cite it. **Ask the authors for a licence before publishing anything that includes their instances.** |
| Django (the STALE tasks' code base), [github.com/django/django](https://github.com/django/django) | the anchors' `base_commit`s | BSD-3-Clause | Django's LICENSE |

## What each source supplies, and what we construct

- **CooperBench** supplies workload W1 completely: feature descriptions
  (`feature.md`), hidden tests (`tests.patch`), gold patches, the resolved
  oracle (`combined.patch`), the test runner (`run_tests.sh`) and Docker images.
  Its `team3_250` subset gives 3-agent sets. For 5 and 8 agents we sample
  feature sets the same way (`tasks.py`, seed 42) from tasks with enough features.
- **STALE-bench** supplies, for W2, the 36 real-derived instances (12 Django
  helpers × 3 mechanisms): the helper, its module, the mechanism, the consumer
  task's prompt (task B), the oracle test and the anchor pair (whose
  `base_commit` is the Django base). It does **not** release the script that
  makes task A's breaking change (`pdbench/synth/realstale_batch.py` is cited
  in its README but absent from the repo). We reconstruct the three mechanisms
  from the merge errors recorded in `results/realstale_batch_runs.jsonl`
  (`stale_scripts.py`):
  - `rename`: the helper becomes `<name>_v2`; the old name no longer imports.
  - `signature`: the helper gains a required keyword-only argument `strict`.
  - `rettype`: the helper returns a `_CoordTok` object wrapping its old result.
- **W3 (independent controls)** is ours. CooperBench features all overlap
  within a task (no task has two file-disjoint features), and STALE's 23
  control pairs span 13 base commits, so neither yields 3, 5 or 8 independent
  tasks at one base. W3 reuses W2's consumer tasks with no breaking change, each
  written into its own new module (`django/utils/e1_<helper>.py`), with the
  oracle test's import adjusted to that module.
