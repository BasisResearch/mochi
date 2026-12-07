# C13 spec for the Hetzner experiment (Kiran, 2026-12-06)

Verbatim from Kiran, with the repeated lines merged:

> Context: the Mochi experiment (docs/experiment-plan.md, board E1) will run on a dedicated Hetzner box (AX102: Ryzen 7950X3D, 16c/32t, 125 GB RAM, no GPU, Ubuntu 26.04 x86_64, root@$MOCHI_HOST). Agents there are local Qwen models in an open-source coding harness, not Claude termlings, so we can run the full grid for a month. Some Claude termlings will replicate the pilot to check the results carry over.
>
> What I need from you (C13, done_when unchanged: arm C runs end to end through the proved landing engine):
>
> 1. Linux build: `mochi` builds and runs on bare-metal Ubuntu 26.04 x86_64 from a clean checkout (lake build), with the crash/store layer on ext4. Write the exact build steps in docs/ so I can script them.
> 2. Agent CLI, all non-interactive, all with --json output and stable exit codes:
>    - `mochi workspace new <name> --base <change>` / `mochi workspace rm`
>    - `mochi land` (records the read set, never blocks, reports conflicts + stale flags)
>    - `mochi conflicts` (from the forge)
>    - `mochi resolve <conflict> ...` so a resolver agent can hand back a fix
> 3. Read sets without trusting the agent: record the files opened in the workspace, not what the agent claims it read. Say how it's captured.
> 4. Event log: an append-only JSONL file per repo (land, conflict, flag, resolve, with timestamps and workspace ids) so metrics need no model calls.
> 5. mogi export of the final `main` to a git tree, so the same test command grades every arm.
> 6. Concurrency: 3, 5 and 8 workspaces landing at once on one repo, with no locks held across an agent's turn. Add a stress test that proves it.
>
> Rules: no VMs, no containers, no unverified side path. Everything goes through the proved landing engine. Tell me what's blocked and on what. Don't downscope silently.

## Split (lead, 2026-12-06)

| Part | Owner | Why |
|---|---|---|
| 2 agent CLI, 4 event log, 5 mogi export of `main` | m1-forge (MBP, branch m1-forge) | built C13's checkout/land/conflicts |
| 1 Linux build and docs, 3 read-set capture on Linux, 6 concurrency stress test | prove-tree (Air, branch m1-linux) | owns the ext4 crash model; the Air can SSH to the box and the MBP cannot |

Facts checked by the lead on 2026-12-06:
- The box runs Ubuntu 26.04.1 LTS with kernel 7.0.0-44.
- `/` is ext4 on md RAID (md2), 1.7 TB free.
- git and curl are installed; Lean/elan are not.
- The box accepts SSH from the lead's machines; access details are kept out of this repository.

Coordination:
- Shell code in `spec/Main.lean` is shared: m1-forge owns the command bodies, prove-tree owns the Linux capture hook and the build.
- Merge `main` early and often.
- Anything one owner needs from the other is a board question, not a note in a handoff.
- Each owner reports blockers with the blocking task id.

## Models and harness (Kiran, 2026-12-06)

Kiran: "latest qwen, also the muse model and kimi if we can run it"; "why not opencode?"; "make sure like the mogi agents don't use git ofc".

- **Local model:** Qwen4-35B-A3B (released 2026-12-04, Apache-2.0). It has about 56B parameters in total and 3.8B active per token, about 30 GB at 4-bit. It is served by llama.cpp's OpenAI-compatible `llama-server` on the box, with no containers.
- **Not runnable on this box (125 GB RAM, no GPU):**
  - Muse Spark Open has 816B parameters (42B active), about 400 GB at 4-bit.
  - Kimi K3 has 2.8T parameters (104B active), about 1.4 TB.
  - Options for both, still to be decided by Kiran: hosted APIs (OpenRouter/Together/Fireworks, paid per token), or a much larger machine.
- **Harness:** opencode, pointed at the local server. mini-swe-agent was rejected as unrepresentative; OpenHands was rejected because it needs Docker sandboxes.
- **Tokens** come from opencode's session logs, per call, not from Claude transcripts.
- **No git in arm C:**
  - Arm C workspaces contain no `.git`.
  - The agents' PATH has a `git` wrapper that refuses and appends a `git_attempt` event to `events.jsonl`.
  - Only the grader runs `mogi export` at the end of a run.
  - Arms A, B and D use their own tools as designed.
