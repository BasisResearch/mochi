# claude-speed1: state, 2026-12-29

Raw op speed. Written at the lead's instruction before handing off. Everything
below is measured unless it says otherwise; where I was wrong I have said so
rather than quietly corrected it.

## Landed

| change | what |
|---|---|
| 2211 | `depEdges` + `@[csimp] edges_eq_dep`; `scanOn` + `staleFIdEarly`; `staleF`'s two rival csimp lemmas collapsed to one; `staleIxG`/`staleIxG_eq` proved. |
| 2213 | `SPEED-deploy-lag-2157`: the published build was 2157 while main was 2212. |
| 2215 | `wsnew_phase_budget` made load-robust: min-of-3 over an in-process parse of the same log, ratio 2.2, no absolute ceiling. |
| 2216 | POLICY-A **certify by cause** and **conditional certify** (Kiran 2026-12-28 ×2). |
| 2217 | Costed the stricter option for Kiran; characterised all 112 unguarded theorems. |
| 2220 | The staleF narrow, in place, with the five `_stock` equalities. **Landed from a stale base — see the incident.** |

## The root cause this work started from

`ReportRd.stale` took the writers-index narrow only when the landing had a
single dep at a position of main with `lin = true` — a causal **cut**.
tangnano's 737 and 738 both have `deps=[736]` and 737 has no children (a voided
experiment abandoned rather than merged), so from position 737 on `lin` is false
for all 169 remaining positions and **every landing since took the full-store
scan**. On Mochi's own store 973 of 2210 positions have no cut (44%), so it got
worse exactly as the fleet got wider.

## Numbers

- Narrow, incremental over head, 3 interleaved pairs on fresh copies of
  tangnano's preserved store, replies byte-identical: land `ms` **−25%**,
  `plan_ms` **−21%**, `rows_ms` **−58%**, child peak flat. Box was at load 22, so
  the paired deltas are the signal and the absolute figures are not comparable
  across sessions.
- 2211 alone (`depEdges` + `scanOn`), 4 pairs: `rows_ms` −16% in 4/4; `ms` and
  `plan_ms` ranges overlap, so **nothing demonstrated** on the land itself.
- `mochi show` in production, head held still: 771–849 ms, of which 568 ms is the
  front door (`/api/project`, 5–7 ms of daemon work, costs 566–569 ms end to
  end). Daemon share ≈250 ms against 2,413 ms at 2153.

## Three things I got wrong

1. **"The show win is confirmed in production."** Measured in a deliberately
   quiet window. Under concurrent write load the same read is 5–9 s. The lab
   figure was real; the production claim was over-stated.
2. **"`scanOn` will be most of the win."** `R.obj i` has already decoded the
   whole object by then; `expandT` only re-maps it. The decode is the cost and
   only the index narrow avoids it. Third "obvious" fix in this area to come out
   smaller than it looked.
3. **"My stale-base land deleted HOST's work from main."** It did not. Main's
   head was correct and complete throughout — verified against the forge's head,
   not a numbered checkout. fastlane's `C31-R-stale-base-tree` already said this
   and I repeated the stronger claim they had withdrawn. I nearly landed an
   unnecessary 16-file "restore" that would have reverted astra-fold's 2221.

## The incident, and what it actually is

2220 landed from base 2216 while HOST's 2218/2219 were on main. That records a
**forked numbered change whose tree** carries the base's copies of 15 files the
workspace never opened. The statement gate reads *numbered frontier heads*, so
that fork went red (`exit 3`, 17 `statements_changed`, all HOST's
`doSnapshotFolded_*`/`chmodOp_fold*`/`snapshotM_*`). Nothing was lost from main
and the gate self-healed at 2221 (`ok=True exit=0`).

`mochi show 2220` hid it: it lists only the 10 files I touched, because it diffs
against the **workspace base**. `diff -rq` between two numbered checkouts hides
it the same way. The authoritative check is the forge raw endpoint at head.

## Open work

- **The land rule** (this change): `fromHeadMark` — a sticky
  `WS/.mochi/from-head` written when a checkout is asked for at head. It must be
  its own file: `Base` starts as `.head frontier` but `Agent.Cli` rewrites it to
  `.change cid` on the first landing, so from that moment a from-head workspace
  is indistinguishable from a deliberate fork. **All three reversions — 2189,
  2208, 2220 — were from-head workspaces that had already landed once.** Both
  land paths now compose onto head by default; `MOCHI_LAND_REFRESH` is gone;
  `--base N` is untouched. In `spec/Main.lean`, which the gate does not pin.
- **The merge path** (this change): `certify_causes` in `checked_merge.py`.
  `checked_merge` runs `leanfacts tree-check` itself and applies `clean()` to the
  raw output, and tree-check never emits `meaning_certified` — so every certified
  refinement was refused at the join while its `_stock` equalities verified. Run
  `certify` with `cwd` = the **tree**, not the repo root, or elan picks the
  default toolchain and it refuses; its docstring warns about this and it cost a
  12-minute run.
- **Handed to `Mochi usefulness` (cove-764943734)**: make `mochi show` and the
  land report list every file a landing changes relative to its **parent on
  main**, not the workspace base. That is step 3 of `C31-R-stale-base-tree` and
  the reason this class of bug keeps hiding.
- **Blocking the 2220 join**: HOST's `Mochi.Impl.Cli.Built.snapshot` has no
  `_stock` twin, so 43 meaning changes stay uncertified. One definition clears
  all 43. Nothing of mine is outstanding — my 725 all certify from 5 definitions.
- **WITHDRAWN, 2026-12-30: "a single writer starves every reader."** It does
  not. Eight concurrent readers through a real landing on a 1,898-change store
  hold p50 68 ms (p90 142, max 624) against 52 ms with no landing at all, and
  every `slot waited ms=0`. Admission already proves reads and landings take
  separate counters (`landing_reserved`, `read_keeps_lands`) and reads answer
  from a pinned `d.pub` rather than waiting for a new publication, so the design
  was right and my reading of the correlation was wrong. `mochid-host.service`
  shows `cpu.pressure full avg300=0.00` with the box at load 44, so it is not
  CPU contention either. What the 93 s refresh and the 14 s read had in common
  was the FRONT DOOR, not the daemon — see `SPEED-front-door-spikes-to-12s`.
  `C27-R-refreshcost` (codex-s4p2) owns refresh cost itself.
- **`/telemetry` has not regenerated since 2026-12-25** and still reports build
  2146, so per-request RSS cannot be read from outside: `SPEED-telemetry-page-stale`.

## Tools added

- `tools/meaning_blast.sh` — measure `meaning_changed` before writing a tower,
  by caching the baseline's nodes. Use it BEFORE implementing a change to an
  existing definition under `spec/Mochi/`.
- `tools/site/mochid/policy_a_cause_test.py` — 15 cases on the certify-by-cause
  roll-up, lifting the real function out of the deployed polyglot by source.

## Duplication I introduced and did not remove

The certify-by-cause roll-up now exists in both `checked_merge.py` and
`mochi-statement-check`, because the latter runs from a heredoc on the box with
no importable siblings. Both are commented to say they must stay in step.
De-duplicating needs the box's install layout to change.

## 2026-12-30: where the time actually goes

Three measurements, all repeatable, that replace the guesswork above.

**1. The daemon's own day.** `journalctl --user -u mochid-host.service --since
'24 hours ago'`, 5,984 requests, grouped by kind and then by route:

| kind | n | p50 | p90 | min/day |
|---|---|---|---|---|
| cli-read | 3836 | 1,943 ms | 3,226 ms | 100.2 |
| agent:workspace-view | 15 | 260,357 ms | 332,217 ms | 54.5 |
| agent:workspace-new | 176 | 9,380 ms | 24,341 ms | 49.4 |
| status | 355 | 5,897 ms | 21,768 ms | 48.0 |
| agent:land | 24 | 54,261 ms | 222,853 ms | 38.9 |

and inside `cli-read`: `api/cli/log-json` 2,897 calls at p50 **2,212 ms** = 99.9
min/day, against `api/cli/log-all` 934 calls at p50 **14 ms** = 0.3 min/day. The
daemon was busy about 335 minutes all day, so **one route is 30% of everything it
does** — and it is the unlimited one, whose limit `SPEED-log-json-ignores-n`
already added. The caller never moved. Fixed here by a generation-keyed memo:
2,146 ms → 14 ms warm, body byte-identical at 1,003,005 bytes.

**2. The front door.** 451 interleaved rounds of the SAME 65-byte request to the
SAME daemon: loopback `:7878` p50 10.6 ms, Caddy `:8780` p50 10.3 ms, public
HTTPS p50 **525.6 ms**, p99 **8,837 ms**, max **12,110 ms**, every one a 200.
Thirty-one of 451 passed 2 s, and loopback answered in 6–32 ms in each of those
same rounds. **Four of the five worst happened at load 4.9–7.0** on twelve cores,
so it is not contention for this box. Everything above Caddy's 10.3 ms is
`mochi-host-tunnel.service`, one `autossh -R` connection carrying every
production request. `SPEED-front-door-spikes-to-12s`, for Kiran.

**3. The write gate's duty cycle.** 112 completed suite runs, median 2,064 s
(max 3,464 s), back to back — the box spends ~45% of its wall clock running a
34-minute per-head fuzz suite. One at a time (`suite.lock`), `Nice=19`,
`CPUWeight=1`, so it is not what slows the daemon; it is worth knowing before
anyone reads a production timing as a Mochi number.

## What I got wrong today, too

4. **"One writer starves every reader."** Withdrawn above. Three hypotheses died
   in order — admission caps (proved separate, `slot waited ms=0`), cgroup CPU
   share (`cpu.pressure full avg300=0.00`), and the writer itself (p50 68 ms
   under a landing) — before the three-route probe showed it was the tunnel.
5. **I profiled `/api/project`**, which is the one cheap endpoint (19 ms), and
   read its numbers as if they described reads in general. They do not:
   `cli-read` is p50 1,943 ms and `status` p50 5,897 ms on the same daemon.
   Pick the endpoint the agents actually wait on before drawing a curve.
