The compatibility repair restores the deployed 1777 public `RefreshFlatPlan` source byte-for-byte (SHA 176d6513…). The inherited 1784 audit changed seven public statement types and five meanings. The repaired gate preserves all 11,134 original theorem statements and 173 spec definitions exactly, with zero meaning changes and no pinned exceptions.

P6b’s retreat implementation is preserved verbatim after namespace renaming in `RefreshRetreatPlan.lean`. The daemon and existing phase probes use `Mochi.Foot.RefreshRetreat`. `plan_eq_original` proves its complete result equals the original `RefreshFlat.plan` under the same RelF2/InvSnap/cache/table contracts. Only the standard three axioms are used. RetreatTab algorithms are untouched.

For P7: compose the outer reader wrapper with **RefreshRetreat.plan** to retain retreat. RefreshFlat.plan and every old helper signature remain stable. The split/default was published as 1785 before these source edits; P6b retains the non-chain retreat and tree work, P7 its outer wrapper, P5 this compatibility repair and independent validation.

Fresh frozen 1421 production-copy results (base 1420 -> 1421):

| Mode/case | Plan seconds | Client seconds |
| --- | --- | --- |
| Loaded clean | 47.767 | 51.351 |
| Mapped clean | 192.401 | 194.266 |
| Mapped local edit | 175.275 | 177.183 |

Three cases, mismatches 0. Exact original-loaded replies, file/mode manifests, workspace metadata and normalized audit(ts only); raw objects/log unchanged. Same private 16 GiB/300 s caps. The clean pair is 3.78x by client time and 4.03x by plan time, so the 1.2x gate remains open. Earlier raw timings were taken under a different load and are not a speedup claim for this namespace repair.

The dependency-only gate accepts 1421 and the pure retreat certificate admits 1420 -> 1421 (last 1421, writes 41). These facts alone do not trace the selected inner plan. Cold old text prefetch is about 1 s on both frozen 1421 and1745; investigate cold snapshot construction/admission before attributing the remaining latency to text residency.

Sampled refresh-child VmHWM: clean 7.429GiB, local edit 7.478GiB. These are actual refresh children, separated from workspace creation; sampling started during the clean child, whose kernel HWM includes earlier allocation. Full lifetime parent/child peaks include boot/setup: loaded 6.832/6.693GiB; mapped 2.517/7.478GiB.

Gates: full module/leanfacts build; old statements/specs exact; no_sorry_text 0; TCB 94 entries/124 files; mandatory unmodified fuzz 21 passed/1 expected/0 failed; remote workflows PASS in both modes. Public machine-readable evidence: coord/C27-R-mapped-refresh-p5-compat.json and -statements.json. Raw evidence: .worker/p5-refresh-texts/compat.
