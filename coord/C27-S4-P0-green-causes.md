# Full Cove mismatch causes at head1203

All64 mismatches are assigned once. No independent wrong-byte defect was found:60 are cap/refusal differences and4 follow the mapped resolve that was refused without writes. All24 successful same-state reply rows match exactly; full pull matches each actual store. Both mapped durable files are exact prefixes of loaded’s (objects290421933bytes; log929890bytes), before loaded’s successful resolve.

| Cause / request kinds | Count | Loaded vs mapped | Owner |
|---|---:|---|---|
| conflicts-clean, conflicts-open, conflicts-resolved | 9 | Loaded exits0/4/0; mapped exit1,600s planner caps (open999.193s includes pool wait). | P7 |
| claim-unknown, release-unknown | 4 | Loaded exit1 memory cap; mapped exit1 canonical unknown-obligation JSON. Status alone hides failure. | P3 |
| forge-raw, forge-raws, cli-log, cli-show-file | 10 | Loaded200/exit0; mapped503/exit1 after30s read deadline. | P7 |
| forge-conflicts | 2 | Loaded200; mapped503 after30s read deadline. | P7 |
| search-blame, forge-changes, forge-files, forge-blame, forge-bundle, forge-tree, forge-history, forge-change, forge-search, forge-histories, cli-show-change | 24 | Loaded200/exit0; mapped503/exit1 after30s read deadline; compatibility state reload. | P3 |
| headck, headck-stream, histories-path, file-at | 8 | Loaded200; mapped503 after30s read deadline; specialFootReply compatibility load. | P3 |
| resolve | 3 | Loaded clean16901 in60.567s; mapped605.940s time cap, no writes. | P7 |
| pull-full | 4 | Pull body/store objects/store log/fix base differ after refused resolve; each pull is exact for its actual store. | P7 via resolve |
| **Total** | **64** | **60 cap differences;4 downstream bytes;0 independent wrong-byte defects found** | |

Mapped full Cove U: **162.968s**, loaded **40.330s** (**4.041x slower**). Correctness is fixed; this speed remains a default blocker.

P3 takes explicit resolve first, then loaded claim/release and remaining forge/search/special reads. P7 owns raw/log and conflicts; gates owns persisted head tree. Count their landed fixes in the rerun. No overlapping implementation edits in those files. Loaded stays default.

Byte differences must remain visible in subsequent comparisons. Caps are not accepted as unknown-obligation replies, missing responses are not substituted, and downstream store differences remain in the global count. Every independent wrong-byte defect found later is reported immediately.

Ownership refinement landed1238: P3 takes the explicitly unsupported CLI show-change route with forge-change; P7 keeps forge raw/raws/conflicts and CLI raw/log. Total remains64 (P7=21,P3=43).

Resolve progress: [exact Cove replay evidence](C27-S4-P0-resolve-green.md) has all6 reply/store/base checks passing. This does not replace the pending full same-binary comparison.

Fresh1253 handoff: P7 now owns active resolve as well, per newer lead assignment. Current split is P7=28 and P3=36. P3 lands helper proofs/evidence only; production activation and final resolve measurements belong to P7.
