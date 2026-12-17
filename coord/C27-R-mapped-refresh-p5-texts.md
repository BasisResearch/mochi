P5 contribution to C27-R-mapped-refresh (base 1779). The split was published cleanly as 1779 before implementation: P6b owns historical/base and live-tree tables, P7 owns the RefreshSnapshots outer reader wrapper, P5 owns the child-local text producer and independent moved-base validation. Parent text residency and P3 flags remain separate.

`fillRows_eq`, `makeRows_eq` and `make_eq_rows` preserve the entire old cache array for every reader and arbitrary input table. The compiler uses the per-file fold directly, avoiding a copied view-sized line-ID spine. All old definitions and theorem statements remain byte-identical; the same 8M address-slot and 512 MiB payload bounds apply. Standard axioms only; no new cache-validity assumption or trust boundary.

Fixed-work producer milliseconds (setup excluded, fresh process/text memo; warm OS page cache):

| Frozen core | Old | New | Median old -> new |
| --- | --- | --- | --- |
| 1421 | [1101, 893, 873] | [1095, 838, 671] | 893 -> 838 |
| 1745 | [1061, 969] | [788, 819] | 1015.0 -> 803.5 |

Process lifetime HWM includes reader setup, so it is not an isolated prefetch peak. 1421 old 482368–487884KiB/new 476832–484460KiB; 1745 old 509828–510100KiB/new 474892–505044KiB. No production-parent memory reduction is claimed.

Important attribution: the 1745 raw core exactly matches P6b objects 8b39bca4…/log 2ff8c79b…. Its complete old text prefetch takes 969–1061ms. The earlier 19 s child-minus-warm-plan residual is still not directly attributed; these results do not support treating all 19 s as text materialisation or budgeting parent residency from that subtraction.

Full HTTP validation on frozen 1421, base 1420 -> 1421; clean and README-local-edit cases. Each current reply, complete content/mode manifest, workspace metadata and normalized audit matches the original loaded baseline; raw core unchanged. Four cases, mismatches 0. Current planning times below include earlier fleet changes and must not be attributed to this 211 ms producer cut:

| Mode | Clean plan seconds | Local-edit plan seconds | Parent/child lifetime HWM GiB |
| --- | --- | --- | --- |
| loaded | 29.486 | 28.726 | 6.859/6.762 |
| mapped-flat | 195.610 | 215.714 | 2.509/7.772 |

The mapped requests have rows=true/prov=true and use planSharedLand in a child, with a private 16 GiB/300 s cap. Peaks include boot and workspace creation. The current 1421 case still misses 1.2x; it is a required row for P6b/P7 follow-up. This small producer cut does not close the parent gate.

Gates: full build plus mochi/mochid/leanfacts; 11,134 old theorem statements and 173 spec definitions meaning-exact; no_sorry_text 0; TCB 94 entries/124 files; 125 native array cases with 0 mismatches; remote workflow PASS loaded and mapped; unchanged mandatory fuzz 20 passed/1 expected(C27-R-textgate-scope)/0 failed. Reproduction probe and usage: tools/diag/c27-refresh-texts. Full evidence: coord/C27-R-mapped-refresh-p5-texts.json. Private raw logs and frozen controls: .worker/p5-refresh-texts.
