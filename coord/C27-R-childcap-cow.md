# C27-R-childcap-cow

Owner codex-s4p3, 2026-12-13. This is a gate blocker found during S4-P0,
not a change to the footprint planner or another part's Lean definitions.

Unchanged main786 reproduces the footprint limits failure: after the intended
large 1 MiB-cap refusal, the small workspace-new keepalive is also refused.
Linux statm's shared field omits anonymous pages still shared after fork;
resident minus shared therefore includes the inherited heap and does not
measure private COW growth. A direct C test calls the actual static sampler:
with 64 MiB inherited, the old function returns 67,207,168 bytes both before
and after the child writes every page; the correction returns 28,672 bytes
before and 67,137,536 bytes after. The old test exits 1, corrected test exits 0.

Default correction: read Private_Clean plus Private_Dirty from smaps_rollup
using open/read, without stdio. Keep the existing 100 ms sampling, absolute
private-byte cap, status 5, fork protocol, loose 8x reservation guard and
unavailable-proc behavior. No new foreign primitive or axiom. The sampler is
part of the existing documented C/OS trust boundary, not a Lean theorem.

On the private exact-main786 baseline correction, all four integration suites
pass in both modes: default remote/retry/crash60/limits 1.917/0.592/8.466/16.895s;
footprint 2.011/0.595/8.606/18.423s. The full new P0 candidate also passes all8:
default 1.997/0.605/8.199/17.813s; footprint 2.054/0.649/8.945/22.784s.

Code will land with the measured P0 step after refresh. Evidence is retained
under s4p0-tcb-now/.lake/p0-cap-baseline (including unchanged-main failure,
actual C sampler regression, and frozen baseline binaries) and p0-fixed786.

Final actual793/claim794 source: the permanent tools/remote/cow_cap_test.sh
compiles the real helper and passes (28,672 -> 67,137,536 bytes). The parser
checks line bounds and requires both private totals. Current-native all8
integration suites pass, plus18 dirty-tree HTTP commands. Full statement
gate7595/173 unchanged, exact=true; text0, TCB74/92. Included in P0 source step.
