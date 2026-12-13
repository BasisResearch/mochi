# Declaration-read indexing (tested base762; delivered from766)

`declReadsIndexed_eq` and compiler substitution `declReadsV_eq_indexed`
preserve `declReadsV` for every view/change/span function, without additional
hypotheses. Only propext, Classical.choice and Quot.sound.

Touched-line and written-declaration membership use hash sets; reads by
declaration index use the existing array, and used-declaration deduplication
uses the existing order-preserving `dedupH`. Original declaration analysis,
statement extraction, spans, output order and multiplicity are retained.
The only old-source edit is importing the new module from ResolveOwn.

Native build passes;7516 existing theorem statements and173Spec definitions
unchanged (meaning_exact=true), text0. Remote/local, retries,60-edit daemon
crash and time/memory-limit suites pass. TCB inventory passes74entries/91files after the isolated documentation
repair766. All old Lean sources at766 exactly match762; the final delivery
adds only this module and its ResolveOwn import.

Same-code-context, serial pool1 native full daemon on the frozen Kraken752
production copy: plan49350->34301ms; HTTP50.147->35.116s. Exact reply, objects
and log; all event fields equal except clock timestamps. Exit3 expected
stale result and closed named L730 retained. Reply SHA256
b14efc7756bc3d85ed5e0ba1a17f6ce3685eff0ba26e7982ddcca86defe38221.
Peak planning child4921336->4919280KiB (-2056KiB); boot/wait peak4920104->
4918396KiB. Full-state compatibility path, no under1GB claim.

Case supplied original explicit reads and reproduced original CObj exactly;
original pending reads, graph, facts and policy were absent, so this is not
a raw request capture or a live production timing. Seed is log immediately
before752 submission, base734; original3-witness staleness is expected.

Production journal lines after758 deployment were requested from lead and
are still unavailable. This candidate addresses the largest remaining
measured Kraken-copy term (declReadsCheap21.6s); it is not a claim about the
globally slowest post758 production request class.

The new module is spec/Mochi/Hot/DeclReadsIndex.lean. Complete machine-local
evidence: pathcache-evidence/declindex762 (statements.json, axioms.log,
comparison.log, both native daemon logs/results and integration.log).
