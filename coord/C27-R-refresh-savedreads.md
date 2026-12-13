# C27-R: refresh planning cost — codex-s4p5

The post759 journal's largest unassigned plan was the 340.932-second refresh
of `s4-boot759-report`; its replan took 23.275 seconds. Lands at 252.034 and
216.809 seconds follow. Gates owns the wl2/wl3 memory-cap replans and their
queue delays; P4 owns the repeated 40-second conflicts/item enumeration.

The clean refresh branch resolves the previous landing's saved read keys
through `keyPath`. Each live key repeats `Repo.files`, including flattening
the tree. This loop was outside the per-view `fileAt` caches. `readKeyPaths`
shares one lazy live-file enumeration. Equal copies `refreshOnFHKReads` and
`refreshOnFIKReads` preserve order, duplicates, removed-file last-path
fallback, refusals, actions and events. Empty read lists do not flatten.

Multihead refresh also eagerly expanded and copied the entire objects file
before trying its append-only state update. `refreshMergeOnRKL` defers these
bytes; the fallback performs and loads exactly the same disk actions.

Unconditional equalities: `readKeyPaths_eq`, `refreshOnFHKM_eq_reads`,
`refreshOnFIKM_eq_reads`, and `refreshMergeOnRK_eq_lazy`. All use only
propext, Classical.choice and Quot.sound. Existing definitions and theorem
statements remain unchanged; RefreshR gains one import, the lazy variant
and its compiler equality before callers are compiled. No new trusted code.

Production copy: objects fetched read-only, log frozen immediately after
770, frontier [769,770]. Files reconstructed exactly from changeView770,
base770, empty pending reads/import graph/facts/policy. This is not a raw
request capture. Its previous landing has 330 saved read keys and 1468
workspace files. The merge has no undecided base or head conflicts and
reaches the normal branch. The path lists match exactly: 328.115 seconds
before, 0.736 after. Other measured terms: merge 1.301s, apply-merge 3.198s,
undecided checks 7.682+7.061s, snapshot 1.746s, report 0.423s, refreshed view
1.286s, open items 33.687s, eager byte expansion 4.613s. Boot is excluded.

Full cold native comparison: planning 513.384 -> 85.757 seconds; HTTP
514.400 -> 87.054 seconds. Planning-child high-water RSS
13,979,820 -> 5,951,416 KiB (13.33 -> 5.68 GiB). Reply bytes, objects and
log are identical, as are every event field except the clock timestamp.
Both arms use pool 1
and a 24-GiB planning address-space growth allowance (40-GiB outer ceiling).
The old daemon hit its default 8-GiB growth limit at 33.580s; nothing was
written and it kept serving. The final candidate passes the default limit as well:
planning 84.438s, child high-water RSS 5,946,244 KiB; identical reply,
core stores and non-clock event fields to its wider-limit run. Caps are benchmark settings; no cap code is changed.

Gates: native 914 jobs; 7518 old theorem statements and 173 spec definitions
unchanged, meaning_exact=true; no_sorry_text 0; TCB 74 entries/91 files;
remote/local 42 identical commands, retries, 60-edit daemon crash/restart,
and size/concurrency/time/memory-limit suites. All final combined gates pass.
Local evidence: pathcache-evidence/refreshcost.
