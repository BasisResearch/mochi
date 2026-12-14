# Share byte storage across canonical status bases

The mapped parent retained two independently constructed ~31 MB canonical
basis dictionaries. With two deliveries and later checkouts, Cove peaked
at 994,636 kB (1,018,507,264 bytes), above Kiran's decimal 1 GB bar.

BasisSharing reconstructs the predecessor from the new dictionary using
StatusRefs.unpack (StatusRefs.pack fresh old). Unchanged files reuse the
new basis's byte arrays. shareBasis_eq, shareCache_eq, candidates_eq,
bounded_eq and keep_eq prove exact equality to the old workspace, candidate
list and complete bounded cache update for all inputs. These equalities
are unconditional and use only standard axioms. The same two cache slots,
96 MiB cap, eviction, lookup and failure order remain. The complete daemon's
existing invariant/reader/cache and I/O binding contracts are unchanged.

Cove's same eleven-request sequence now peaks at 960,972 kB = 984,035,328
bytes, saving 33,664 kB. All 3,850 canonical comparisons pass, mismatches 0,
including dictionary and tip payloads after checking their server-URL
binding. Raw diagnostics retain the two expected endpoint-prefix differences.
Both deliveries and both later checkout modes are included in the peak.

The new mapped run uses the same current and pinned f782 clients and hot
plan-pool 1 settings, after a fresh cold boot. The completed loaded run is
used as a functional reference; it is from the earlier binary, so these
results make no new same-binary speed acceptance claim. New mapped lands
are 10.576/12.420 s, compact status 0.067/0.581/0.569 s, later checkouts
5.488/5.018 s. Legacy status remains 6.819/6.548/8.013 s and stays with gates.
Loaded remains default until the matching speed rows pass.

Gates: native 1,251 jobs; all source modules build; 8,345 old theorem
statements and 173 Spec definitions unchanged; five additions and all 120
axiom checks standard; text 0; TCB 79/97; all four integration suites in
loaded-hot and mapped-hot, plus 36 refresh and 24 typed comparisons, pass.
The results JSON records binary/source and receipt hashes. The private
one-basis experiment was not selected; it still reached 985,032 kB.

Final refresh/build at head 1018 includes P2's declaration-span optimization:
1,253 native jobs, all 686 source modules, unchanged 8,345 baseline
statements and 173 Spec definitions; all additions use standard axioms.
All eight hot integration runs and 60 focused comparisons pass; text 0;
ok: 79 entries, 97 files. The daemon and BasisSharing source hashes are
identical to the successful memory run. The final merged binary and its
receipts are recorded separately from the memory-run binary in the JSON.
