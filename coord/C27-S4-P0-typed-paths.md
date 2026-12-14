# Typed path discovery from bare Rd (codex-s4p3)

A land's field reader rendered the entire head checkout to collect possible
`lean-toolchain`, `lake-manifest.json` and board paths. Loaded ReadyPrepare
already avoids this when every such head path is present in the submitted
workspace. The mapped reader now has the same coverage shortcut. If coverage
fails it keeps the original callback, including all conflict/missing-text
failure behavior. The proof holds for arbitrary Rd, without an extra invariant
or coverage premise. The ordinary typed/board merge body remains identical.

`viewFilesRd_path_subset` proves that rendering cannot add a path outside the
head tree. `typedPathsCoveredRd_eq` uses that subset and first-wins dedup order
to prove exactly the old typed-path list. `fieldStatusWithPathsRd_eq` and
`fieldStatusPathsRd_eq` preserve the complete field result, and
`fieldStatusRd_eq_paths` selects it for compiled land callers. Existing
canonical definitions and theorem statements are untouched; no TCB entry or
primitive is added. Native code confirms LandNative and LandKeys call the new
wrapper. The unselected line-pair memo was not landed.

Cove original-four table, same frozen a1a78e05 binary, pinned f782 client,
serial --hot --plan-pool1 attempts on copies of immutable change16894:

| Request | Loaded s | Mapped s | Ratio |
|---|---:|---:|---:|
|workspace-new|5.128|4.597|0.896|
|status|3.706|7.225|1.950|
|README land|12.818|15.162|1.183|
|post-land status|3.558|7.466|2.098|

Each arm has1283comparisons,mismatches0. Parent HWM4743024->866256kB.
The pristine974 mapped control's land was17.718s. These shared-host timings
are recorded as separate runs; unmodified request timings also vary.
Loaded remains default. Gates retains both status rows, P3 land/refresh,
P6 stamped boot. Warm refresh953 was1.0062x; its canonical contracts remain.

The focused test compares complete typed coverage, a deleted typed path that
requires fallback, and a historical base. It compares reply transcripts,
store bytes, user files, base and reads:24checks,mismatches0. Performance hints
such as the loaded-only status-basis are not canonical workspace data.

The full matched measurements and final gate receipts are in
C27-S4-P0-typed-paths-results.json. Fresh976 gates all pass: native1222 jobs,90standard-only capstones,text0,TCB74/92,8229old theorem statements and173Spec definitions unchanged,6added,8hot integration suites and36refresh+24typed comparisons0. The final head refresh audits every gated source digest before landing.
