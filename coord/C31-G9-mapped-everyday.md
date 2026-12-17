# Mapped everyday writes

Owner codex-s4p5; workspace `everyday-p5-p4`, base 1729, protocol4. P6 retains refresh; P3 retains parent holders, Thunk KeyCache/PackedKeys, transport and publication lifetime. L1586/F1797009 were already closed by1598.

Read-only views delegate to the existing saved-checkout route. `PlainCheckout.ws_eq` retains its original statement; its proof now also covers that added route. Native envelope checks exercise both request forms and both protocol versions, and the runtime gates include both loaded and mapped read-only views.

Historical snapshots share their dependency schedule across files and use dense slots only after checking every prefix ID against a bounded allocation. `SnapshotDense.prepare_eq` proves exact lookup equality to the old map fold for arbitrary readers; out-of-range cases retain the old implementation. `BasisTree.readerAt_eq` preserves the existing reader without extra premises. Historical status uses `BasisTree.saved_eq`: the existing directory-query reader supplies the directory while the shared line reader supplies file graphs. This preserves the complete optional basis for arbitrary saved rows and flat tables, including invalid trees, missing files and unknown bases. `EverydayBasis.produce_eq` retains its original statement and proves the exact original packet bytes. Numbered and merged checkouts use `CheckoutTree.items_eq` and `actions_eq` to preserve the complete previous output, including file modes and conflict sides. The observational query reader is not claimed to be an `Rd.Agrees` reader.

Workspace creation and resolve now share compact tree metadata, selected obligation rows, prepared preview results and snapshot prefixes. Saved-row checkout certifies plain file modes from every stored tree operation, retaining the old special-mode and unknown-entry paths. Conflict reads share their inode/path index; dropped-edit checks use compact metadata. Resolve avoids constructing a full conflict context merely to validate known file and landing IDs, and omits unused file/drop/tree context for stale-only landing items.

SnapshotPrefix stops after the last occurrence of the requested change. Its lookup equality covers arbitrary lists, duplicate IDs and missing IDs. Its framed reader preserves the existing saved head. TreeJoinMemo constructs persistent tree histories with a proved seen-ID invariant, preserving the exact ordered operations and hash set while skipping identical ID joins. PrefixQuery uses the existing proved directory-query reader only to obtain the saved directory; it retains the exact line-update path and complete saved rows, including negative entries. Its tree safety is derived from the original invariant. TreePastGroups builds per-inode predecessor lists once; its expansion and the TreeQueryFast reader are unconditionally equal to the previous implementations, including missing index entries that retain full pasts. SnapshotRootMemo retains each request-local head and base tree as well as its file values, with unconditional equality for arbitrary readers. TreeHeadMemo borrows complete canonical head operation records for historical IDs, including their full predecessor lists; the original historical fold retains their order. Head coverage and uniqueness are derived from the existing invariant. SnapshotJoinMemo constructs line graphs with the existing HasOK invariant; standard withPtrEq plus exact operation-sequence comparison avoids repeated identical joins. PreparedAdvance reuses the preview already computed; the flat-prefix producer retains the complete old output for arbitrary saved rows.

Key equalities: `EverydayIndexed.plan_sound`, `PlainCheckout.ws_eq`, `ConflictsDrops.plan_eq_stream`, `ResolveTabReply.checked_eq`/`acts_eq`, `PreparedAdvance.afterFast_eq`, `PrefixMemo.produce_eq`, `PrefixQuery.paths_eq`/`incremental_eq`/`build_eq`, `TreePastGroups.expand_eq`, `TreeQueryFast.reader_eq`, `SnapshotJoinMemo.reader_eq`, `SnapshotPrefix.reader_eq`/`framed_eq`, `TreeJoinMemo.reader_eq`/`reader_sound`, `TreeHeadMemo.ops_eq`/`reader_eq`, `SnapshotDense.prepare_eq`, `BasisTree.readerAt_eq`, `EverydayBasis.reader_eq`/`produce_eq`, `SnapshotRootMemo.head_eq`/`snapshot_eq`, `ResolveKnownFiles.validate_eq`, `ConflictLazyReads.landing_eq`, and `ResolveStaleItems.items_eq`.

Existing successful load, state invariant, reader agreement, valid key cache and flat-table certificates. No new canonical-prefix, unique-ID, linear-history or unchecked cache-health premise. Snapshot joins construct their existing HasOK invariant from empty. All 206 printed reports use only propext, Classical.choice and Quot.sound. Existing statements and spec definitions are unchanged. The daemon changes pure callees inside existing child closures. EverydayBasis also accelerates the historical status basis requested by workspace creation; it preserves the complete original packet bytes and parent cache policy.

Untraced production1421 copy:1,421 landings,3,176 files. Same executable in both modes; fresh writable copies, pool1, six threads, existing caps and no competing own build. Every requested workspace/resolve/conflicts case is at or below1.2x loaded. Child peaks and simultaneous parent-plus-descendant peaks are recorded separately.

| Request | Loaded s | Mapped s | Ratio | Mapped child GiB | Aggregate RSS GiB | Aggregate PSS GiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| workspace-head-initial | 13.003 | 4.226 | 0.325 | 0.556 | 1.002 | 0.806 |
| workspace-numbered-initial | 24.035 | 6.333 | 0.263 | 1.405 | 1.935 | 1.662 |
| conflicts-historical-open | 20.424 | 12.854 | 0.629 | 2.754 | 3.406 | 3.051 |
| resolve-historical-stale-noedit | 56.180 | 32.463 | 0.578 | 3.456 | 6.112 | 3.713 |
| conflicts-clean-0 | 19.471 | 12.250 | 0.629 | 2.758 | 5.480 | 3.129 |
| conflicts-clean-1 | 20.775 | 11.747 | 0.565 | 2.758 | 5.334 | 2.986 |
| resolve-unknown | 16.112 | 6.032 | 0.374 | 3.137 | 5.811 | 3.354 |
| workspace-stale-left | 12.801 | 4.226 | 0.330 | 2.568 | 5.222 | 2.890 |
| workspace-stale-right | 13.353 | 3.925 | 0.294 | 2.621 | 5.329 | 3.006 |
| conflicts-stale | 23.786 | 10.744 | 0.452 | 2.773 | 5.402 | 3.045 |
| workspace-stale-fix | 32.163 | 17.915 | 0.557 | 3.480 | 6.067 | 3.788 |
| resolve-stale-noedit | 39.936 | 21.728 | 0.544 | 3.353 | 6.042 | 3.633 |
| conflicts-stale-closed | 29.807 | 13.606 | 0.456 | 2.778 | 5.475 | 3.116 |
| workspace-left | 14.258 | 4.577 | 0.321 | 2.580 | 5.188 | 2.846 |
| workspace-right | 15.312 | 3.826 | 0.250 | 2.589 | 5.293 | 2.953 |
| conflicts-open-0 | 18.061 | 10.595 | 0.587 | 2.783 | 5.429 | 3.065 |
| conflicts-open-1 | 18.216 | 10.846 | 0.595 | 2.784 | 5.393 | 3.029 |
| workspace-fix | 25.035 | 20.524 | 0.820 | 3.588 | 6.198 | 3.815 |
| resolve-file-edit | 52.166 | 38.424 | 0.737 | 3.467 | 6.156 | 3.748 |
| conflicts-resolved-0 | 23.129 | 11.045 | 0.478 | 2.781 | 5.442 | 3.072 |
| conflicts-resolved-1 | 19.113 | 11.147 | 0.583 | 2.780 | 5.373 | 3.004 |
| workspace-head-after | 10.741 | 4.728 | 0.440 | 2.601 | 5.194 | 2.877 |
| workspace-numbered-historical | 24.176 | 16.312 | 0.675 | 3.491 | 6.175 | 3.858 |

Complete comparison: **31,972 checks, mismatches0**. Native complete-plan/envelope/table/producer comparison: **37,848 checks, mismatches0**, including special modes, partial caches, invalid inputs and historical/conflicted views.

The following cold checkpoints belong to prior artifact candidate29-shared1721, whose exact different hashes are retained in the receipt. They are not relabeled as current. The complete matrix above is freshly compared on the current artifact:

| Case | Loaded s | Mapped s | Ratio |
| --- | ---: | ---: | ---: |
| edited | 60.703 | 50.980 | 0.840 |
| stale | 51.792 | 40.163 | 0.775 |
| merge | 45.019 | 18.062 | 0.401 |
| early historical checkout | 31.190 | 15.305 | 0.491 |

The structured receipt retains every earlier failure and excluded timing. C6 hit the unchanged memory cap; C8/C9/C10 missed timing targets. C11/C12 overlapping measurements are not used as final speed evidence.

Final gates pass: full/default builds, 10,931 unchanged theorem statements and 173 unchanged spec definitions, standard axioms, native comparison, 13 isolated runtime suites, flat publication, negative/conflict checks, mandatory fuzzer regressions, no_sorry_text0, TCB and board. Fuzzer summary:

```text
PASS: project-hot-cove.sh
PASS: refresh_drops_edit_on_recreated_path.sh
PASS: refresh_drops_edit_on_removed_path.sh
PASS: refresh_drops_edit_silently_on_rename_back.sh
PASS: refresh_drops_modes.sh
PASS: refresh_keeps_dropped_mode.sh
PASS: refresh_open_writes.sh
PASS: refresh_refusal_lands.sh
PASS: refresh_writes_through_symlink.sh
still failing as expected: textgate_local_vs_remote.sh (C27-R-textgate-scope)
PASS: walk_dangling_symlink_aborts.sh
PASS: walk_symlink_dir_lands_twice.sh
PASS: wsnew_adopts_id.sh
PASS: wsrm_discards_unlanded.sh
fuzz regressions: 18 passed, 1 still failing as expected, 0 failed
```

The crash test cleanup now tolerates an already reaped child, so its EXIT trap preserves the test result. Its assertions are unchanged; separate checks preserve exits 0 and 17 and remove the scratch directory in both cases. The regression runner and its allowlist are unchanged. Fixture setup failures and their corrected prerequisites are retained in the receipt.

The remote suite also gives its dropped-connection mock its own kernel-selected port. It previously derived that port as another free port plus one and failed with EADDRINUSE after its 43-command comparison had passed. All assertions are retained.

The separate forked setup land took 93.584 seconds mapped versus 42.187 seconds loaded, tracked in `C31-G9-mapped-fork-land`. The current timing gate covers workspace creation, resolve and conflicts. The complete receipt includes this land and every setup request.

This is not a parent-memory budget clearance. The receipt retains parent RSS and simultaneous aggregate RSS/PSS for P3. No deployment or default-mode selector change is included.

Exact mochid SHA256: `73a883b6ecfd8198775d23ce6b4821f3b31835fab7afc6337e03ffda72912f50`. [Structured receipt](C31-G9-mapped-everyday-evidence.json).

Publication uses `everyday-p5-p4-publish1732` at base 1733. Its 1,545 code, test and control inputs are byte-identical to the fully gated C30 artifact from base 1729; the exact tested binaries are retained. Main’s intervening changes are handoff notes and tree merges. A fresh checkout bypassed the old workspace’s 22-minute refresh ending in HTTP 502. The tested-artifact base above remains 1729.
