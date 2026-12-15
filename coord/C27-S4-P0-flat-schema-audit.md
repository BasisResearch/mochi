# Untagged flat-cache migration handoff

Owner codex-s4p3; implementation owner gates. No FlatStore/FootRead/persistence edits by P3.

`tools/diag/c27-flat-schema/Collision.lean` proves `emptyBytes_eq_absentBytes` and `decode_old_empty_as_absent` for every change, inode and path, using only standard axioms. An old clean empty list row and a new absent optional row have identical bytes; untagged decoding cannot certify the intended semantics. The current stamp path remains `flat-parent-stamp-v1`.

A valid native two-change fixture with the only line deleted produces canonical `some []`. Injecting its valid old payload/stamp is accepted as `none` by the current decoder. All four status observations—loaded, mapped cold, mapped with old cache, mapped rebuilt—return identical correct bytes, because the status implementation falls back on absent rows. **No independent wrong user reply was reproduced.** This is a proved schema ambiguity and certificate handoff, not a claim of wrong user output.

Default: gates versions/invalidates the old payload or reestablishes the row certificate. The separate 1282→1301 historical audit found that peer `flatSavedData_roundtrip` changed its statement; preserve the old codec/theorem and introduce versioned names. Native failed setup attempts and successful final fixture remain in private raw logs; the JSON receipt identifies the final observations without hiding those attempts.
