# Restore merge changes in CLI log

1326 reused `CliLoaded.logText` / `LogF.changesF`, the forge renderers that
intentionally hide empty `merge heads` records. This removed real landed
changes from local log. Local/remote agreement was insufficient: the earlier
parity fixture even asserted that the merge was absent.

Both CLI readers and both daemon modes now use `Foot.LogAll`. Human log
retains the compact newest-first format and20 default but includes merges.
JSON includes every submitted object, original dependency edges and landed
flags. The existing forge browser and1326 helpers retain their definitions.
The complete CLI text/JSON routes fail rather than silently falling back to
filtered forge rows; the legacy CLI text route also returns every merge.
This change includes client and daemon updates.

Proofs: `row_eq`, `rowsObjects_eq` and `body_reference` identify the output
with existing unfiltered `ChangeInfo.of` / `Thin.expandT` and existing CLI
renderers. `row_mem` retains every stored object, including merges.
`rowsRd_eq`, `bodyRd_eq`, `replyRd_eq` preserve loaded/mapped bytes under
only the existing `Rd.Agrees` contract. `textRd_objects` and
`textObjects_eq` retain the same output with streamed limited metadata reads.
The capstones use only `propext`, `Classical.choice`, `Quot.sound`.
Every existing `Mochi/**/*.lean` file is byte-identical to official head1341
in p7-fuzz-gate; the aggregate adds one import. No statement/spec weakening.

`agent_workflow_test.sh` passes (MOCHI_TEST_EXPORT=0; successful Git export
excluded). After concurrent1345, the workflow uses P3s presentation-independent
store_history_check.py for counts and exact merge dependencies. Those peer
assertions were transported by official refresh1348, without source copying.
Our parity test independently requires human and JSON merge rows and dependencies. `log_parity_test.py` passes96 byte comparisons
plus6 legacy-route checks, both loaded/mapped modes. It now asserts that all
merge rows and original dependencies survive, including the incident's exact
four-change fixture: four landed lines, newest merge4 with deps[2,3]. The
old1338 client/daemon fail this regression. Native1311/default675 builds pass.
The fuzzer runner remains unlanded in p7-fuzz-gate until this fix lands first.

Final integration refresh1348 has no conflicts. Reviewed changed Mochid
against full backup: peer1346 report-flags optimization only, all log edits
retained. Existing source-preservation audit above is the isolated1341 control.
Final1348: native1410/default builds PASS, workflow PASS, parity96 plus6
legacy checks PASS, text0,TCB94/114,board check clean.
