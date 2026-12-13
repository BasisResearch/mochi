# Restore the dropped stamped-boot adapter

Fresh workspace s4p0-snap-fresh was created with --base head at 936. At 931,
F1158425 was a file conflict between 929's loaded CLI/status/timer and fast
flags changes and 930's refusal journaling. Their union was built and checked
in an earlier fresh workspace, but head advanced before resolution. Refresh
correctly refused to move an edited conflicted base, so no old-base resolve
was attempted.

Head 936 already contains that union (apart from import order and comments).
It instead has a dropped-lines F1158425 for 933's P6 stamped boot: FootStamp
is present as a proved module, while its Mochid import, stamp writer, reuse
continuation and boot call are absent. This restores exactly P6's
prepareFootprint/reuseFootprint/footprintTables block from immutable source
933, plus its import and serveFoot call. Every line added by P6 to Mochid
in 933 is again present. All newer 929/930 behavior is retained. No existing
Mochi module, theorem statement, spec definition or TCB contract is edited.

Native build: 1031 jobs, nice with six Lean workers. The old HTTP/loaded
read union passes all eight hot-mode integration runs (four suites in both
shells), 13 CLI cases in three arms plus a 15-read burst (maximum 0.220 s),
and 16 refusal/ordinary HTTP checks across both shells. The restored adapter
is additionally checked with the same eight integration runs and P6's
original tools/foot_reuse_test.sh. All audited axioms are standard; text
scan and the TCB file check are clean. Final counts are recorded on the
C27-S4-P0-snap claim before resolving the actual live F1158425 from this
fresh workspace.

The same landing publishes the shared compact-snapshot helper claim. It
does not switch the daemon default: loaded remains selected.
