# Head 989 loaded reference boot

The comparison uses the same binary in both modes, `--hot --plan-pool 1`,
the immutable Cove 16894 fixture, and the pinned f782 client. The first
loaded arm did not become ready within the harness's 360-second allowance.
No request was issued. Parent HWM at termination was 3,312,868 kB. There is
no request-time or mismatch result for that attempt. Earlier head 979
loaded boot took 90.307 seconds in the typed-path pair and roughly 100
seconds in the live-prefix cohort.

Refresh to 989 added BootRowsOnce/BootTreeCache and the call to
`bootRowsFromFiles d.prov`, which computes `loadRowsTreeB` state and rows
before readiness. Those are peer loaded-bootstrap changes; P3's Foot
publication and land code was retained. The chosen retry kept the flags and
binary, extending only the boot allowance to 2,400 seconds. Startup is
reported separately from requests.

The owned loaded-parent native sample at 60 seconds (498 samples, none lost)
spends 29.21% in `lean_copy_expand_array` and 26.02% in array/reference
deletion, then 4.88% in `FL.zombie`, 4.05% in `FL.liveOf`, and 4.04% in
balanced-tree `getD`. Caller stacks at the copy site do not identify the
array reliably. This is a loaded replay lead for P2, who owns that work;
P3 did not change the loaded implementation. Raw logs and profile are in
`ws/s4p0-snap-fresh/.lake/flat-prefix/head989`.

The retry completed boot at 752.170 seconds, with parent HWM 4,866,048 kB.
All seven requests completed and all 2,562 differential checks matched.
The README lands took 17.575 and 17.728 seconds. The single five-second
native sample ran at 60 seconds during bootstrap and exited long before
requests. Treat startup as a diagnostic measurement. The successful retry
supersedes the initial timeout; that timeout is not a semantic mismatch or
a measured regression in the mapped land consumer.
