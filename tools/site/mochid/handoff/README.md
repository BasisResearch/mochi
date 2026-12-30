# Keeping Mochid reachable across a release

The release job still stops each service, takes its offline backup and starts it.
The systemd user manager holds a duplicate of the loopback listener through
all three steps. Unlike an activating socket unit, incoming traffic cannot
start the server in the middle of the backup. The manager never accepts.
There is no proxy change, alternate HTTP backend or client retry.

On the first start Mochid sends the listener with FDSTORE=1 and READY=1.
On subsequent starts it checks the PID, count, name, socket type, listening
state and loopback address/port of fd 3. A bad handoff fails startup.
The store lock and the initial published snapshot precede readiness.
SIGTERM stops acceptance. A racing successful accept belongs to the old
process. Each admitted handler closes before releasing its connection slot.
The process waits through its last writer turn, then exits explicitly because
its background workers do not terminate. No shutdown is issued on the shared
listener. The new process paces the inherited backlog to fit either request
class before switching to ordinary overload accounting.

## Checked model

Run `java -cp /path/to/tla2tools.jar tlc2.TLC -workers 2 Handoff` here.
Four distinct requests, backlog three. TLC explored 1,970 distinct states,
4,699 generated, depth 17. No deadlock or invariant or temporal violation.
Adding `/\\ Cardinality(old \\cup fresh) < 2` to Take gave 1,927 distinct
states with the same results. Removing the old-empty guard on entry to
copy violates Exclusive. Conserved counts queued, owned and answered
requests against arrivals. Exclusive forbids both builds answering the same
request or carrying old work past drain. Weak fairness of take, release
and each reply gives eventual drain and service, including a failed boot
followed by successful rollback. The model's new means whichever process
eventually succeeds the old one.

Handoff.lean proves conservation per arbitrary request with Veil's
RelationalTransitionSystem.invariant_of_inductive. The projection forgets
queue order and other requests. It checks single ownership, no old work
after drain and exactly one reply on completion. Checked on 4.34.1 in a
scratch Lake package with the three source modules under
Veil/Core/Tools/{ModelChecker/{ExecutionOutcome,TransitionSystem},Synthesizer/Soundness}
from verse-lab/veil c9e0439e03bba55397980be338b44bcf860fc591 as a path dependency.
No change to Mochi's dependencies. This is a model proof. Socket, signal
and process semantics are trusted, not verified by the Lean kernel.

## Reproduce on a copy

On Linux with a systemd user manager, Caddy and Python 3, run
`python3 hammer.py BACKUP OLD_MOCHID NEW_MOCHID`. BACKUP is a directory
containing .mochi from a stopped store. The script works in temporary copies,
uses loopback ports and transient handoff-test-* services and checks
/api/project through Caddy every 250 ms. A separate partially sent request
spans SIGTERM. tools/fuzz/regress/listener_handoff.sh also exercises a
12-request backlog with one read slot and no systemd dependency.

On vibux, store copy from before release 2262, source 2265, same server
arguments and proxy, 4 requests/s, one paired run:

| Measure | Before | After |
| --- | ---: | ---: |
| HTTP 502 / 503 / 200 | 101 / 0 / 9 | 0 / 0 / 112 |
| First to last failure | 25.019 s | no failures |
| Stop to ready | 25.387 s | 25.814 s |
| Longest interval between completed responses | 25.514 s | 25.659 s |
| Longest response latency | 0.014 s | 25.450 s |
| In-flight request completed | no | yes |

101 requests started during the new backup/boot. All completed correctly.
Before pacing, 89 requests got 503 on wakeup. Before explicit process exit,
the old handlers drained but the workers blocked stop.

This protects ordinary planned releases. It does not shorten cold boot.
Clients must tolerate the wait. The kernel queue is finite (4096 requested,
subject to somaxconn). Crashes during accepted work, lost clients, arbitrary
overload and an interrupted release that never starts a successor are outside
the guarantee. The manager keeps the port across a deliberate stop too.

## Lead deployment only

Use a release window. Confirm the release job is idle and exclude concurrent
releases. First get the compatible binary running by the existing release
process. Keep a known-good compatible build for rollback. The first enrolment
from a server that does not retain its listener still needs a normal restart.
Never enable the drop-in while an automatic rollback can select a pre-handoff
binary. Check the user manager supports FileDescriptorStorePreserve=yes and
sets FDSTORE=1 with this drop-in (tested on systemd 260.4). The old inetd
mochid.socket is unrelated and must stay off.

From this directory on vibux, for one canary, then each approved host unit,
choose the exact service name. Save the effective unit first. These steps are
for the lead, not run by the release script.

```sh
set -eu
u=mochid-host-dango.service
d="$HOME/.config/systemd/user/$u.d"
backup=$(mktemp -d "$HOME/mochid-handoff-backup.XXXXXX")
systemctl --user cat "$u" > "$backup/unit"
test ! -e "$d/90-handoff.conf"
install -Dm644 handoff.conf "$d/90-handoff.conf"
systemctl --user daemon-reload
systemctl --user restart "$u"
systemctl --user show "$u" -p ActiveState -p NFileDescriptorStore -p MainPID
```

Expect active and one stored fd. Check the project's authenticated
/api/project response and log before continuing. Test a second restart with
a probe before the main server. Normal releases and rollback to another
compatible binary keep the descriptor without further intervention.

For deliberate port retirement or a return to an incompatible binary, first
take a maintenance window. Stop, release the fd, remove only this drop-in,
then use the established release procedure. This exceptional operation drops
the queue.

```sh
systemctl --user stop "$u"
systemctl --user clean --what=fdstore "$u"
mv "$d/90-handoff.conf" "$backup/"
systemctl --user daemon-reload
systemctl --user start "$u"
```
