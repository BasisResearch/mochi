# Settling identical sides in a merge

`Settle.tla` reads one history in two worlds: a plain merge, and a merge that
settles a file whose sides are byte-identical. `Recreate = FALSE` keeps the
lowest side and deletes the other copies. `Recreate = TRUE` makes the file again
under a new inode, as `mochi resolve` does. `Refresh = FALSE` is a landing from
a numbered old base; `TRUE` composes onto main first.

`NoNewLoss`: a deletion the settling merge loses silently is one the plain merge
also loses silently. TLC 1.7.4, three sides, two late workers, two lines:

| config | design | landing | result |
|---|---|---|---|
| keepref | keep one copy | composed | holds, 984 states |
| keepfork | keep one copy | old base | NoNewLoss violated |
| newref | make again | composed | holds, 984 states |
| newfork | make again | old base | holds, 2,397 states |
| newfork3 | make again, three lines | old base | holds, 10,389 states |

The model takes one fact from the code: a landing that edits an inode an unseen
change removed is reported as `dropped edits` (`Mochi/Impl/Agent/Dropped.lean`).

    java -cp tla2tools.jar tlc2.TLC -config newfork.cfg Settle

## A landing whose file main has replaced

A landing from an old base can edit the file the merge removed. The edit is in no
file on main, so the landing must be recorded `stale`, not `clean`. `LateStale.tla`
checks the rule in `Mochi/Impl/Agent/Cli.lean` (`replacedReads`): the landing also
reads the file main now has at that path, which an unseen change wrote. The merge
or another landing can land between a landing's plan and its commit.

| config | rule | result |
|---|---|---|
| stale | reads main's file, plans again when main moved | holds, 20,904 states |
| stale_oldreads | captured reads only, as before | LostIsStale violated |
| stale_oldplan | reads main's file, commits an old plan | LostIsStale violated |

    java -cp tla2tools.jar tlc2.TLC -config stale.cfg LateStale
