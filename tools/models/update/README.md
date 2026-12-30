# Installed client publication

One installation, two commands, and three build numbers. Each command may
see a different release. An interrupted check, download, verification or
lock holder can abandon the attempt. Private staging never changes the
installed image. Publication takes the install lock, compares with the live
build and renames once. The process dispatches only after that decision.
An existing process keeps its mapped image.

Run in this directory with a user-local JRE and TLC jar.

```sh
java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config Update.cfg Update.tla
sed 's/Recheck = TRUE/Recheck = FALSE/' Update.cfg > /tmp/Unchecked.cfg
java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config /tmp/Unchecked.cfg Update.tla
```

TLC explored 1,121 distinct states (2,465 generated, depth 15). It found
no deadlock or violation of verified visibility, monotonicity, exclusion,
single dispatch, freshness after a successful check, stable running images
or progress under weak fairness. Omitting the locked comparison permits
builds 1, 3, 2. Failed checks may keep the original process or observe
another winner. The model assumes eventual completion or failure of each
I/O step, an OS-released lock on death and atomic rename. It does not model
power-loss durability, compromised releases or termination of a user command.

Use the [scratch Veil dependency](../conflicts/README.md) with
`lake build Mochi.Shell.Upgrade` in spec. Run its final Lean command with
`tools/models/update/Update.lean` in place of the conflict model.
`Update.noRollback` uses the actual `canPublish` guard for arbitrary builds.
It proves monotone installation and characterizes exactly which offers
change it. The shell supplies verification via `acceptBuild` and serializes
that comparison with rename. `tools/fuzz/regress/client_update.sh` exercises
the boundary using the linked client and a fixture transport.
