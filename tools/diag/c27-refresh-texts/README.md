Read-only probe for the child-local text-prefetch producer:

```sh
python3 tools/diag/c27-refresh-texts/build.py /tmp/p5-text-probe
/tmp/p5-text-probe/profile --check
flock /tmp/c27s4-footcheck.lock flock /tmp/mochi-footcheck.lock \
  /tmp/p5-text-probe/profile PRIVATE_STORE old
flock /tmp/c27s4-footcheck.lock flock /tmp/mochi-footcheck.lock \
  /tmp/p5-text-probe/profile PRIVATE_STORE new
```

Use a private store whose `.mochi/footprint` tables and flat prefix were written
at exactly its current core. The probe opens them without writing or rebuilding
them. `oldMake_eq` proves the literal old producer used by the A/B is unchanged;
`makeRows_eq` identifies the new producer with it. `--check` compares 125 small
arrays including duplicate IDs, absent texts, empty bytes and huge IDs.

`old` and `new` time only the complete cache producer after constructing the
same packed mapped reader. `list` and `slots` isolate the old ID spine and empty
address array. Reported wall time from the shell includes reader setup; the
`ms=` window excludes it. HWM is the entire process lifetime, including setup.
Fresh processes have cold text memos; these commands do not drop the OS page
cache. None of these windows measures a complete refresh or a planning fork.
