/-!
# Where an external program actually lives

The client shells out to `curl`. Every one of those spawns named it bare, so it was
resolved through `PATH` -- and `PATH` is not always the agent's. `workspace gc` runs
`mochi workspace status` as a child, and `tools/workspace_gc_test.py` fixes
`PATH=/usr/bin:/bin` for it on purpose, so that a test cannot pick up whatever happens to
be on the developer's path. On a host that is not FHS that fixed path contains no `curl`
at all: NixOS's `/usr/bin` holds exactly one file (`env`) and `/bin` exactly one (`sh`).
The child then failed to spawn, `statusOf` returned `none`, and gc reported
`kept (status unavailable or timed out)` -- a timeout message for a missing binary.

The same reasoning as 1993/1994, which fixed this for the telemetry spawn inline at
`Main.lean`: prefer `/usr/bin/NAME`, fall back to the NixOS system profile, and keep
BOTH candidates absolute. A bare name is the thing to avoid, not the thing to fix with a
longer `PATH`: for a program that decides what the client sends and where, anything
earlier on an agent's `PATH` must not get to answer.
-/

namespace Mochi.Shell.Tool

/-- The places an external program may live, in order. Pure, so the property that
matters is checked rather than asserted: every candidate is an absolute path. -/
def candidates (name : String) : List String :=
  ["/usr/bin/" ++ name, "/run/current-system/sw/bin/" ++ name]

#guard (candidates "curl").all (·.startsWith "/")
#guard (candidates "curl") == ["/usr/bin/curl", "/run/current-system/sw/bin/curl"]
#guard (candidates "curl").length == 2

/-- The first candidate that exists. Where none does, the LAST candidate is returned so
the caller's spawn fails exactly as it does today, with a path in the message rather than
a bare name -- this widens where a program is looked for and changes nothing else. -/
def which (name : String) : IO String := do
  let cs := candidates name
  for c in cs do
    if ← (System.FilePath.mk c).pathExists then return c
  return cs.getLast!

/-- `curl`, resolved. -/
def curl : IO String := which "curl"

end Mochi.Shell.Tool
