import Mochi.Forge.Json

/-!
# Which workspaces a store knows, and which are stale (`docs/disk.md`)

A store's event log (`.mochi/events.jsonl`, one JSON object per line, appended by
every agent command: `workspace_new`, `land`, `resolve`, `refresh`, `workspace_rm`,
...) says which workspaces exist and when each was last used. On the server this is
every remote workspace. `rows` folds the log: a workspace appears at its
`workspace_new`, disappears at its `workspace_rm`, and every other event naming it
moves its last use (and its last change, if the event names one). `stale now idle`
keeps the rows not used for `idle` milliseconds. Pure; the shell reads the file
(`mochi workspace list`) and the forge site publishes the list (`workspaces.json`).
-/

namespace Mochi.Impl.Agent.Workspaces

open Mochi.Forge.Json

structure Row where
  name : String
  created : Nat
  last : Nat
  lastChange : Option Nat
  lands : Nat
  deriving Repr, DecidableEq

def field (j : J) (k : String) : Option J :=
  match j with
  | .obj kvs => kvs.lookup k
  | _ => none

def strF (j : J) (k : String) : Option String :=
  match field j k with | some (.str s) => some s | _ => none

def numF (j : J) (k : String) : Option Nat :=
  match field j k with | some (.num n) => some n | _ => none

/-- One event applied to the rows. -/
def step (rs : List Row) (e : J) : List Row :=
  match strF e "event", strF e "workspace" with
  | some "workspace_new", some w =>
    let ts := (numF e "ts").getD 0
    (rs.filter (·.name != w)) ++ [⟨w, ts, ts, none, 0⟩]
  | some "workspace_rm", some w => rs.filter (·.name != w)
  | some ev, some w =>
    let ts := (numF e "ts").getD 0
    rs.map fun r => if r.name != w then r else
      { r with last := max r.last ts, lastChange := (numF e "change").orElse fun _ => r.lastChange,
               lands := if ev == "land" then r.lands + 1 else r.lands }
  | _, _ => rs

/-- The workspaces the log knows, in order of creation. -/
def rows (log : String) : List Row :=
  ((log.splitOn "\n").filterMap fun l => parse l.toList).foldl step []

/-- Rows not used for `idle` milliseconds at time `now`. -/
def stale (now idle : Nat) (rs : List Row) : List Row := rs.filter fun r => r.last + idle ≤ now

def Row.toJ (now : Nat) (r : Row) : J :=
  .obj [("workspace", .str r.name), ("created", .num r.created), ("last", .num r.last),
    ("idle_hours", .num ((now - r.last) / 3600000)),
    ("last_change", match r.lastChange with | some c => .num c | none => .null), ("lands", .num r.lands)]

#guard (rows "{\"ts\":1,\"event\":\"workspace_new\",\"workspace\":\"a\"}\n{\"ts\":5,\"event\":\"land\",\"workspace\":\"a\",\"change\":7}\n{\"ts\":6,\"event\":\"workspace_new\",\"workspace\":\"b\"}\n{\"ts\":9,\"event\":\"workspace_rm\",\"workspace\":\"b\"}\n") ==
  [⟨"a", 1, 5, some 7, 1⟩]
#guard (stale 100 50 [⟨"a", 1, 5, some 7, 1⟩, ⟨"b", 1, 60, none, 0⟩]).map (·.name) == ["a"]

end Mochi.Impl.Agent.Workspaces
