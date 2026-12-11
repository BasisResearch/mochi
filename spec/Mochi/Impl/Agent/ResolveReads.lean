import Mochi.Hot.ItemsC
import Mochi.Impl.Agent.RetryR

/-!
# A resolve reads what the landings it names read (C27-R-resolve-noread, C27-R-flags)

A stale landing `L<c>` is resolved by a later landed change that saw it and every
change it had not seen, and read again each key it was flagged on (`resolvedBy`,
`Reread`). A resolve's read set was its workspace's (`.mochi/reads`, `--read`) and
the build graph of what that named. A resolve with no edits named nothing, so it
read nothing and no flag it resolved could close: it printed `flags: clean` and
the landing stayed open (L285, L287, L294, L291, L333, L367, L379). Files outside
the library's build graph (`spec/Mochid.lean`) were never read either (L387).

`mochi resolve L<c>` says its author checked `c` again against `main`, so the
resolve now reads, as paths in the view it lands on, where each key `c` read is
on `main` now (`flagReads`): the live file's path, or, for a file no longer live,
its last path (`keyPath`, which `Reread` matches the same way). The daemon adds
these paths to the request's `--read`s before it plans (`Mochid.lean`), exactly
as if the resolver had passed them, so every proof about the planners holds as
it was.

* `flagReads`: the paths, from `keyPath` on `main`'s source.
* `flagReadsF`: the same with `main`'s tree flattened once (`flagReadsF_eq`).
* `mem_flagReads`: every key of `c`'s reads that has a path on `main` gives one.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Fast Mochi.Forge

/-- The change a conflict id `L<c>` names (`F<n>` names a file, not a landing). -/
def landingOfId (id : String) : Option ChangeId :=
  if id.startsWith "L" then (id.drop 1).toString.toNat? else none

/-- The reads of landed or submitted change `c` (none if the store has no such change). -/
def readsOf (st : FState) (c : ChangeId) : List Path :=
  (st.changes[c]?).map (·.reads) |>.getD []

/-- The paths a resolve of `ids` reads besides its own: for each landing it
names, where each key that landing read is on `main` now. -/
def flagReads (st : FState) (ids : List String) : List (List String) :=
  ids.flatMap fun id => match landingOfId id with
    | some c => (readsOf st c).filterMap (keyPath (srcOfF st))
    | none => []

/-- `Repo.files` from the tree alone. -/
def filesT (ops : List Tree.Op) : Option (List (Tree.Inode × List String)) := do
  let t ← TreeK.flatten ⟨ops⟩
  pure (Mochi.Impl.liveFiles ops t)

/-- `keyPath` with `main`'s live files given (`keyPathT_eq`). -/
def keyPathT (ops : List Tree.Op) (fo : Option (List (Nat × List String))) : Path → Option (List String)
  | ["f", n] => match n.toNat? with
    | some f => match fo.bind fun fs => fs.lookup f with
      | some p => some p
      | none => lastPath ops (ops.length + 1) f
    | none => none
  | _ => none

theorem filesT_eq (src : Repo.Src) : filesT src.tree = Repo.files src := rfl

theorem keyPathT_eq (src : Repo.Src) : keyPathT src.tree (filesT src.tree) = keyPath src := by
  rw [filesT_eq, ← keyPathQ_eq]; funext k; unfold keyPathT keyPathQ pathOfQ; rfl

/-- `flagReads` with `main`'s tree flattened once, not once per key. -/
def flagReadsF (st : FState) (ids : List String) : List (List String) :=
  let ops := (st.head.get treePath).treeOps.toList
  let fo := filesT ops
  ids.flatMap fun id => match landingOfId id with
    | some c => (readsOf st c).filterMap (keyPathT ops fo)
    | none => []

theorem srcOfF_tree (st : FState) : (srcOfF st).tree = (st.head.get treePath).treeOps.toList := rfl

theorem flagReadsF_eq (st : FState) (ids : List String) : flagReadsF st ids = flagReads st ids := by
  unfold flagReadsF flagReads
  simp only [← srcOfF_tree, keyPathT_eq]

/-- Every key the named landing read that has a path on `main` (live, or its
last one) is read again, at that path. -/
theorem mem_flagReads {st : FState} {ids : List String} {id : String} {c : ChangeId} {k : Path}
    {p : List String} (hid : id ∈ ids) (hc : landingOfId id = some c) (hk : k ∈ readsOf st c)
    (hp : keyPath (srcOfF st) k = some p) : p ∈ flagReads st ids := by
  unfold flagReads
  rw [List.mem_flatMap]
  exact ⟨id, hid, by rw [hc]; exact List.mem_filterMap.2 ⟨k, hk, hp⟩⟩

/-- The resolve command with those paths added to its `--read`s: each once, and
none the workspace's own reads (`inp.reads`) or `--read`s already have. -/
def ACmd.withFlagReads (st : FState) (inp : Input) : ACmd → ACmd
  | .resolve ids ws it rd j =>
    let has := rd ++ parseReads inp.reads
    .resolve ids ws it (rd ++ ((flagReadsF st ids).eraseDups.filter fun p => !has.contains p)) j
  | c => c

/-- The local CLI's agent command (`Main.agent`): `runAR` on the command with
`withFlagReads` on the state it loads, loading the store once (`runARW_eq`). -/
def runARW (cmd : ACmd) (inp : Input) (o l : Bytes) : List Cli.Action :=
  match FState.load o l with
  | .error e => failA cmd.json e
  | .ok st =>
    let cmd := ACmd.withFlagReads st inp cmd
    match retryFix cmd inp (Thunk.pure o) (Thunk.pure l) st with
    | some acts => acts
    | none => refreshSides cmd inp st (runAOnF cmd inp o l st)

theorem withFlagReads_json (st : FState) (inp : Input) (cmd : ACmd) :
    (ACmd.withFlagReads st inp cmd).json = cmd.json := by
  cases cmd <;> rfl

/-- **It is `runAR` on the rewritten command**, so every fact about `runAR` holds of it. -/
theorem runARW_eq (cmd : ACmd) (inp : Input) (o l : Bytes) :
    runARW cmd inp o l = match FState.load o l with
      | .ok st => runAR (ACmd.withFlagReads st inp cmd) inp o l
      | .error _ => runAR cmd inp o l := by
  unfold runARW runAR
  cases h : FState.load o l with
  | error e => rfl
  | ok st => simp only [h]; rfl

#guard landingOfId "L379" = some 379
#guard landingOfId "F12" = none
#guard landingOfId "L" = none

end Mochi.Impl.Agent
