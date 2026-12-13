import Mochi.Impl.Agent.TreeReportsFast
import Mochi.Impl.Fast.ReplayHash

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.TreeK Mochi.Tree

-- Original bodies retained here so the differential remains independent of
-- the compile-time replacements installed for the public entry points.
def referenceConflicts (ops : List Tree.Op) : List Inode :=
  let t := lenientPlaces ops
  let R := TreeK.grow t (t.length + 1) []
  ((support ops).filter fun f => placeOf ops f == none) ++
    (t.filter fun e => !R.contains e.1 || t.any fun e' => e'.2 == e.2 && e'.1 != e.1).map (·.1)

def referenceLenient (ops : List Tree.Op) : List (Inode × Loc) :=
  let t := lenientPlaces ops
  let R := TreeK.grow t (t.length + 1) []
  (t.filter fun e => R.contains e.1).map fun e =>
    if t.any (fun e' => e'.2 == e.2 && e'.1 < e.1)
    then (e.1, (e.2.1, clashName e.2.2 e.1)) else e

theorem referenceConflicts_eq (ops : List Tree.Op) : referenceConflicts ops = treeConflicts ops := rfl
theorem referenceLenient_eq (ops : List Tree.Op) : referenceLenient ops = lenientTree ops := rfl

def tick {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let r ← IO.mkRef (f ())
  return (← r.get, (← IO.monoMsNow) - t)

def emit (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def generated (seed : Nat) : List Tree.Op :=
  (List.range (seed % 9)).map fun k =>
    let n := seed / (k + 1) + k
    let id := n % 5
    let p := if n % 3 == 0 then Parent.root else .inode ((n / 3) % 5)
    let raw := match n % 4 with
      | 0 => Raw.mk p (toString (n % 2)) .file
      | 1 => Raw.mk p (toString (n % 2)) .dir
      | 2 => Raw.mv ((n / 4) % 5) p (toString (n % 2))
      | _ => Raw.rm ((n / 4) % 5)
    ⟨id, raw, (List.range (n % 8)).map (fun j => (j + n) % 5)⟩

def main (args : List String) : IO Unit := do
  let mut cases := 0
  let mut dirty := 0
  let mut mismatches := 0
  for seed in List.range 2000 do
    let ops := generated seed
    let a := referenceConflicts ops
    let b := referenceLenient ops
    if a != treeConflictsG ops || b != lenientTreeG ops then mismatches := mismatches + 1
    if !a.isEmpty then dirty := dirty + 1
    cases := cases + 1
  emit s!"cases {cases}; dirty {dirty}; mismatches {mismatches}"
  if mismatches != 0 || dirty == 0 then throw (IO.userError "tree reports differ")
  if let [dir] := args then
    let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
    let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
    let (.ok st, loadMs) ← tick fun _ => FState.loadHash ob lb
      | throw (IO.userError "store")
    emit s!"load_ms={loadMs}"
    let ops := (st.head.get []).treeOps.toList
    for pass in [0,1] do
      let (old, oldMs) ← tick fun _ => if pass == 0 then
        (referenceConflicts ops, referenceLenient ops) else
        (treeConflictsG ops, lenientTreeG ops)
      let (new, newMs) ← tick fun _ => if pass == 0 then
        (treeConflictsG ops, lenientTreeG ops) else
        (referenceConflicts ops, referenceLenient ops)
      if old != new then throw (IO.userError "production tree differs")
      emit s!"pass={pass} first_ms={oldMs} second_ms={newMs} ops={ops.length} files={old.2.length} conflicts={old.1.length} mismatches 0"
