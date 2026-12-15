import Mochi.Shell.FlatBoot
import Mochi.Foot.FlatSavedDelta
import Mochi.Foot.FlatStore
import Mochi.Foot.ReaderIxFuse

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot Mochi.Disk

def appendLand (st : FState) (o : CObj) : Option FState := do
  let (h, objs) ← st.objs.putObj cobjC o
  let submitted ← ({st with objs := objs} : FState).submit o
  let landed ← submitted.land o.id
  return {landed with log := st.log ++ [.submit h, .land o.id]}

def tiny : IO UInt32 := do
  let changes : List CObj :=
    [⟨1, [], [], ⟨"seed", "one file"⟩,
      [.tree 1 (.mk .root "a" .file), .line "f" ["1"] 2 (.ins .start .stop)], [(2,"a".toUTF8)]⟩,
     ⟨2, [1], [], ⟨"linear", "add file and edit"⟩,
      [.tree 10 (.mk .root "b" .file), .line "f" ["10"] 11 (.ins .start .stop),
        .line "f" ["1"] 12 (.ins (.atom 2) .stop)], [(11,"b".toUTF8),(12,"x".toUTF8)]⟩,
     ⟨3, [2], [], ⟨"linear", "remove file"⟩, [.tree 20 (.rm 1)], []⟩,
     ⟨4, [1], [], ⟨"fork", "old base without headIs"⟩,
      [.line "f" ["1"] 30 (.ins (.atom 2) .stop)], [(30,"fork".toUTF8)]⟩,
     ⟨5, [3,4], [], ⟨"merge", "two parents"⟩, [], []⟩,
     ⟨6, [5], [], ⟨"linear", "unchanged tree after fork"⟩,
      [.line "f" ["10"] 40 (.ins (.atom 11) .stop)], [(40,"tail".toUTF8)]⟩]
  let mut st : FState := default
  let mut old : Option TabI := none
  let mut files : Option (Nat × List Nat) := none
  let mut saved : Option FlatSaved := none
  let mut kept : Option FlatBootReuse.SavedRows := none
  let mut errors := 0
  let mut checks := 0
  for o in changes do
    let some next := appendLand st o | throw (IO.userError s!"fixture refused {o.id}")
    st := next
    let R := Rd.ofState st
    let cache := makeKeys R.obj R.storeOrder.toList
    let baseline := buildFlatTab R o.id
    let order := flatFilesIncremental cache R files o.id
    for memo in [none, old, old.map fun t => {t with m := {}}] do
      let got := buildFlatDeltaFiles cache R memo o.id order
      if got.c != baseline.c || got.m.toList != baseline.m.toList then errors := errors+1
      checks := checks+1
    let savedBase := flatSavedAt R o.id
    for memo in [none,saved,saved.map fun fp => {fp with m := {}}] do
      let got := buildFlatSavedDelta cache R memo o.id
      if got.c != savedBase.c || got.files != savedBase.files || got.m.toList != savedBase.m.toList ||
          flatSavedRows got != flatRowsAt R o.id savedBase.files then
        errors := errors+1
      checks := checks+1
    let expected := some (o.id, FlatBootReuse.canonical R o.id)
    for memo in [none,kept,expected] do
      let got := FlatBootReuse.advance cache R memo
      if got != expected then errors := errors+1
      if (got.map (fun x => flatSavedDataB.enc x ByteArray.empty)) !=
          (expected.map (fun x => flatSavedDataB.enc x ByteArray.empty)) then errors := errors+1
      checks := checks+1
    kept := expected
    saved := some savedBase
    if o.id == 2 && !(baseline.m.contains 10) then throw (IO.userError "new file not present")
    if o.id == 3 && baseline.m.contains 1 then throw (IO.userError "removed file survived")
    if o.id == 4 && st.headIs.isSome then throw (IO.userError "fixture did not lose headIs")
    old := some baseline
    files := some (o.id, order)
  IO.println s!"tiny cases {checks}, mismatches {errors}"
  return if errors == 0 then 0 else 1

/-- Prepare a genuine byte-prefix store on a scratch copy, before timing it.
The objects stay intact; only the already canonical log prefix is retained.
This does not manufacture a reader by editing its main array. -/
def cacheNegative : IO UInt32 := do
  let seed : CObj := ⟨1,[],[],⟨"seed","one line"⟩,
    [.tree 1 (.mk .root "a" .file),.line "f" ["1"] 2 (.ins .start .stop)],[(2,"a".toUTF8)]⟩
  let some st := appendLand default seed | throw (IO.userError "seed refused")
  let old := some (1,FlatBootReuse.canonical (Rd.ofState st) 1)
  let child : CObj := ⟨2,[1],[],⟨"child","disconnected live lines"⟩,
    [.line "f" ["1"] 1000 (.ins .start .stop)],[(1000,"new".toUTF8)]⟩
  let some st := appendLand st child | throw (IO.userError "child refused")
  let R := Rd.ofState st
  let fp := flatSavedAt R 2
  let round := flatSavedDataB.decode (flatSavedDataB.enc (fp.c,flatSavedRows fp) ByteArray.empty)
  let some (c,rows) := round | throw (IO.userError "row codec refused its own payload")
  let loaded := tabOfRows c (flatRowIds rows)
  let cache := makeKeys R.obj R.storeOrder.toList
  let got := FlatBootReuse.advance cache R old
  unless got == some (2,FlatBootReuse.canonical R 2) do
    throw (IO.userError "incremental negative row differs")
  IO.println s!"negative row canonical={flatFileRd R 2 1} saved={loaded.m[1]?}"
  return if flatFileRd R 2 1 == none && loaded.m[1]? == none then 0 else 1


def main (_ : List String) : IO UInt32 := do
  let first ← tiny
  if first != 0 then return first
  cacheNegative
