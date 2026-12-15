import Mochi.Foot.BasisSaved

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot

def appendLand (st : FState) (o : CObj) : Option FState := do
  let (h,objs) ← st.objs.putObj cobjC o
  let submitted ← ({st with objs := objs} : FState).submit o
  let landed ← submitted.land o.id
  return {landed with log := st.log ++ [.submit h,.land o.id]}

def seed : CObj := ⟨1,[],[],⟨"basis","one file"⟩,
  [.tree 1 (.mk .root "a" .file),.line "f" ["1"] 2 (.ins .start .stop)],[(2,"old".toUTF8)]⟩

def main (_ : List String) : IO UInt32 := do
  let some first := appendLand default seed | throw (IO.userError "seed refused")
  let changes : List (String × List CObj) :=
    [("negative file",[⟨2,[1],[],⟨"basis","disconnected live line"⟩,
        [.line "f" ["1"] 100 (.ins .start .stop)],[(100,"new".toUTF8)]⟩]),
     ("empty tree",[⟨2,[1],[],⟨"basis","remove file"⟩,[.tree 10 (.rm 1)],[]⟩]),
     ("conflicted tree",[
       ⟨2,[1],[],⟨"left","move"⟩,[.tree 10 (.mv 1 .root "left")],[]⟩,
       ⟨3,[1],[],⟨"right","move"⟩,[.tree 11 (.mv 1 .root "right")],[]⟩,
       ⟨4,[2,3],[],⟨"merge","keep both moves"⟩,[],[]⟩])]
  let mut checks := 0
  let mut errors := 0
  let mut negative := false
  let mut empty := false
  let mut conflicted := false
  for (label,cs) in changes do
    let mut st := first
    for o in cs do
      let some next := appendLand st o | throw (IO.userError s!"{label} refused {o.id}")
      st := next
    let R := Rd.ofState st
    for n in st.main.toList ++ [999] do
      let options := none :: (st.main.toList.map fun c =>
        some (c,FlatBootReuse.canonical R c))
      for tab in [none,some (buildFlatTab R n),some (buildFlatTab R 1)] do
        for old in options do
          let got := basisSaved old tab R n
          let expected := basisTab tab R n
          checks := checks+1
          if got != expected then errors := errors+1
          if let some (c,rows) := old then
            if c == n then
              if !rows.isEmpty && rows.any (·.2.2.isNone) then
                negative := negative || (got.isNone && expected.isNone)
              if rows.isEmpty && (TreeK.flatten ⟨(readSnap R n treePath).treeOps.toList⟩).isNone then
                conflicted := conflicted || (got.isNone && expected.isNone)
              if rows.isEmpty && expected == some [] then empty := true
  unless negative && empty && conflicted do
    throw (IO.userError s!"coverage missing: negative={negative} empty={empty} conflicted={conflicted}")
  IO.println s!"basis cases {checks}, mismatches {errors}; negative/empty/conflicted/miss/stale covered"
  return if errors == 0 then 0 else 1
