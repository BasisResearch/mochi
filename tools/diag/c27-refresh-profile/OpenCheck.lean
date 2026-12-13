import Mochi.Hot.RefreshOpen

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

/-- Small submitted/landed states with two workspace owners and concurrent
file edits. The full items provider is the native oracle for the projection. -/
def checkState (reads : List Path) : Option FState := do
  let o1 : CObj := ⟨1, [], [], ⟨"setup", "import"⟩,
    [.tree 1 (.mk .root "f.txt" .file)], []⟩
  let o2 : CObj := ⟨2, [1], reads, ⟨"alice", "first"⟩,
    [.line "f" ["1"] 2 (.ins .start .stop)], [(2, "alice".toUTF8)]⟩
  let o3 : CObj := ⟨3, [1], reads, ⟨"bob", "concurrent"⟩,
    [.line "f" ["1"] 3 (.ins .start .stop)], [(3, "bob".toUTF8)]⟩
  let mut st : FState := default
  for o in [o1, o2, o3] do
    st ← st.submit o
    st ← st.land o.id
  return st

def main : IO Unit := do
  let choices : List (List Flag) := [[], [.clean], [.stale], [.conflicted], [.stale, .conflicted]]
  let mut cases := 0
  let mut positive := 0
  let mut mismatches := 0
  for reads in [[], [fileKey 1], [treePath, fileKey 1, fileKey 1]] do
    let some st := checkState reads | throw (IO.userError "state")
    for a in choices do
      for b in choices do
        for c in choices do
          -- Duplicate rows and an unknown id exercise order and missing lookup.
          let rows := [(1,a),(2,b),(3,c),(2,b),(999,c)]
          for w in ["alice", "bob", "setup", "absent", ""] do
            let old := openOfI (itemsC rows) st w
            let new := openOfRows rows st w
            if old != new then mismatches := mismatches + 1
            if !old.isEmpty then positive := positive + 1
            cases := cases + 1
  IO.println s!"cases {cases}; nonempty {positive}; mismatches {mismatches}"
  if mismatches != 0 || positive == 0 then throw (IO.userError "projection check")
