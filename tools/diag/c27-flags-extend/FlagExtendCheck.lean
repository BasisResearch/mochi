import FlagMemoBaseline
import Mochi.Hot.StaleUnseen
import Mochi.Hot.ResolveThin
import Mochi.Impl.Fast.LoadB

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent

def makeObj (id : Nat) (deps : List Nat) (reads writes : List Path) : CObj :=
  ⟨id, deps, reads, ⟨"flags-test", ""⟩,
    writes.map (fun p => match p with
      | [] => .tree id (.mk .root "f" .file)
      | h :: t => .line h t id (.ins .start .stop)), [(id, "x".toUTF8)]⟩

def fixture : ByteArray × ByteArray := Id.run do
  let os : List CObj := [
    ⟨1, [], [], ⟨"setup", "tree"⟩, [.tree 1 (.mk .root "f.txt" .file)], []⟩,
    ⟨2, [1], [fileKey 1], ⟨"alice", "edit"⟩,
      [.line "f" ["1"] 2 (.ins .start .stop)], [(2, "alice".toUTF8)]⟩,
    ⟨3, [1], [fileKey 1], ⟨"bob", "concurrent"⟩,
      [.line "f" ["1"] 3 (.ins .start .stop)], [(3, "bob".toUTF8)]⟩]
  return ((os.flatMap fun o => frame (cobjC.enc o)).toByteArray,
    (writeRecords Codec.bytes (os.flatMap fun o => [.submit (objHash (cobjC.enc o)), .land o.id])).toByteArray)

def main : IO Unit := do
  let p : Path := ["f", "1"]
  let q : Path := ["f", "01"]
  let r : Path := ["odd", "λ"]
  let depSets := [[], [1], [2], [1,2], [1,1], [9], [0]]
  let readSets := [[], [p], [p,p], [q,p,q], [[],p], [r,q], [p,r,p], [[],[],r]]
  let writeSets := [[], [p], [p,p,q], [[],r]]
  let mains := [[], [1], [2,1], [1,2,1], [0,9], [3,2,1]]
  let a := Forge.Thin.expandT (makeObj 1 [] [] [p,p,q])
  let b := Forge.Thin.expandT (makeObj 2 [1] [] [q,r])
  let loop := Forge.Thin.expandT (makeObj 1 [2] [] [[],r])
  let stores := [[a,b], [b,a,a], [loop,b,a]]
  let mut cases := 0
  for S in stores do
    for M in mains do
      for deps in depSets do
        for rd in readSets do
          for wr in writeSets do
            for id in [0,1,2,3,9] do
              let c := Forge.Thin.expandT (makeObj id deps rd wr)
              let before := FlagMemoBaseline.memo S M c
              let after := StaleUnseen.memo S M c
              unless decide (before = after) do
                throw (IO.userError s!"memo mismatch case={cases} id={id} M={M} deps={deps}")
              cases := cases + 1
  let (ob, lb) := fixture
  let .ok st := FState.loadB ob lb | throw (IO.userError "valid fixture must load")
  let states := [(default : FState), st,
    {st with main := #[]}, {st with main := #[3,1,2]}, {st with main := #[1,2,3,3]},
    {st with changes := st.changes.erase 3}, {st with storeOrder := #[3,2,1,1]},
    {st with main := #[1,2,999]}, {st with mainSet := {}}]
  let keeps : List (List (ChangeId × List Flag)) := [[], [(99,[.clean])],
    [(1,[.stale]),(1,[.conflicted])], [(3,[])]]
  let mut extensions := 0
  for s in states do
    for m in List.range (s.main.size+3) do
      for kept in keeps do
        let before := FlagMemoBaseline.rows s m kept
        let after := ResolveThin.extendRows s m kept
        unless decide (before = after) do
          throw (IO.userError s!"extension mismatch case={extensions} m={m}")
        extensions := extensions + 1
  let actual := ResolveThin.extendRows st 2 []
  unless !actual.isEmpty do throw (IO.userError "fixture needs a newly flagged row")
  IO.println s!"memo_cases {cases}; extension_cases {extensions}; newly_flagged {actual.length}; mismatches 0"
