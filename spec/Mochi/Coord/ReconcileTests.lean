import Mochi.Coord.Reconcile

/-! Run with `lake env lean Mochi/Coord/ReconcileTests.lean`. -/
namespace Mochi.Coord.Reconcile.Tests
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot

private def bytes (s : String) : Bytes := s.toUTF8.toList

private def text (s : String) : File := some (.file, bytes s)

private def status (x y z : String) : Status :=
  (verdict (text x) (text y) (text z)).1

#guard status "a\nb" "a\nx\nb" "a\nx\nb\nc" == .preserved
#guard status "a\nb" "a\nx\nb" "a\nb\nx" == .uncertain
#guard status "a\nb" "a\nx\nb" "a\nx\nb\nx" == .uncertain
#guard status "a\nb" "a\nx\nb" "a\nb" == .missing
#guard status "a\nb\nc" "a\nx\nc" "a\nx\nc\nd" == .preserved
#guard status "a\nb\nc" "a\nc" "a\nc\nd" == .preserved
#guard status "a\nb\nc" "a\nc" "a\nc\nb" == .uncertain
#guard status "a\nb\nc" "x\nb\ny" "x\nb\nc" == .uncertain
#guard status "a\nb" "a\nx\nb" "a\nx\ny\nb" == .uncertain
#guard status "a" "a\n" "a" == .missing
#guard !allPreserved []

private def possibilities : List File :=
  none :: [Tree.Kind.file,.link,.exe].flatMap fun k =>
    [[], [0], [255], [97], [97,10], [10,97], [97,10,98]].map fun b => some (k,b)

-- Sum over absence, empty files, NUL, invalid UTF-8, executable and symlink.
-- A no-op can never stand in for a real change in any of those dimensions.
#guard possibilities.all fun a => possibilities.all fun b =>
  decide (a = b) || ((verdict a b b).1 == .preserved && (verdict a b a).1 == .missing)

private def ws (x : String) : WorkspaceB := [(["p"],x.toUTF8)]

#guard (run (ws "a") (ws "b") (ws "b") [["p"]]).map Row.status == [.uncertain]
#guard (run (ws "a") (ws "b") (ws "a") []).all fun r =>
  r.status == .missing && r.intended.contains "+b" && r.delta.contains "-a"
#guard (run (ws "a") [] [] []).map Row.status == [.preserved]
#guard (run [] (ws "") [] []).map Row.status == [.missing]
#guard !allPreserved (run (ws "a") (ws "a") (ws "a") [])

/-! Build genuine compact objects and read their numbered snapshots. -/
private def land (st : FState) (files : Workspace) : Except String FState := do
  let (next,_) ← st.doSnapshot files none "agent" "test" []
  return next

private def history : Except String Bool := do
  let a ← land {} [(["p"], bytes "a\nb"), (["old"], [])]
  let b ← land a [(["p"], bytes "a\nx\nb"), (["new"], [])]
  let c ← land b [(["p"], bytes "a\nx\nb\nc"), (["new"], [])]
  let d ← land c [(["p"], bytes "a\nb"), (["old"], [])]
  let rows := fromLanding (Rd.ofState c) 2
  let reverted := fromLanding (Rd.ofState d) 2
  return allPreserved (fromLanding (Rd.ofState a) 1) &&
    rows.length == 3 && allPreserved rows &&
    reverted.length == 3 && reverted.all (·.status == .missing) &&
    !allPreserved (fromLanding (Rd.ofState d) 42)

#guard history.toOption == some true

private def modes : Except String Bool := do
  let a ← land {} [(["p"], bytes "a")]
  let (b,_) ← a.doChmods [(1, .root, "p", .exe)] "agent" "test"
  let (c,_) ← b.doChmods [(1, .root, "p", .file)] "other" "test"
  let rows := fromLanding (Rd.ofState c) 2
  return allPreserved (fromLanding (Rd.ofState b) 2) &&
    rows.map Row.status == [.missing] && rows.all (fun r => r.delta.contains "exe")

#guard modes.toOption == some true

#guard !allPreserved (run (ws "a") (ws "b") (ws "b" ++ ws "a") [])
#guard !allPreserved (run (ws "a") (ws "b" ++ ws "a") (ws "b") [])

-- Two concurrent authors and an actual replacement of the conflicted inode.
-- Resolve either way. Each author must still be compared to the original base.
private def concurrent : Except String Bool := do
  let a ← land {} [(["p"], bytes "base")]
  let b ← land a [(["p"], bytes "left")]
  let (pending,_) ← b.doSnapshot [(["p"], bytes "right")] (some 1) "other" "test" []
  let some clash := pending.land 3 | throw "land failed"
  let resolved ← land clash [(["p"], bytes "left")]
  let dropped ← land clash [(["p"], bytes "base")]
  let statuses := fun st n => (fromLanding (Rd.ofState st) n).map Row.status
  return statuses clash 2 == [.uncertain] && statuses clash 3 == [.uncertain] &&
    statuses resolved 2 == [.preserved] && statuses resolved 3 == [.uncertain] &&
    statuses dropped 2 == [.missing] && statuses dropped 3 == [.missing] &&
    statuses resolved 4 == [.uncertain]

#guard concurrent.toOption == some true

private def companion : Except String Bool := do
  let a ← land {} [(["p"], bytes "a")]
  let b ← land a [(["p"], bytes "b")]
  let (c,_) ← b.doChmods [(1,.root,"p",.exe)] "agent" "test (file modes)"
  let (d,_) ← c.doChmods [(1,.root,"p",.file)] "other" "undo"
  return allPreserved (fromLanding (Rd.ofState c) 2) &&
    !allPreserved (fromLanding (Rd.ofState d) 2)

#guard companion.toOption == some true

end Mochi.Coord.Reconcile.Tests
