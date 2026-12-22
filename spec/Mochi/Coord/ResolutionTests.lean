import Mochi.Coord.Resolution

namespace Mochi.Coord.ResolutionTests
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot
open Mochi.Forge.Json (J)

private def line (kind ws : String) (n : Nat) (extra : List (String × J) := []) : String :=
  String.ofList (J.obj ([("event",.str kind),("workspace",.str ws),("change",.num n)] ++ extra)).enc ++ "\n"

private def audit : String :=
  line "land" "left" 1 ++ line "land" "left" 2 ++ line "land" "right" 3 ++
  line "resolve" "owner" 4 [("ids",strings ["F1"]), ("resolved",strings ["F1"])]

private def it : Item :=
  ⟨"L3",false,.obj [("flags",strings ["conflicted"]),("workspace",.str "alias")],[]⟩

private def file (s : String) : Workspace := [(["p"],s.toUTF8.toList)]

private def fixture : Except String FState := do
  let (a,_) ← ({} : FState).doSnapshot (file "base") none "left" "base" []
  let (b,_) ← a.doSnapshot (file "left") none "left" "first" []
  let (pending,_) ← b.doSnapshot (file "right") (some 1) "alias" "second" []
  let some clash := pending.land 3 | throw "land failed"
  let (resolved,_) ← clash.doSnapshot (file "right") none "owner" "resolve F1" []
  return resolved

private def checks : Except String (List Bool) := do
  let st ← fixture
  let R := Rd.ofState st
  let rs := receipts R audit
  let ask := fun ws ids => ({op := "status", ids := ids, ws := ws, json := true} : Request)
  let response := fun ws ids => already R [it] rs audit (ask ws ids) ids
  let r := response "right" ["L3"]
  let missing := response "left" ["F1"]
  let proof := audit ++ line "p4" "right" 3 [("dropped",.arr [.obj
    [("path",.str "p"),("theorem",.str "example")]])]
  let p4 := already R [it] rs proof (ask "right" ["L3"]) ["L3"]
  let multi := already R [it] (⟨2,["F99"]⟩ :: rs) audit (ask "right" ["F1","F99"]) ["F1","F99"]
  return [
    rs.map Receipt.change == [4],
    resolver R [it] rs "L3" == some 4,
    resolver R [it] [⟨4,["F1"]⟩,⟨2,["F1"]⟩] "F1" == some 4,
    resolver R [it] [⟨2,["F1"]⟩,⟨4,["F1"]⟩] "F1" == some 4,
    resolver {R with main := #[1,4,2,3]} [it] [⟨2,["F1"]⟩,⟨4,["F1"]⟩] "F1" == some 2,
    (receipts R (audit.replace "owner" "wrong")).isEmpty,
    origins R [1,2] rs "F1" 4 == [2],
    (origins R [1,2] (⟨2,["F1"]⟩ :: rs) "F1" 4).isEmpty,
    r.code == 0 && r.body.contains "\"original_changes\":[3]",
    missing.code == 5 && missing.body.contains "uncertain",
    (response "alias" ["L3"]).code == 5,
    p4.code == 5 && p4.body.contains "example",
    multi.code == 5 && multi.body.contains "No matching original landing for F99",
    (already R [{it with isOpen := true}] rs audit (ask "right" ["F1"]) ["F1"]).code == 5]

#guard checks.toOption == some (List.replicate 14 true)

/-- The same lost edit, before and after someone else lands over the resolution. -/
private def inspected : Except String (List Bool) := do
  let st ← fixture
  let (moved,_) ← st.doSnapshot (file "base") none "late" "undo" []
  let ask := fun (s : FState) op ws ids =>
    let R := Rd.ofState s
    already R [it] (receipts R audit) audit {op := op, ids := ids, ws := ws, json := true} ids
  let kept := ask st "inspect" "right" ["L3"]
  let later := ask moved "inspect" "right" ["L3"]
  let lost := ask st "inspect" "left" ["F1"]
  let plain := ask moved "status" "right" ["L3"]
  return [
    kept.code == 0 && kept.body.contains "\"handoff\":[{\"change\":4,\"workspace\":\"owner\",\"ids\":[\"L3\"]",
    kept.body.contains "\"landed_after\":0" && kept.body.contains "\"changed_after\":[]",
    -- Head lost the edit, the resolution did not.
    later.code == 5 && later.body.contains "\"landed_after\":1",
    later.body.contains "\"changed_after\":[\"p\"]",
    (atResolution (Rd.ofState moved) 4 3).map (·.status) == [.preserved],
    (Reconcile.fromLanding (Rd.ofState moved) 3).map (·.status) == [.missing],
    -- The resolution itself dropped this one.
    lost.code == 5 && lost.body.contains "\"changed_after\":[]",
    (atResolution (Rd.ofState st) 4 2).all (·.status != .preserved),
    -- Other operations are unchanged.
    plain.code == 5 && !plain.body.contains "handoff" && !plain.body.contains "inspect"]

#guard inspected.toOption == some (List.replicate 9 true)

private def pair (x y : String) : Workspace :=
  [(["x"],x.toUTF8.toList), (["y"],y.toUTF8.toList)]

private def branch (st : FState) (name x y : String) : Except String FState := do
  let (pending,_) ← st.doSnapshot (pair x y) (some 1) name "edit" []
  let some next := pending.land st.nextChange | throw "cannot land branch"
  return next

-- E closes two unrelated conflicts in one change. B's preserved edit to x
-- must not satisfy D's lost edit to y, even when requesting both ids.
private def independent : Except String Bool := do
  let (base,_) ← ({} : FState).doSnapshot (pair "base\n" "base\n") none "init" "base" []
  let some ix := Reconcile.index (readView (Rd.ofState base) 1) | throw "tree"
  let some (x,_) := ix.byPath[["x"]]? | throw "missing x"
  let some (y,_) := ix.byPath[["y"]]? | throw "missing y"
  let a ← branch base "A" "A" "base\n"
  let b ← branch a "B" "B" "base\n"
  let c ← branch b "C" "base\n" "C"
  let d ← branch c "D" "base\n" "D"
  let ids := [s!"F{x}", s!"F{y}", "L3", "L5"]
  let (e,_) ← d.doSnapshot (pair "B" "base\n") none "E" ("resolve " ++ " ".intercalate ids) []
  let events := line "land" "A" 2 ++ line "land" "B" 3 ++ line "land" "C" 4 ++
    line "land" "D" 5 ++ line "resolve" "E" 6 [("ids",strings ids),("resolved",strings ids)]
  let R := Rd.ofState e
  let rs := receipts R events
  let ask := fun ws requested =>
    already R [] rs events {op := "status", ids := requested, ws := ws, json := true}
      requested (some 6)
  let unrelated := ask "B" ["L5"]
  return (ask "B" ["L3"]).code == 0 && (ask "B" [s!"F{x}"]).code == 0 &&
    unrelated.code == 5 && unrelated.body.contains "\"original_changes\":[]" &&
    unrelated.body.contains "\"replayed_change\":6" &&
    (ask "B" [s!"F{y}"]).code == 5 && (ask "B" ["L3","L5"]).code == 5 &&
    (ask "D" ["L5"]).body.contains "missing" &&
    origins R [2,3,4,5] rs "L3" 6 == [2,3] && origins R [2,3,4,5] rs "L5" 6 == [4,5]

#guard independent.toOption == some true

end Mochi.Coord.ResolutionTests
