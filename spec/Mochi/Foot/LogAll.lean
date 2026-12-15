import Mochi.Foot.LocalLog

/-! CLI log keeps every change, including internal merges. The forge's folded
history and its existing statements remain unchanged. -/
namespace Mochi.Foot.LogAll
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

def row (landed : ChangeId → Bool) (o : CObj) : Repo.ChangeInfo :=
  ⟨o.id, o.deps, (o.edits.map LogF.cpath).eraseDups,
    o.info.agent, o.info.intent, landed o.id⟩

def rowsObjects (os : List CObj) (main : List ChangeId) : List Repo.ChangeInfo :=
  let landed := Std.HashSet.ofList main
  os.map (row landed.contains)

theorem row_eq (main : List ChangeId) (o : CObj) :
    row (Std.HashSet.ofList main).contains o = Repo.ChangeInfo.of main (Thin.expandT o) := by
  have hw : o.edits.map LogF.cpath = (Thin.expandT o).writes := by
    simp only [Change.writes, Thin.expandT, List.map_map]
    congr 1
    funext e
    exact (LogF.thinEdit_path e).symm
  simp only [row, Repo.ChangeInfo.of, LogF.contains_ofList_iff, hw]
  rfl

theorem rowsObjects_eq (os : List CObj) (main : List ChangeId) :
    rowsObjects os main = (os.map Thin.expandT).map (Repo.ChangeInfo.of main) := by
  simp only [rowsObjects, List.map_map]
  apply List.map_congr_left
  intro o _
  exact row_eq main o

/-- In particular, no merge predicate filters the rows or rewrites dependencies. -/
theorem row_mem (os : List CObj) (main : List ChangeId) (o : CObj) (h : o ∈ os) :
    Repo.ChangeInfo.of main (Thin.expandT o) ∈ rowsObjects os main := by
  rw [← row_eq]
  exact List.mem_map.mpr ⟨o, h, rfl⟩

def rowsRd (R : Rd) : List Repo.ChangeInfo :=
  let landed := Std.HashSet.ofList R.main.toList
  R.storeOrder.toList.filterMap fun i => (R.obj i).map (row landed.contains)

theorem rowsRd_objects (R : Rd) :
    rowsRd R = rowsObjects (CliReadRd.objects R) R.main.toList := by
  simp only [rowsRd, rowsObjects, CliReadRd.objects, List.map_filterMap]

theorem rowsRd_eq {R : Rd} {st : FState} (h : R.Agrees st) :
    rowsRd R = rowsObjects (LogF.objsOf st) st.main.toList := by
  rw [rowsRd_objects, CliReadRd.objects_eq h, h.main]

def textObjects (os : List CObj) (main : List ChangeId) (n : Nat) : String :=
  let landed := Std.HashSet.ofList main
  String.join (((os.filter fun o => landed.contains o.id).reverse.take n).map
    fun o => CliLoaded.objectLine o ++ "\n")

theorem textObjects_eq (os : List CObj) (main : List ChangeId) (n : Nat) :
    textObjects os main n = CliTyped.logText n (rowsObjects os main) := by
  simp only [textObjects, CliTyped.logText, rowsObjects, List.filter_map,
    List.map_reverse, List.map_take, List.map_map, Function.comp_def,
    row, CliLoaded.objectLine, CliTyped.line]
  rfl

/-- Read only the requested newest landed rows, without building every path list. -/
def textRd (R : Rd) (n : Nat) : String :=
  let landed := Std.HashSet.ofList R.main.toList
  String.join (CliReadRd.takeMap (fun i => do
    let o ← R.obj i
    if landed.contains o.id then some (CliLoaded.objectLine o ++ "\n") else none)
    n R.storeOrder.toList.reverse)

theorem textRd_objects (R : Rd) (n : Nat) :
    textRd R n = textObjects (CliReadRd.objects R) R.main.toList n := by
  simp only [textRd, CliReadRd.takeMap_eq, List.filterMap_reverse,
    CliReadRd.filterMap_select, textObjects, CliReadRd.objects,
    List.map_take, List.map_reverse]

def body (json : Bool) (n : Nat) (st : FState) : String :=
  if json then Wire.encode (.changes (rowsObjects (LogF.objsOf st) st.main.toList)) ++ "\n"
  else Mochi.Remote.CliRead.displayLog (textObjects (LogF.objsOf st) st.main.toList n)

def bodyRd (json : Bool) (n : Nat) (R : Rd) : String :=
  if json then Wire.encode (.changes (rowsRd R)) ++ "\n"
  else Mochi.Remote.CliRead.displayLog (textRd R n)

theorem bodyRd_eq {R : Rd} {st : FState} (h : R.Agrees st) (json : Bool) (n : Nat) :
    bodyRd json n R = body json n st := by
  cases json <;> simp only [bodyRd, body, Bool.false_eq_true, ite_false, ite_true,
    rowsRd_eq h, textRd_objects, CliReadRd.objects_eq h, h.main]

/-- Existing unfiltered change metadata, rendered with the existing CLI renderer. -/
def reference (json : Bool) (n : Nat) (src : Repo.Src) : String :=
  let rs := src.store.map (Repo.ChangeInfo.of src.main)
  if json then Wire.encode (.changes rs) ++ "\n"
  else Mochi.Remote.CliRead.displayLog (CliTyped.logText n rs)

theorem body_reference (json : Bool) (n : Nat) (st : FState) :
    body json n st = reference json n (Thin.srcOfT st) := by
  cases json <;> simp only [body, reference, Thin.srcOfT,
    Bool.false_eq_true, ite_false, ite_true, textObjects_eq,
    rowsObjects_eq, LogF.storeOfT_objs]

def reply (json : Bool) (n : Nat) (st : Except String FState) : ByteArray :=
  match st with
  | .error _ => Mochi.Remote.responseB 503 "text/plain" "the store is not loaded\n".toUTF8
  | .ok st => Mochi.Remote.responseB 200 (if json then "application/json" else "application/octet-stream")
      (body json n st).toUTF8

def replyRd (json : Bool) (n : Nat) (R : Rd) : ByteArray :=
  Mochi.Remote.responseB 200 (if json then "application/json" else "application/octet-stream")
    (bodyRd json n R).toUTF8

theorem replyRd_eq {R : Rd} {st : FState} (h : R.Agrees st) (json : Bool) (n : Nat) :
    replyRd json n R = reply json n (.ok st) := by
  simp only [replyRd, reply, bodyRd_eq h]

#print axioms row_mem
#print axioms body_reference
#print axioms bodyRd_eq
#print axioms replyRd_eq
end Mochi.Foot.LogAll
