import Mochi.Foot.CheckoutNumbered

/-! Strict retry keeps the old missing/conflicted-view behavior while reading
accepted file lines from the certified flat table. -/
namespace Mochi.Foot.StrictRetryTab
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def view (tab : Option TabI) (R : Rd) (i : ChangeId) : Option WorkspaceB :=
  if R.main.contains i then readFilesTab tab R i else viewFilesRd R (R.snap i)

theorem lines_eq (R : Rd) (r : FRC) : readLinesA R r = fileLinesARd R r := by
  unfold readLinesA fileLinesARd readFlat
  rw [flatten_ops_only (readEnv R r.asLines.ops) ({ops := KeyEnv.buildMap R.op r.asLines.ops} : Env) r.asLines rfl]

theorem view_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (i : ChangeId) :
    view tab R i = viewFilesRd R (R.snap i) := by
  unfold view
  split
  · next h =>
    rw [readFilesTab_eq I hR tab ht,readFilesKeyB_eq I hR]
    simp only [readFilesB,viewFilesRd,readSnap,h,ite_true,lines_eq]
    rfl
  · rfl

def go (tab : Option TabI) (get : Nat → Option ChangeKeys) (R : Rd)
    (ag it : String) (b : Base) (W : WorkspaceB) : List ChangeId → Option (Option ChangeId)
  | [] => some none
  | i :: ids =>
    match get i with
    | none => go tab get R ag it b W ids
    | some m =>
      if m.info.agent == ag && m.info.intent == it && m.deps == baseDeps b then
        match view tab R i with
        | none => go tab get R ag it b W ids
        | some F =>
          if eqWB F W then some (some i)
          else if p4ShapeB F W then none
          else go tab get R ag it b W ids
      else go tab get R ag it b W ids

theorem go_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (get ag it b W ids) :
    go tab get R ag it b W ids = RetryRd.goKeys get R ag it b W ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih => simp only [go,RetryRd.goKeys,view_eq tab I hR ht,ih]; rfl

def find (tab : Option TabI) (cache : KeyCache) (R : Rd) (ag it : String) (b : Base) (files : WorkspaceB) :
    Option (Option ChangeId) :=
  go tab (readKeysCache R.obj cache) R ag it b (mkWorkspaceB files) R.main.toList

theorem find_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache ag it b files) :
    find tab cache R ag it b files = RetryRd.findKeys cache R ag it b files := by
  simp only [find,RetryRd.findKeys,go_eq tab I hR ht]

#print axioms lines_eq
#print axioms view_eq
#print axioms go_eq
#print axioms find_eq
end Mochi.Foot.StrictRetryTab
