import Mochi.Hot.ResolveReach
import Mochi.Hot.StaleUnseen

/-! Reports used by resolve read the change's identity, keys, reads and raw
operations. Preserve the report while leaving operation pasts compact. -/
namespace Mochi.Impl.Agent.ResolveThin
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

 theorem thinE_twice (e : Edit R) : Forge.Thin.thinE (Forge.Thin.thinE e) = Forge.Thin.thinE e := by
  obtain ⟨p, o⟩ := e
  cases p <;> rfl

theorem thin_twice (c : Change R) : Forge.Thin.thin (Forge.Thin.thin c) = Forge.Thin.thin c := by
  simp only [Forge.Thin.thin, List.map_map, Function.comp_def, thinE_twice]

/-- Build the large writers index only in the branch that reads it. -/
def stale (st : FState) (c : Change R) : List (ChangeId × List Path) :=
  let M := (mainOf st).dropLast
  match c.deps with
  | [f] =>
    let mp := mainPos st
    let k := mp.getD f 0
    if M[k]? = some f ∧ (linBits st)[k]? = some true then
      let ix := writersIx st
      let sp := storePos st
      staleByH (ixGet st) (fun p => ix.getD p [])
        (fun i => if i = c.id then none else some (mp.getD i 0))
        (fun i => sp.getD i 0) (k + 1) (Forge.Thin.thin c)
    else staleIxH st (Forge.Thin.thin c)
  | _ => staleIxH st (Forge.Thin.thin c)

/-- **The baseline kept under a stable name** (POLICY-A; Kiran 2026-12-28,
conditional certify, approved 2026-12-29). -/
def stale_stock (st : FState) (c : Change R) : List (ChangeId × List Path) :=
  let M := (mainOf st).dropLast
  match c.deps with
  | [f] =>
    let mp := mainPos st
    let k := mp.getD f 0
    if M[k]? = some f ∧ (linBits st)[k]? = some true then
      let ix := writersIx st
      let sp := storePos st
      staleByH (ixGet st) (fun p => ix.getD p [])
        (fun i => if i = c.id then none else some (mp.getD i 0))
        (fun i => sp.getD i 0) (k + 1) (Forge.Thin.thin c)
    else ResolveReach.staleMemo (Forge.Thin.storeOfT st) M (Forge.Thin.thin c)
  | _ => ResolveReach.staleMemo (Forge.Thin.storeOfT st) M (Forge.Thin.thin c)

theorem stale_eq_stock (st : FState) (I : st.Inv) (c : Change R) :
    stale st c = stale_stock st c := by
  unfold stale stale_stock
  rcases c.deps with _ | ⟨f, _ | ⟨g, l⟩⟩ <;>
    simp only [staleIxH_eq I, ResolveReach.staleMemo_eq] <;> rfl

theorem stale_eq (st : FState) (c : Change R) :
    stale st c = ResolveReach.staleHMemo st (HotIx.build st) c := rfl

theorem stale_thin (st : FState) (c : Change R) : stale st (Forge.Thin.thin c) = stale st c := by
  unfold stale
  simp only [thin_deps, thin_id, thin_twice]
  rfl

theorem keys_thin_c (c : Change R) : keys (Forge.Thin.thin c) = keys c := by
  unfold keys
  rw [Forge.Thin.writes_thin]

def change (st : FState) (cid : ChangeId) : Option (Change R) :=
  ((st.storeOrder.toList.filterMap fun i => st.changes[i]?).find? (·.id == cid)).map Forge.Thin.expandT

theorem change_eq (st : FState) (cid : ChangeId) :
    change st cid = (changeOf st cid).map Forge.Thin.thin := by
  unfold change changeOf
  rw [Option.map_map]
  congr 1
  funext o
  exact Forge.Thin.expandT_eq st o

/-- Same report, with its returned change thinned before expansion. -/
def report (st : FState) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  let M := mainOf st
  if M.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match change st cid with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := stale st c
    let cf := (keys c).filter fun p => !headClean st p
    .ok (st, c, ⟨flagList (!sb.isEmpty) (!cf.isEmpty), sb, cf⟩)

theorem report_eq (st : FState) (cid : ChangeId) :
    report st cid = (ResolveReach.report st (HotIx.build st) cid).map
      (fun (st, c, r) => (st, Forge.Thin.thin c, r)) := by
  unfold report ResolveReach.report
  dsimp only
  by_cases hh : (mainOf st).getLast? ≠ some cid
  · simp only [if_pos hh]; rfl
  · simp only [hh, ↓reduceIte]
    rw [change_eq]
    cases hc : changeOf st cid with
    | none => rfl
    | some c =>
      simp only [Option.map_some, stale_thin, stale_eq, keys_thin_c]
      rfl

def lastRow (st : FState) (k : Nat) : List Flag :=
  match (mainOf st)[k]? with
  | some cid =>
    match report st cid with
    | .ok (_, _, r) => r.flags
    | .error _ => stepFlags (storeOf st) (mainOf st) k
  | none => stepFlags (storeOf st) (mainOf st) k

theorem lastRow_eq (st : FState) (k : Nat) : lastRow st k = ResolveReach.lastRow st k := by
  unfold lastRow ResolveReach.lastRow
  cases hm : (mainOf st)[k]? with
  | none => rfl
  | some cid =>
    dsimp only
    rw [report_eq]
    cases hr : ResolveReach.report st (HotIx.build st) cid with
    | error e => rfl
    | ok v => obtain ⟨s, c, r⟩ := v; rfl

def extendRows (st : FState) (m : Nat) (rows : List (ChangeId × List Flag)) :
    List (ChangeId × List Flag) :=
  rows ++ (((mainOf st).drop m).zipIdx m).flatMap fun (i, k) =>
    rowOf i (if k + 1 = (mainOf st).length then lastRow st k else stepFlags (storeOf st) (mainOf st) k)

theorem extendRows_eq (st : FState) (m : Nat) (rows : List (ChangeId × List Flag)) :
    extendRows st m rows = Agent.extendRows st m rows := by
  rw [← ResolveReach.extendRows_eq]
  simp only [extendRows, ResolveReach.extendRows, lastRow_eq]

#print axioms report_eq
#print axioms extendRows_eq
end Mochi.Impl.Agent.ResolveThin
