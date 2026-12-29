import Mochi.Foot.RetryKeys
import Mochi.Foot.ReportRead
namespace Mochi.Foot.ReportRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem lineOpIds_atKey (es : List CEdit) (k : String) (ks : List String) :
    (FState.lineOpsAt es (k::ks)).map (·.1) = (atKey es (k::ks)).map (·.id) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | tree i r => simpa [FState.lineOpsAt,atKey,CEdit.key] using ih
    | line k' ks' i r =>
      by_cases h : k'::ks' = k::ks
      · have hk : k' = k ∧ ks' = ks := List.cons.inj h
        rcases hk with ⟨rfl,rfl⟩
        simpa only [FState.lineOpsAt,atKey,List.filterMap_cons,List.filter_cons,CEdit.key,beq_self_eq_true,Bool.true_eq,ite_true,List.map_cons,CEdit.id] using congrArg (List.cons i) ih
      · have hk : ¬(k' = k ∧ ks' = ks) := by simpa only [List.cons.injEq] using h
        simpa only [FState.lineOpsAt,atKey,List.filterMap_cons,List.filter_cons,CEdit.key,if_neg hk,beq_eq_false_iff_ne.2 h,Bool.false_eq_true,ite_false] using ih

def idsKeys (cache : KeyCache) (R : Rd) (i : ChangeId) (p : Path) : List Nat :=
  ((readKeysCache R.obj cache i).map fun m =>
    match p with | [] => m.tree.map (·.id) | k::ks => m.lines.getD (k::ks) []).getD []

theorem idsKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : idsKeys cache R = ids R := by
  funext i p
  rw [idsKeys,KeyCache.read_eq cache R h]
  cases ho : R.obj i with
  | none => simp [ids,ho]
  | some o =>
    cases p with
    | nil => simp only [ids,changeKeys,ho,Option.map_some,Option.getD_some]
    | cons k ks => simp only [Option.map_some,Option.getD_some,changeKeys,groupLineIds_getD,lineOpIds_atKey,ids,ho]

def baseKeys (cache : KeyCache) (R : Rd) (i : ChangeId) (p : Path) : List Nat :=
  sortIds (((R.anc i).getD {}).toList.flatMap fun c => idsKeys cache R c p)

theorem baseKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : baseKeys cache R = base R := by
  funext i p
  simp only [baseKeys,base,idsKeys_eq cache R h] <;> rfl

def changeKeysRead (cache : KeyCache) (R : Rd) (cid : ChangeId) : Option (Change Mochi.Impl.R) :=
  (R.obj cid).map fun o => ⟨o.id,o.deps,expandEditsF (baseKeys cache R o.id) ∅ o.edits,o.reads,o.info⟩

theorem changeKeysRead_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) :
    changeKeysRead cache R = change R := by
  funext cid
  simp only [changeKeysRead,change,expand,baseKeys_eq cache R h] <;> rfl

def linKeys (cache : KeyCache) (R : Rd) : Array Bool :=
  (R.main.toList.foldl (fun (p : List ChangeId × Array Bool) i =>
    (i :: p.1.filter (fun h => !(cachedDeps cache R i).contains h),
     p.2.push (p.1.all fun h => (cachedDeps cache R i).contains h))) ([], #[])).2

theorem linKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : linKeys cache R = lin R := by
  rw [linKeys,cachedDeps_eq cache R h]
  rfl

def indexKeys (cache : KeyCache) (R : Rd) : HotL :=
  let spos := (R.storeOrder.toList.zipIdx).foldl (fun m (i,k) => m.insert i k) ({} : Std.HashMap ChangeId Nat)
  let mpos := (R.main.toList.zipIdx).foldl (fun m (i,k) => m.insert i k) ({} : Std.HashMap ChangeId Nat)
  ⟨R.writers,fun i => spos.getD i 0,fun i => mpos.getD i 0,linKeys cache R⟩

theorem indexKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : indexKeys cache R = index R := by
  rw [indexKeys,linKeys_eq cache R h]
  rfl

def staleKeys (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  let X := indexKeys cache R
  let M := R.main.toList.dropLast
  match c.deps with
  | [f] =>
    let k := X.mpos f
    if M[k]? = some f ∧ X.lin[k]? = some true then
      staleByH (fun i => (R.obj i).map Mochi.Forge.Thin.expandT) R.writers
        (fun i => if i = c.id then none else some (X.mpos i)) X.spos (k+1) (Mochi.Forge.Thin.thin c)
    else staleIx R M X.spos (Mochi.Forge.Thin.thin c)
  | _ => staleIx R M X.spos (Mochi.Forge.Thin.thin c)

theorem staleKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : staleKeys cache R = stale R := by
  funext c
  simp only [staleKeys,stale,indexKeys_eq cache R h] <;> rfl

/-- **The baseline kept under a stable name** (POLICY-A; Kiran 2026-12-28,
conditional certify, approved 2026-12-29). -/
def staleKeys_stock (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) : List (ChangeId × List Path) :=
  let X := indexKeys cache R
  let M := R.main.toList.dropLast
  match c.deps with
  | [f] =>
    let k := X.mpos f
    if M[k]? = some f ∧ X.lin[k]? = some true then
      staleByH (fun i => (R.obj i).map Mochi.Forge.Thin.expandT) R.writers
        (fun i => if i = c.id then none else some (X.mpos i)) X.spos (k+1) (Mochi.Forge.Thin.thin c)
    else staleF R M (Mochi.Forge.Thin.thin c)
  | _ => staleF R M (Mochi.Forge.Thin.thin c)

theorem staleKeys_eq_stock (cache : KeyCache) (R : Rd) (st : FState) (hR : R.Agrees st)
    (I : st.Inv) (c : Change Mochi.Impl.R) : staleKeys cache R c = staleKeys_stock cache R c := by
  unfold staleKeys staleKeys_stock
  -- `indexKeys` and `index` build `spos` from the same expression, so the
  -- fallback's ordering needs no `cache.Valid R`; only `lin` differs, and that
  -- is in the branch this leaves alone.
  rcases c.deps with _ | ⟨f, _ | ⟨g, l⟩⟩ <;>
    simp only [show (indexKeys cache R).spos = (index R).spos from rfl, staleIx_eq I hR] <;> rfl

def reportKeys (cache : KeyCache) (R : Rd) (cid : ChangeId) : Except String (Change Mochi.Impl.R × Report) :=
  if R.main.toList.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match changeKeysRead cache R cid with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := staleKeys cache R c
    let cf := (keys c).filter fun p => !clean R p
    .ok (c,⟨flagList (!sb.isEmpty) (!cf.isEmpty),sb,cf⟩)

theorem reportKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : reportKeys cache R = report R := by
  funext cid
  simp only [reportKeys,report,changeKeysRead_eq cache R h,staleKeys_eq cache R h] <;> rfl

#print axioms reportKeys_eq
end Mochi.Foot.ReportRd
