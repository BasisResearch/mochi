import Mochi.Foot.ConflictStatus
import Mochi.Foot.RefreshConflictView

/-! A conflicted numbered base lacks a canonical compact dictionary.
Compute the full status with byte arrays, retaining the same first sides
and the same ordered list of conflicts. -/
namespace Mochi.Foot.IndexedConflictStatus
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open RefreshConflictView
set_option maxHeartbeats 2000000

/-- Reuse labels even if a merge prevents linear retreat. -/
def table (tab : Option TabI) (cache : KeyCache) (R : Rd) (n : Nat) : TabI :=
  match tab with
  | some t => if t.c == n then t else RefreshLabels.build cache R R t n
  | none => buildFlatTab R n

theorem table_exact {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (n : Nat) : LocalFlatRead.Exact R (table tab cache R n) := by
  unfold table
  cases tab with
  | none => exact LocalFlatRead.build_exact R n
  | some t =>
    have he := RefreshFlat.exact_of_OK I hr t (ht t rfl)
    dsimp only
    split
    · exact he
    · unfold RefreshLabels.build
      split
      · next h =>
        obtain ⟨hn,hc'⟩ := Bool.and_eq_true _ _ |>.mp h
        have flat (i f : Nat) :
            flatFileRd (TreeReadMap.reader id R) i f = flatFileRd R i f := by
          unfold flatFileRd readSnap
          cases h : R.main.contains i <;> simp only [TreeReadMap.reader,h,Bool.false_eq_true,
            ite_false,ite_true,TreeReadMap.get_fileKey] <;> rfl
        have he' : LocalFlatRead.Exact (TreeReadMap.reader id R) t := by
          intro f ids hf
          change flatFileRd (TreeReadMap.reader id R) t.c f = some ids
          rw [flat]
          exact he f ids hf
        have e : RefreshLabels.lookup cache R R t n = flatFileRd R n := by
          funext f
          unfold RefreshLabels.lookup
          cases hh : RefreshLabels.hit cache R t n f with
          | none => rfl
          | some ids =>
            rw [← flat, RefreshLabels.hit_eq hl I hr cache hc id t he' n hn hc' f ids hh]
        rw [e]
        exact LocalFlatRead.build_exact R n
      · exact LocalFlatRead.build_exact R n

def strict (t : TabI) (R : Rd) (n : Nat) : Option WorkspaceB :=
  let tops := (readSnap R n treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some tr =>
    let fs := (liveFiles tops tr).filter fun (_,p) => !p.contains ".mochi"
    (fs.mapM fun (x : Entry) =>
      (lines t R n x.1).map fun ls => (x.2, joinBA (ls.map Prod.snd))).map mkWorkspaceB

theorem strict_eq (t R) (ht : LocalFlatRead.Exact R t) (n : Nat) :
    strict t R n = readFilesB R n := by
  simp only [strict,readFilesB,lines_eq t R ht,SavedBasis.fileLines_readLines]
  rfl

def conflicts (t : TabI) (R : Rd) (n : Nat) : List (List String) :=
  ((entries R n).filter fun x => fileLinesNone (some t) R (some n) x.1).map Prod.snd

theorem conflicts_eq (t R) (ht : LocalFlatRead.Exact R t) (n : Nat) :
    conflicts t R n =
      let v := readView R n
      ((liveFiles v.tree (lenientTree v.tree)).filter fun (x : Entry) =>
        (v.lines x.1).isNone && !x.2.contains ".mochi").map Prod.snd := by
  simp only [conflicts,entries,List.filter_filter,fileLinesNone_eq,
    LocalFlatRead.lines_eq R t ht,readView,← readLinesA_eq,Option.isNone_map]
  congr 1

def actions (t : TabI) (cache : KeyCache) (R : Rd) (n : Nat)
    (j : Bool) (ws : String) (inp : InputB) : List Action :=
  let mine := mkWorkspaceB (inp.files.filter fun (p,_) => !p.contains ".mochi")
  match strict t R n with
  | some w => statusReport j ws n (wsDiffB mine w) []
  | none => statusReport j ws n (wsDiffB mine (files t R n (sides cache R).get)) (conflicts t R n)

theorem actions_eq {R : Rd} {st : FState} (I : st.Inv) (hr : R.Agrees st)
    (t : TabI) (ht : LocalFlatRead.Exact R t) (cache : KeyCache) (hc : cache.Valid R)
    (n j ws) (inp : InputB) (hb : Base.parse inp.base.toList = some (.change n))
    (hm : readMainHas R n = true) :
    actions t cache R n j ws inp = statusKeySidesMasked R j ws inp := by
  rw [← statusKeyB_eq_masked, statusKeyB_eq I hr]
  simp only [actions,strict_eq t R ht,statusB,hb,hm,Bool.not_true,Bool.false_eq_true,ite_false]
  cases hw : readFilesB R n with
  | some w => rfl
  | none =>
    have hv : viewFilesV (readView R n) = none := by rw [← readFilesB_eq,hw]; rfl
    have hbase : inp.toInput.base = inp.base.toList := by simp only [InputB.toInput, bl, BA.toList_eq]
    have hmine : (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")).toW =
        mkWorkspace (inp.toInput.files.filter fun (p,_) => !p.contains ".mochi") := by
      rw [mkWorkspaceB_toW]
      congr 1
      simp only [WorkspaceB.toW, InputB.toInput,List.filter_map,Function.comp_def,bl,BA.toList_eq]
    have hvw : (files t R n (sides cache R).get).toW = viewAnyV (readSides R) (readView R n) := by
      rw [sides_eq cache R hc,files_eq t R ht,RefreshRd.viewFilesAnyB_eq hr I,
        readView_eq hr I,funext (readSides_eq hr I)]
      rfl
    simp only [wsDiffB_eq,hmine,hvw,conflicts_eq t R ht,statusV,hbase,hb,hm,
      Bool.not_true,Bool.false_eq_true,ite_false,hv,statusReport]
    <;> rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (n : Nat) (j : Bool) (ws : String) (inp : InputB) : Plan :=
  let N := EverydayBasis.reader none tab cache R n
  actionsPlan (actions (table tab cache N n) cache N n j ws inp)

theorem plan_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (n j ws) (inp : InputB) (hb : Base.parse inp.base.toList = some (.change n))
    (hm : readMainHas R n = true) :
    plan tab cache R n j ws inp = ConflictStatus.plan tab cache R n j ws inp := by
  simp only [plan,ConflictStatus.plan,EverydayBasis.reader_eq hl I hr none tab cache hc,
    BasisPacket.basisReaderAt_eq hl I hr none cache hc,
    actions_eq I hr _ (table_exact hl I hr tab ht cache hc n) cache hc n j ws inp hb hm]

theorem machine_eq {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (D : StoreRd) (hD : D.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid D.reads)
    (n : Nat) (j : Bool) (ws : String) (inp : InputB)
    (hb : Base.parse inp.base.toList = some (.change n)) (hm : readMainHas D.reads n = true)
    (S : RdMachine.SnapF) (hr : S.rd = .ok D) (prov rows now) :
    plan tab cache D.reads n j ws inp =
      RdMachine.planKey prov rows now (.agent (.status ws j) inp) S := by
  rw [plan_eq hl I hD.reads tab ht cache hc n j ws inp hb hm]
  exact ConflictStatus.plan_eq hl I D hD tab cache hc n j ws inp S hr prov rows now

#print axioms plan_eq
#print axioms machine_eq
end Mochi.Foot.IndexedConflictStatus
