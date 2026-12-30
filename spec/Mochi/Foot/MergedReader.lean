import Mochi.Foot.After
import Mochi.Impl.Fast.Proof.CliTwin
import Mochi.Foot.MergeObj

/-! A read-only synthetic merge, represented by per-key reader closures rather
than a materialized `landMap`. Operation order is retained exactly. -/
namespace Mochi.Foot.MergedReader
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- Canonical snapshots are unique at an *ordered* operation list. Equal sets
alone do not suffice: `FL.ops` retains insertion order. -/
theorem canon_ordered_unique {E : Env} {a b : FL}
    (ha : FL.Canon E a) (hb : FL.Canon E b) (h : a.ops = b.ops) : a = b := by
  exact ha.trans ((congrArg (fun ids => FL.apply E ids FL.empty) h).trans hb.symm)

namespace Counterexample
def env : Env :=
  ⟨(({} : Std.HashMap Nat COp).insert 1 ⟨1,.del 0,1,0⟩).insert 2 ⟨2,.del 0,2,0⟩,{}⟩
theorem wf : env.WF := by
  intro i o h
  simp only [env, Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i hi; cases h; exact beq_iff_eq.1 hi
  · split at h
    · rename_i hi; cases h; exact beq_iff_eq.1 hi
    · simp at h
def a := FL.apply env [1,2] FL.empty
def b := FL.apply env [2,1] FL.empty
theorem a_canon : FL.Canon env a := canon_apply wf (canon_empty env) _
theorem b_canon : FL.Canon env b := canon_apply wf (canon_empty env) _
theorem a_ops : a.ops = [1,2] := by
  simp [a, FL.apply, FL.empty, FL.step, FL.ops, env, Std.HashMap.getElem?_insert]
theorem b_ops : b.ops = [2,1] := by
  simp [b, FL.apply, FL.empty, FL.step, FL.ops, env, Std.HashMap.getElem?_insert]
theorem same_ids (x : Nat) : x ∈ a.ops ↔ x ∈ b.ops := by
  rw [a_ops,b_ops]; simp [or_comm]
theorem different : a ≠ b := by
  intro h
  have h' := congrArg FL.ops h
  rw [a_ops,b_ops] at h'
  contradiction
end Counterexample

def obj (R : Rd) (deps : List ChangeId) (n : String) : CObj :=
  ReplyRd.mergeOn R deps ⟨n,"merge heads"⟩

def hash (R : Rd) (deps : List ChangeId) (n : String) : Cli.Hash :=
  objHash (cobjC.enc (obj R deps n))

/-- No snapshot map is constructed. `landedOn.snap` answers just the requested
key, with the same right-associated joins as `FState.landMap`. -/
def reader (R : Rd) (deps : List ChangeId) (n : String) : Rd2 :=
  let hh := hash R deps n
  let R0 := { Rd2.ofRd R with hasObj := fun k => hh == k || R.hasObj k }
  (R0.submitted hh (obj R deps n)).landedOn R.nextChange deps

theorem apply_present (E : Env) (s : FL) (ids : List Nat)
    (h : ∀ i ∈ ids, s.has.contains i = true) : FL.apply E ids s = s := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change FL.apply E ids (if s.has.contains i then s else _) = s
    rw [if_pos (h i List.mem_cons_self)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem i hj))

/-- A common dependency graph needs no operation or ancestor lookup at all.
This also preserves malformed inputs: the old apply skips these very IDs. -/
def joinShared (R : Rd) (p : Path) (a b : FRC) : FRC :=
  match p with
  | [] => joinR R p a b
  | _ :: _ =>
      if b.asLines.ops.all a.asLines.has.contains then .lines a.asLines
      else joinR R p a b

theorem joinShared_eq (R : Rd) (p : Path) (a b : FRC) :
    joinShared R p a b = joinR R p a b := by
  cases p with
  | nil => rfl
  | cons k ks =>
    simp only [joinShared]
    split
    · rename_i h
      unfold joinR
      dsimp only
      split
      · rfl
      · rw [applyR, apply_present _ _ _ (List.all_eq_true.1 h)]
    · rfl

def mergeShared (R : Rd2) (p : Path) : List ChangeId → FRC
  | [] => FRC.empty p
  | [d] => R.snap d p
  | d :: ds => joinShared R.toRd p (R.snap d p) (mergeShared R p ds)

theorem mergeShared_eq (R : Rd2) (p : Path) : ∀ ds,
    mergeShared R p ds = mergeSnapsR R p ds
  | [] => rfl
  | [d] => rfl
  | d :: e :: ds => by
    simp only [mergeShared, mergeSnapsR, mergeShared_eq R p (e :: ds), joinShared_eq]

/-- A synthetic merge writes only the files it settles. At every other key avoid constructing
an environment just to apply the empty list; the same shortcut handles already present IDs. -/
def applyOwnShared (R : Rd2) (c : ChangeId) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => applyOwnR R c p X
  | _ :: _ =>
      if (R.lids c p).all X.asLines.has.contains then .lines X.asLines
      else applyOwnR R c p X

theorem applyOwnShared_eq (R : Rd2) (c : ChangeId) (p : Path) (X : FRC) :
    applyOwnShared R c p X = applyOwnR R c p X := by
  cases p with
  | nil => rfl
  | cons k ks =>
    simp only [applyOwnShared]
    split
    · rename_i h
      simp only [applyOwnR]
      rw [applyR, apply_present _ _ _ (List.all_eq_true.1 h)]
    · rfl

def landShared (R : Rd2) (c : ChangeId) (deps : List ChangeId) (p : Path) : FRC :=
  match deps with
  | [d] => if p ∈ R.wrt c then applyOwnShared R c p (R.snap d p) else R.snap d p
  | ds => applyOwnShared R c p (mergeShared R p ds)

theorem landShared_eq (R : Rd2) (c : ChangeId) (deps : List ChangeId) (p : Path) :
    landShared R c deps p = landMapR R c deps p := by
  cases deps with
  | nil => simp only [landShared, landMapR, mergeShared_eq, applyOwnShared_eq]
  | cons d ds => cases ds <;> simp only [landShared, landMapR, mergeShared_eq, applyOwnShared_eq]

def readerShared (R : Rd) (deps : List ChangeId) (n : String) : Rd2 :=
  let o := obj R deps n
  let hh := objHash (cobjC.enc o)
  let R0 := { Rd2.ofRd R with hasObj := fun k => hh == k || R.hasObj k }
  let R1 := R0.submitted hh o
  { R1.landedOn R.nextChange deps with
    snap := fun i p => if i = R.nextChange then landShared R1 R.nextChange deps p else R1.snap i p }

theorem landedShared_eq (R : Rd2) (c : ChangeId) (deps : List ChangeId) :
    { R.landedOn c deps with
      snap := fun i p => if i = c then landShared R c deps p else R.snap i p } =
      R.landedOn c deps := by
  have hs : (fun i p => if i = c then landShared R c deps p else R.snap i p) =
      (fun i p => if i = c then landMapR R c deps p else R.snap i p) := by
    funext i p
    simp only [landShared_eq]
  rw [hs]
  rfl

theorem readerShared_eq (R : Rd) (deps : List ChangeId) (n : String) :
    readerShared R deps n = reader R deps n := by
  unfold readerShared reader
  exact landedShared_eq _ _ _

/-- The bridge is installed before the view callers compile; changing joinR
alone would not change After's already compiled landMapR closure. -/
@[csimp] theorem reader_eq_shared : @reader = @readerShared := by
  funext R deps n
  exact (readerShared_eq R deps n).symm

theorem after_fresh (R : Rd) (deps : List ChangeId) (n : String) (X : RdX)
    (hh : X.objAt (hash R deps n) = none)
    (hhas : ∀ k, (X.objAt k).isSome = R.hasObj k)
    (hf : R.obj R.nextChange = none)
    (hm : (Rd2.ofRd R).inMain R.nextChange = false)
    (hd : deps.all (Rd2.ofRd R).inMain = true) :
    (Rd2.ofRd R).after X [cobjC.enc (obj R deps n)]
        [(Record.codec Codec.bytes).enc (.submit (hash R deps n)),
         (Record.codec Codec.bytes).enc (.land R.nextChange)] = .ok (reader R deps n) := by
  have hdec : decB cobjB ((cobjC.enc (obj R deps n)).toByteArray) = some (obj R deps n) := by
    rw [decB_eq, BA.toList_toByteArray, Codec.decode_encode]
  have hs : (fun k => (if hash R deps n = k then some ((cobjC.enc (obj R deps n)).toByteArray)
      else X.objAt k).isSome) = (fun k => hash R deps n == k || R.hasObj k) := by
    funext k
    by_cases hk : hash R deps n = k <;> simp [hk, hhas]
  have hp : putsF X.objAt [cobjC.enc (obj R deps n)] =
      some (fun k => if hash R deps n = k then some ((cobjC.enc (obj R deps n)).toByteArray)
        else X.objAt k) := by
    change X.objAt (objHash (cobjC.enc (obj R deps n))) = none at hh
    simp only [putsF, hh]
    rfl
  unfold Rd2.after
  rw [hp]
  simp only [List.mapM_cons, List.mapM_nil, Codec.decode_encode,
    bind, pure, Option.bind]
  rw [hs]
  simp only [List.foldlM_cons, rafterStep, rsubmit, if_pos rfl, ite_true, Option.bind_some]
  rw [hdec]
  simp only [show (Rd2.ofRd R).obj (obj R deps n).id = none from hf]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  have hid : (obj R deps n).id = R.nextChange := rfl
  have hdp : (obj R deps n).deps = deps := rfl
  simp only [rland, Rd2.submitted, hid, hdp, if_pos rfl, hm, hd, Bool.false_eq_true,
    Bool.not_true, ↓reduceIte, List.foldlM_nil, reader]
  rfl

theorem reader_sim {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (deps : List ChangeId) (n : String)
    (hh : R.hasObj (hash R deps n) = false)
    (hf : R.obj R.nextChange = none)
    (hm : (Rd2.ofRd R).inMain R.nextChange = false)
    (hd : deps.all (Rd2.ofRd R).inMain = true) :
    ∃ st', st.extend [cobjC.enc (obj R deps n)]
        [(Record.codec Codec.bytes).enc (.submit (hash R deps n)),
         (Record.codec Codec.bytes).enc (.land R.nextChange)] = .ok st' ∧
      (reader R deps n).Agrees st' := by
  let X : RdX := ⟨st.objs.get⟩
  have hx : X.Agrees st := ⟨fun _ => rfl⟩
  have hhas : ∀ k, (X.objAt k).isSome = R.hasObj k := by
    intro k
    rw [hR.hasObj, lookup_inst]
    rfl
  have hn : X.objAt (hash R deps n) = none := by
    have hv := (hhas (hash R deps n)).trans hh
    cases he : X.objAt (hash R deps n) <;> simp_all
  have hag := ofRd_agrees I (load_tidsDom (by rw [← loadB_eq]; exact hl)) hR
  have hs := after_inv hx (afterInv_of_load hl I hag)
    [cobjC.enc (obj R deps n)]
    [(Record.codec Codec.bytes).enc (.submit (hash R deps n)),
     (Record.codec Codec.bytes).enc (.land R.nextChange)]
  rw [after_fresh R deps n X hn hhas hf hm hd] at hs
  cases he : st.extend [cobjC.enc (obj R deps n)]
      [(Record.codec Codec.bytes).enc (.submit (hash R deps n)),
       (Record.codec Codec.bytes).enc (.land R.nextChange)] with
  | error e => rw [he] at hs; exact hs.elim
  | ok st' => rw [he] at hs; exact ⟨st',rfl,hs.agrees⟩

def acts (R : Rd) (deps : List ChangeId) (n : String) : List Action :=
  [.append objFile (frame (cobjC.enc (obj R deps n))),
   .append logFile (writeRecords Codec.bytes [.submit (hash R deps n), .land R.nextChange]),
   say s!"change {R.nextChange} landed\n"]

theorem merge_facts {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (deps : List ChangeId) (n : String) (hd : deps = st.frontier)
    (hh : R.hasObj (hash R deps n) = false) :
    ∃ st', mergeHeadsOn st n "merge heads" = acts R deps n ∧
      mergedState ob.toList lb.toList (acts R deps n) = .ok st' ∧
      (reader R deps n).Agrees st' := by
  have ho : obj R deps n = fmhObj st n "merge heads" := by
    rw [obj, hd, ReplyRd.mergeOn_eq hR I]; rfl
  have hid : (obj R deps n).id = st.nextChange := hR.nextChange
  have hc : st.changes.contains st.nextChange = false := by
    cases he : st.changes.contains st.nextChange with
    | false => rfl
    | true => exact absurd (I.chg_lt he) (Nat.lt_irrefl _)
  have hm : st.mainSet.contains st.nextChange = false := by
    cases he : st.mainSet.contains st.nextChange with
    | false => rfl
    | true => rw [I.mainReg _ ((I.mainSet _).1 he)] at hc; contradiction
  have hn : st.objs.get (hash R deps n) = none := by
    have he := (hR.hasObj (hash R deps n)).symm.trans hh
    rw [lookup_inst] at he
    change (st.objs.get (hash R deps n)).isSome = false at he
    cases hg : st.objs.get (hash R deps n) with
    | none => rfl
    | some v => rw [hg] at he; cases he
  let os : FObjs := ⟨(hash R deps n, (cobjC.enc (obj R deps n)).toByteArray) :: st.objs.objs⟩
  have hp : st.objs.putObj cobjC (obj R deps n) = some (hash R deps n, os) := by
    change st.objs.get (objHash (cobjC.enc (obj R deps n))) = none at hn
    simp only [FObjs.putObj, FObjs.put, hn]
    rfl
  obtain ⟨s1, hs⟩ := FState.submit_some (show st.changes.contains (obj R deps n).id = false by
    rw [hid]; exact hc)
  have F := submit_facts hs
  have hsm : s1.mainSet.contains (obj R deps n).id = false := by
    rw [F.mainSet, hid]; exact hm
  obtain ⟨s2, hland⟩ := FState.land_some F.chg_new hsm (fun d h => by
    rw [F.mainSet]
    exact (I.mainSet d).2 ((FState.mem_frontier st d).1 (hd ▸ h)).1)
  have hdo := fdoMH st n "merge heads" (ho ▸ hp) (ho ▸ hs) (by
    rw [← hid]; exact hland)
  let st' := ({ ({ s2 with objs := os } : FState) with
    log := st.log ++ [.submit (hash R deps n), .land R.nextChange] } : FState)
  have hrep : [Record.submit (hash R deps n), Record.land R.nextChange].foldlM
      FState.replay ({st with objs := os} : FState) = .ok st' := by
    simp only [List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
      Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hp,
      FState.submit_objs, hs, Option.map_some, FState.land_ol,
      show s1.land R.nextChange = some s2 from hland,
      List.append_assoc, List.singleton_append, st']
  have hl' := FState.load_extend (by rw [← loadB_eq]; exact hl) hp hrep
  have hag := ofRd_agrees I (load_tidsDom (by rw [← loadB_eq]; exact hl)) hR
  have hf : R.obj R.nextChange = none := by
    rw [hR.obj, hR.nextChange]
    cases hg : st.changes[st.nextChange]? with
    | none => rfl
    | some v => rw [Std.HashMap.contains_eq_isSome_getElem?, hg] at hc; cases hc
  have hrm : (Rd2.ofRd R).inMain R.nextChange = false := by
    rw [hag.inMain, hR.nextChange, hm]
  have hrd : deps.all (Rd2.ofRd R).inMain = true := by
    apply List.all_eq_true.2
    intro d h
    rw [hag.inMain]
    exact (I.mainSet d).2 ((FState.mem_frontier st d).1 (hd ▸ h)).1
  obtain ⟨t, ht, hrt⟩ := reader_sim hl I hR deps n hh hf hrm hrd
  have htload := (load_append (by rw [← loadB_eq]; exact hl)
    [cobjC.enc (obj R deps n)]
    [(Record.codec Codec.bytes).enc (.submit (hash R deps n)),
     (Record.codec Codec.bytes).enc (.land R.nextChange)]).trans ht
  have he : t = st' := by
    have hx : FState.load (ob.toList ++ frame (cobjC.enc (obj R deps n)))
        (lb.toList ++ writeRecords Codec.bytes [.submit (hash R deps n), .land R.nextChange]) = .ok t := by
      simpa only [frames, writeRecords, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] using htload
    rw [hl'] at hx
    exact (Except.ok.inj hx).symm
  refine ⟨st', ?_, ?_, he ▸ hrt⟩
  · unfold mergeHeadsOn
    rw [hdo]
    simp only [acts, ho, hR.nextChange]
  · unfold mergedState acts
    rw [performAll_snap]
    exact hl'

end Mochi.Foot.MergedReader
