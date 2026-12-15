import Mochi.Impl.Fast.DocDelta
import Mochi.Hot.TabStable

namespace Mochi.Impl.Fast
open Mochi Mochi.Impl Mochi.Lines

theorem frc_flatten_grow {st st2 : FState} (I : st.Inv) (I2 : st2.Inv)
    (g : Grow st st2) {k : String} {ks : List String} (X : FRC)
    (hX : st.FOK (k::ks) X) : FL.flatten st2.env X.asLines = FL.flatten st.env X.asLines := by
  have A := agree_grow I I2 g X hX.2
  have hcan : FL.Canon st.env X.asLines := hX.1.1
  have hap := KeyEnv.apply_agree A X.asLines.ops (fun i hi => hi) (KeyEnv.empty_inv _)
  have hinv : KeyEnv.Inv (· ∈ X.asLines.ops) X.asLines := by
    have e := hap.2
    rw [← hcan] at e
    exact e
  exact (KeyEnv.flatten_agree A hinv).symm

theorem head_flatten_grow {st st2 : FState} (I : st.Inv) (I2 : st2.Inv)
    (g : Grow st st2) {k : String} {ks : List String}
    (hh : st2.head.get (k::ks) = st.head.get (k::ks)) :
    FL.flatten st2.env (st2.head.get (k::ks)).asLines =
      FL.flatten st.env (st.head.get (k::ks)).asLines := by
  rw [hh]
  exact frc_flatten_grow I I2 g _ (I.head_fok _)

theorem FState.Inv.main_before_child {st : FState} (I : st.Inv) {h : Nat}
    {child : CObj} (hchild : st.changes[h]? = some child)
    (hd : ∀ f ∈ st.frontier, f ∈ child.deps) :
    ∀ c ∈ st.main.toList, c ∈ st.env.anc.getD h {} := by
  intro c hc
  obtain ⟨f,hf,hcf⟩ := I.cover c hc
  have hfh : f ∈ st.env.anc.getD h {} := (I.ancEq h child hchild f).2 ⟨f,hd f hf,Or.inl rfl⟩
  rcases hcf with rfl | hcf
  · exact hfh
  · exact Std.TreeSet.contains_iff_mem.1
      (I.anc_trans h f (Std.TreeSet.contains_iff_mem.2 hfh) c (Std.TreeSet.contains_iff_mem.2 hcf))

theorem FState.BeforeAt.head {st : FState} (I : st.Inv) {h : Nat}
    {child : CObj} (hchild : st.changes[h]? = some child)
    (hd : ∀ f ∈ st.frontier, f ∈ child.deps) (k : String) (ks : List String) :
    st.BeforeAt h 0 (st.head.get (k::ks)).asLines := by
  intro i hi co hco
  have hi' : i ∈ FState.frcIds (k::ks) (st.head.get (k::ks)) := hi
  obtain ⟨c,hc,hi⟩ := (I.headIds (k::ks) i).1 hi'
  obtain ⟨obj,hobj⟩ := get_of_contains (I.mainReg c hc)
  obtain ⟨j,hj,hid⟩ := I.mem_lineIds hobj hi
  have hlookup := I.opsReg c obj hobj k ks j hj
  rw [hid] at hlookup
  have hcoeq : co = ⟨i,((atKey obj.edits (k::ks))[j]).lraw,c,j⟩ := by
    apply Option.some.inj
    simpa only [hid] using hco.symm.trans hlookup
  have hcc : co.chg = c := by rw [hcoeq]
  apply Or.inl
  rw [hcc]
  exact I.main_before_child hchild hd c hc

theorem FState.Inv.head_child_trace {st : FState} (I : st.Inv) {h : Nat}
    {child : CObj} (hchild : st.changes[h]? = some child)
    (hd : ∀ f ∈ st.frontier, f ∈ child.deps) (k : String) (ks : List String) :
    FL.DocTrace st.env (st.head.get (k::ks)).asLines (st.lineIds h (k::ks)) := by
  rw [I.lineIds h child hchild k ks]
  apply FState.BeforeAt.trace I _ 0 _ (FState.BeforeAt.head I hchild hd k ks)
  intro t ht
  have ht' : t < (atKey child.edits (k::ks)).length := by simpa only [List.length_map] using ht
  refine ⟨⟨((atKey child.edits (k::ks))[t]).id,((atKey child.edits (k::ks))[t]).lraw,h,t⟩,?_,?_,rfl,by simp⟩
  · simpa only [List.getElem_map] using I.opsReg h child hchild k ks t ht'
  · simp only [List.getElem_map]

#print axioms frc_flatten_grow
#print axioms head_flatten_grow
#print axioms FState.Inv.head_child_trace

theorem FState.head_none_land_lines {st next : FState} (I : st.Inv) {h : Nat}
    (hh : st.headIs = none) (hm : st.main.isEmpty = false) (hl : st.land h = some next)
    (k : String) (ks : List String) :
    (next.head.get (k::ks)).asLines =
      FL.apply st.env (st.lineIds h (k::ks)) (st.head.get (k::ks)).asLines := by
  obtain ⟨child,hchild,_,_,rfl⟩ := FState.land_facts hl
  have he : (st.landHead h child.deps (st.landMap h child.deps)).1 = st.headApply h := by
    unfold FState.landHead
    rw [hh]
    cases child.deps with
    | nil => simp only [hm,Bool.false_eq_true,ite_false]
    | cons a ds => cases ds <;> rfl
  change ((st.landHead h child.deps (st.landMap h child.deps)).1.get (k::ks)).asLines = _
  rw [he,FState.headApply_get]
  split
  · rfl
  · next hp =>
    have hi : st.lineIds h (k::ks) = [] := I.idsAt_nil_of hchild hp
    rw [hi]
    rfl

theorem FState.head_none_delta {st next : FState} (I : st.Inv) {h : Nat}
    (hh : st.headIs = none) (hm : st.main.isEmpty = false) (hl : st.land h = some next)
    {child : CObj} (hchild : st.changes[h]? = some child)
    (hd : ∀ f ∈ st.frontier, f ∈ child.deps) (k : String) (ks : List String)
    {D out : List Nat} (hD : FL.flatten st.env (st.head.get (k::ks)).asLines = some D)
    (hrun : FL.docDelta (fun i => st.env.ops[i]?) (st.lineIds h (k::ks)) D = some out) :
    FL.flatten next.env (next.head.get (k::ks)).asLines = some out := by
  have hcons : LP.Cons st.env (st.head.get (k::ks)).asLines :=
    LP.cons_canon (fun _ _ _ ho => I.envWF _ _ ho) (I.headOK (k::ks)).1
  have hhas : LP.HasOK (st.head.get (k::ks)).asLines :=
    LP.hasOK_of_canon (fun _ _ _ ho => I.envWF _ _ ho) (I.headOK (k::ks)).1
  have he := FL.docDelta_sound I.envWF hcons hhas (I.head_child_trace hchild hd k ks) hD hrun
  have hframe := FState.head_none_land_lines I hh hm hl k ks
  have henv : next.env = st.env := by
    obtain ⟨_,_,_,_,rfl⟩ := FState.land_facts hl
    rfl
  rw [henv,hframe]
  exact he

#print axioms FState.head_none_land_lines
#print axioms FState.head_none_delta

structure HeadTipsOK (st : FState) (p : Path) (tips : List Nat) : Prop where
  landed : ∀ t ∈ tips, t ∈ st.main.toList
  cover : ∀ c ∈ st.main.toList, st.lineIds c p ≠ [] →
    ∃ t ∈ tips, c = t ∨ c ∈ st.env.anc.getD t {}

def headTipsAt (st : FState) (p : Path) : List Nat :=
  st.main.toList.filter fun c => !(st.lineIds c p).isEmpty

theorem headTipsAt_ok (st : FState) (p : Path) : HeadTipsOK st p (headTipsAt st p) := by
  refine ⟨fun t ht => (List.mem_filter.1 ht).1,?_⟩
  intro c hc hl
  refine ⟨c,List.mem_filter.2 ⟨hc,?_⟩,Or.inl rfl⟩
  simpa only [Bool.not_eq_true',List.isEmpty_eq_false_iff] using hl

def headTipsNext (E : Env) (h : Nat) (tips : List Nat) : List Nat :=
  h :: tips.filter fun t => !(E.anc.getD h {}).contains t

theorem HeadTipsOK.causes {st : FState} (I : st.Inv) {p : Path} {tips : List Nat}
    (ht : HeadTipsOK st p tips) {h : Nat}
    (ha : ∀ t ∈ tips, t ∈ st.env.anc.getD h {}) :
    ∀ c ∈ st.main.toList, st.lineIds c p ≠ [] → c ∈ st.env.anc.getD h {} := by
  intro c hc hl
  obtain ⟨t,hmem,hct⟩ := ht.cover c hc hl
  rcases hct with rfl | hct
  · exact ha c hmem
  · exact Std.TreeSet.contains_iff_mem.1 (I.anc_trans h t
      (Std.TreeSet.contains_iff_mem.2 (ha t hmem)) c (Std.TreeSet.contains_iff_mem.2 hct))

theorem HeadTipsOK.land {st next : FState} (I : st.Inv) {p : Path} {tips : List Nat}
    (ht : HeadTipsOK st p tips) {h : Nat} (hl : st.land h = some next) :
    HeadTipsOK next p (headTipsNext st.env h tips) := by
  obtain ⟨child,hchild,_,_,rfl⟩ := FState.land_facts hl
  refine ⟨?_,?_⟩
  · intro t hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · simp only [Array.toList_push,List.mem_append,List.mem_singleton]; exact Or.inr True.intro
    · have hold := ht.landed t (List.mem_filter.1 hmem).1
      simp only [Array.toList_push,List.mem_append,List.mem_singleton]; exact Or.inl hold
  · intro c hc hlines
    simp only [Array.toList_push,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc | rfl
    · obtain ⟨t,hmem,hct⟩ := ht.cover c hc hlines
      by_cases ha : t ∈ st.env.anc.getD h {}
      · refine ⟨h,List.mem_cons_self,Or.inr ?_⟩
        rcases hct with rfl | hct
        · exact ha
        · exact Std.TreeSet.contains_iff_mem.1 (I.anc_trans h t
            (Std.TreeSet.contains_iff_mem.2 ha) c (Std.TreeSet.contains_iff_mem.2 hct))
      · refine ⟨t,List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hmem,?_⟩),hct⟩
        have hf : (st.env.anc.getD h {}).contains t = false :=
          Bool.eq_false_iff.2 (fun hx => ha (Std.TreeSet.contains_iff_mem.1 hx))
        simp only [hf,Bool.not_false]
    · exact ⟨c,List.mem_cons_self,Or.inl rfl⟩

theorem HeadTipsOK.land_unwritten {st next : FState} {p : Path} {tips : List Nat}
    (ht : HeadTipsOK st p tips) {h : Nat} (hl : st.land h = some next)
    (hw : st.lineIds h p = []) : HeadTipsOK next p tips := by
  obtain ⟨child,hchild,_,_,rfl⟩ := FState.land_facts hl
  refine ⟨fun t hm => ?_,?_⟩
  · simp only [Array.toList_push,List.mem_append,List.mem_singleton]
    exact Or.inl (ht.landed t hm)
  · intro c hc hlines
    simp only [Array.toList_push,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ht.cover c hc hlines
    · exact False.elim (hlines hw)

theorem FState.BeforeAt.head_of_causes {st : FState} (I : st.Inv) {h : Nat}
    (k : String) (ks : List String)
    (ha : ∀ c ∈ st.main.toList, st.lineIds c (k::ks) ≠ [] → c ∈ st.env.anc.getD h {}) :
    st.BeforeAt h 0 (st.head.get (k::ks)).asLines := by
  intro i hi co hco
  have hi' : i ∈ FState.frcIds (k::ks) (st.head.get (k::ks)) := hi
  obtain ⟨c,hc,hi⟩ := (I.headIds (k::ks) i).1 hi'
  obtain ⟨obj,hobj⟩ := get_of_contains (I.mainReg c hc)
  obtain ⟨j,hj,hid⟩ := I.mem_lineIds hobj hi
  have hlookup := I.opsReg c obj hobj k ks j hj
  rw [hid] at hlookup
  have hcoeq : co = ⟨i,((atKey obj.edits (k::ks))[j]).lraw,c,j⟩ := by
    apply Option.some.inj
    simpa only [hid] using hco.symm.trans hlookup
  have hcc : co.chg = c := by rw [hcoeq]
  apply Or.inl
  rw [hcc]
  exact ha c hc (fun he => by change i ∈ st.lineIds c (k::ks) at hi; rw [he] at hi; cases hi)

theorem FState.Inv.head_child_trace_of_tips {st : FState} (I : st.Inv) {h : Nat}
    {child : CObj} (hchild : st.changes[h]? = some child) (k : String) (ks : List String)
    {tips : List Nat} (ht : HeadTipsOK st (k::ks) tips)
    (ha : ∀ t ∈ tips, t ∈ st.env.anc.getD h {}) :
    FL.DocTrace st.env (st.head.get (k::ks)).asLines (st.lineIds h (k::ks)) := by
  rw [I.lineIds h child hchild k ks]
  apply FState.BeforeAt.trace I _ 0 _
    (FState.BeforeAt.head_of_causes I k ks (ht.causes I ha))
  intro t hlen
  have ht' : t < (atKey child.edits (k::ks)).length := by simpa only [List.length_map] using hlen
  refine ⟨⟨((atKey child.edits (k::ks))[t]).id,((atKey child.edits (k::ks))[t]).lraw,h,t⟩,?_,?_,rfl,by simp⟩
  · simpa only [List.getElem_map] using I.opsReg h child hchild k ks t ht'
  · simp only [List.getElem_map]

#print axioms headTipsAt_ok
#print axioms HeadTipsOK.land
#print axioms FState.Inv.head_child_trace_of_tips

theorem HeadTipsOK.grow_same_main {st next : FState} (I : st.Inv)
    (g : Grow st next) (hmain : next.main = st.main) {p : Path} {tips : List Nat}
    (ht : HeadTipsOK st p tips) : HeadTipsOK next p tips := by
  refine ⟨fun t hm => by rw [hmain]; exact ht.landed t hm,?_⟩
  intro c hc hlines
  rw [hmain] at hc
  have he : next.lineIds c p = st.lineIds c p := by
    unfold FState.lineIds
    rw [g.lops c (I.mainReg c hc)]
  rw [he] at hlines
  obtain ⟨t,hm,hct⟩ := ht.cover c hc hlines
  refine ⟨t,hm,?_⟩
  rw [g.anc t (I.mainReg t (ht.landed t hm))]
  exact hct


theorem HeadTipsOK.with_ol {st : FState} {p : Path} {tips : List Nat}
    (ht : HeadTipsOK st p tips) (objs : FObjs) (log : List (Record Mochi.Impl.Cli.Hash)) :
    HeadTipsOK {st with objs := objs,log := log} p tips := ⟨ht.landed,ht.cover⟩

end Mochi.Impl.Fast
