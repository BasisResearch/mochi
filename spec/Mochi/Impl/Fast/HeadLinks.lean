import Mochi.Impl.Fast.HeadDoc

namespace Mochi.Impl.Fast
open Mochi Mochi.Impl Mochi.Lines
theorem FState.land_parent_get_own (st : FState) (h d : Nat) (p : Path) :
    (st.landMap h [d]).get p =
      if p ∈ st.writesOf h then st.applyOwn h p (st.snapAt d p) else st.snapAt d p := by
  simp only [FState.landMap,FState.getD_foldl_insert]
  rfl

theorem FState.head_land_lines_any {st next : FState} (I : st.Inv) {h : Nat}
    (hm : st.main.isEmpty = false) (hl : st.land h = some next)
    (k : String) (ks : List String) :
    (next.head.get (k::ks)).asLines =
      FL.apply st.env (st.lineIds h (k::ks)) (st.head.get (k::ks)).asLines := by
  obtain ⟨child,hchild,_,_,rfl⟩ := FState.land_facts hl
  change ((st.landHead h child.deps (st.landMap h child.deps)).1.get (k::ks)).asLines = _
  rcases FState.landHead_cases st h child.deps (st.landMap h child.deps) with
    ⟨he,⟨d,hd,hh⟩ | ⟨hd,hempty⟩⟩ | he
  · rw [he,hd,FState.land_parent_get_own]
    have hhead := (I.headIs d hh).2 (k::ks)
    rw [←hhead]
    split
    · rfl
    · next hp =>
      have hi : st.lineIds h (k::ks) = [] := I.idsAt_nil_of hchild hp
      rw [hi]
      rfl
  · rw [hm] at hempty; cases hempty
  · rw [he,FState.headApply_get]
    split
    · rfl
    · next hp =>
      have hi : st.lineIds h (k::ks) = [] := I.idsAt_nil_of hchild hp
      rw [hi]
      rfl


structure HeadLinks where
  refs : FL.DocRefs
  tips : List Nat

def HeadLinks.OK (st : FState) (p : Path) (d : HeadLinks) : Prop :=
  ∃ D, FL.flatten st.env (st.head.get p).asLines = some D ∧
    d.refs.OK (FL.docKeys D) ∧ HeadTipsOK st p d.tips

def headLinksRebuild (st : FState) (p : Path) : Option HeadLinks :=
  (FL.flatten st.env (st.head.get p).asLines).map fun D =>
    ⟨FL.DocRefs.ofDoc D,headTipsAt st p⟩

theorem headLinksRebuild_ok (st : FState) (p : Path) (out : HeadLinks)
    (h : headLinksRebuild st p = some out) : out.OK st p := by
  unfold headLinksRebuild at h
  cases hf : FL.flatten st.env (st.head.get p).asLines with
  | none => rw [hf] at h; cases h
  | some D =>
    rw [hf] at h
    cases h
    obtain ⟨L,view⟩ := FL.FlatView.of_flatten hf
    have hn : D.Nodup := by rw [←view.live]; exact view.graph.nd.sublist List.filter_sublist
    exact ⟨D,hf,FL.DocRefs.ofDoc_ok D hn,headTipsAt_ok st p⟩

def headLinksCandidate (st : FState) (h : Nat) (p : Path) (d : HeadLinks) : Option HeadLinks :=
  if st.main.isEmpty = false ∧ d.tips.all (st.env.anc.getD h {}).contains = true then
    (d.refs.runChecked (fun i => st.env.ops[i]?) (st.lineIds h p)).map fun refs =>
      ⟨refs,headTipsNext st.env h d.tips⟩
  else none

theorem headLinksCandidate_ok {st next : FState} (I : st.Inv) {h : Nat}
    (hl : st.land h = some next) (k : String) (ks : List String) {d out : HeadLinks}
    (hd : d.OK st (k::ks)) (he : headLinksCandidate st h (k::ks) d = some out) :
    out.OK next (k::ks) := by
  obtain ⟨D,hD,hmodel,htips⟩ := hd
  unfold headLinksCandidate at he
  split at he
  · next hit =>
    cases hrun : d.refs.runChecked (fun i => st.env.ops[i]?) (st.lineIds h (k::ks)) with
    | none => rw [hrun] at he; cases he
    | some refs =>
      rw [hrun] at he
      cases he
      have ha : ∀ t ∈ d.tips, t ∈ st.env.anc.getD h {} := fun t hm =>
        Std.TreeSet.contains_iff_mem.1 (List.all_eq_true.1 hit.2 t hm)
      obtain ⟨child,hchild,_,_,heq⟩ := FState.land_facts hl
      have hcons : LP.Cons st.env (st.head.get (k::ks)).asLines :=
        LP.cons_canon (fun _ _ _ ho => I.envWF _ _ ho) (I.headOK (k::ks)).1
      have hhas : LP.HasOK (st.head.get (k::ks)).asLines :=
        LP.hasOK_of_canon (fun _ _ _ ho => I.envWF _ _ ho) (I.headOK (k::ks)).1
      obtain ⟨L,view⟩ := FL.FlatView.of_flatten hD
      obtain ⟨K,D',view',hmodel',_⟩ := FL.DocRefs.runChecked_view I.envWF
        (I.head_child_trace_of_tips hchild k ks htips ha) view hcons hhas hmodel hrun
      refine ⟨D',?_,hmodel',?_⟩
      · have frame := FState.head_land_lines_any I hit.1 hl k ks
        have henv : next.env = st.env := by rw [heq]
        rw [henv,frame]
        exact view'.flatten
      · exact HeadTipsOK.land I htips hl
  · cases he

theorem HeadLinks.OK.grow_same_head {st next : FState} (I : st.Inv) (I2 : next.Inv)
    (g : Grow st next) (hm : next.main = st.main) (k : String) (ks : List String)
    (hh : next.head.get (k::ks) = st.head.get (k::ks)) {d : HeadLinks}
    (hd : d.OK st (k::ks)) : d.OK next (k::ks) := by
  obtain ⟨D,hD,hmodel,tips⟩ := hd
  refine ⟨D,?_,hmodel,tips.grow_same_main I g hm⟩
  rw [head_flatten_grow I I2 g hh]
  exact hD

def HeadLinksMapsOK (st : FState) (m : Std.HashMap Path HeadLinks) : Prop :=
  ∀ (k : String) (ks : List String) (d : HeadLinks), m[k::ks]? = some d → d.OK st (k::ks)

def headLinksDrop (paths : List Path) (m : Std.HashMap Path HeadLinks) : Std.HashMap Path HeadLinks :=
  paths.foldl (fun m p => m.erase p) m

theorem headLinksDrop_get (p : Path) : ∀ (paths : List Path) (m : Std.HashMap Path HeadLinks),
    (headLinksDrop paths m)[p]? = if p ∈ paths then none else m[p]? := by
  intro paths
  induction paths with
  | nil => intro m; simp [headLinksDrop]
  | cons q qs ih =>
    intro m
    change (headLinksDrop qs (m.erase q))[p]? = _
    rw [ih]
    by_cases hp : p ∈ qs
    · simp [hp]
    · by_cases hq : q = p
      · subst q; simp [hp]
      · simp [hp,hq,Ne.symm hq,Std.HashMap.getElem?_erase]

theorem headLinksDrop_ok {st next : FState} (I : st.Inv) {h : Nat}
    (hm : st.main.isEmpty = false) (hl : st.land h = some next)
    {m : Std.HashMap Path HeadLinks} (hmap : HeadLinksMapsOK st m) :
    HeadLinksMapsOK next (headLinksDrop (st.writesOf h) m) := by
  intro k ks d hd
  rw [headLinksDrop_get] at hd
  split at hd
  · cases hd
  · next hp =>
    have good := hmap k ks d hd
    obtain ⟨child,hchild,_,_,he⟩ := FState.land_facts hl
    have hi : st.lineIds h (k::ks) = [] := I.idsAt_nil_of hchild hp
    have hframe := FState.head_land_lines_any I hm hl k ks
    have henv : next.env = st.env := by rw [he]
    obtain ⟨D,hD,hmodel,tips⟩ := good
    refine ⟨D,?_,hmodel,tips.land_unwritten hl hi⟩
    rw [henv,hframe,hi]
    exact hD

def headLinksHits (st : FState) (h : Nat) (old : Std.HashMap Path HeadLinks) :
    List Path → Std.HashMap Path HeadLinks → Std.HashMap Path HeadLinks
  | [],m => m
  | []::ps,m => headLinksHits st h old ps m
  | (p@(_::_))::ps,m =>
    let candidate := old[p]?.bind (headLinksCandidate st h p)
    headLinksHits st h old ps (match candidate with | none => m | some d => m.insert p d)

theorem headLinksHits_ok {st next : FState} (I : st.Inv) {h : Nat}
    (hl : st.land h = some next) (old : Std.HashMap Path HeadLinks)
    (hold : HeadLinksMapsOK st old) : ∀ paths m, HeadLinksMapsOK next m →
      HeadLinksMapsOK next (headLinksHits st h old paths m) := by
  intro paths
  induction paths with
  | nil => intro m hm; exact hm
  | cons p ps ih =>
    intro m hm
    cases p with
    | nil => exact ih m hm
    | cons k ks =>
      unfold headLinksHits
      apply ih
      cases hc : old[k::ks]?.bind (headLinksCandidate st h (k::ks)) with
      | none => exact hm
      | some out =>
        have ho : out.OK next (k::ks) := by
          cases hprev : old[k::ks]? with
          | none => rw [hprev] at hc; cases hc
          | some prev =>
            rw [hprev] at hc
            exact headLinksCandidate_ok I hl k ks (hold k ks prev hprev) hc
        intro a as d hd
        rw [Std.HashMap.getElem?_insert] at hd
        split at hd
        · next he =>
          have heq : k::ks = a::as := beq_iff_eq.1 he
          cases heq
          cases hd
          exact ho
        · exact hm a as d hd

def headLinksPrepare (st : FState) (h : Nat) (old : Std.HashMap Path HeadLinks) : Std.HashMap Path HeadLinks :=
  if st.main.isEmpty = false then
    headLinksHits st h old (st.writesOf h) (headLinksDrop (st.writesOf h) old)
  else {}

theorem headLinksPrepare_ok {st next : FState} (I : st.Inv) {h : Nat}
    (hl : st.land h = some next) (old : Std.HashMap Path HeadLinks)
    (hold : HeadLinksMapsOK st old) : HeadLinksMapsOK next (headLinksPrepare st h old) := by
  unfold headLinksPrepare
  split
  · next hit => exact headLinksHits_ok I hl old hold _ _ (headLinksDrop_ok I hit hl hold)
  · intro k ks d hd; simp at hd

#print axioms headLinksDrop_ok
#print axioms headLinksHits_ok
#print axioms headLinksPrepare_ok

theorem HeadLinks.OK.with_ol {st : FState} {p : Path} {d : HeadLinks}
    (hd : d.OK st p) (objs : FObjs) (log : List (Record Mochi.Impl.Cli.Hash)) :
    d.OK {st with objs := objs,log := log} p := by
  obtain ⟨D,hD,hmodel,tips⟩ := hd
  exact ⟨D,hD,hmodel,tips.with_ol objs log⟩

theorem HeadLinksMapsOK.with_ol {st : FState} {docs : Std.HashMap Path HeadLinks}
    (hd : HeadLinksMapsOK st docs) (objs : FObjs) (log : List (Record Mochi.Impl.Cli.Hash)) :
    HeadLinksMapsOK {st with objs := objs,log := log} docs :=
  fun k ks d h => HeadLinks.OK.with_ol (hd k ks d h) objs log

#print axioms headLinksCandidate_ok
#print axioms headLinksRebuild_ok
#print axioms headLinksPrepare_ok
end Mochi.Impl.Fast
