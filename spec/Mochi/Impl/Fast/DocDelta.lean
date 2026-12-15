import Mochi.Impl.Fast.DocCertificate
import Mochi.Impl.Fast.Proof.CompactStore

/-! Apply only new raw operations to a saved positive document. Checked live-neighbour edits are sound for a causal trace. FState.Inv derives the trace for a one-parent child, including fresh IDs and no reverse happens-before; these are not additional caller assumptions. -/

namespace Mochi.Impl.Fast.FL
open Mochi.Lines

theorem canonical_edge_key_unique {E : Env} {s : FL} (h : LP.Cons E s)
    {a b : FEdge} (ha : a ∈ s.edgesRev) (hb : b ∈ s.edgesRev) (hk : eKey a = eKey b) : a = b := by
  obtain ⟨c1,hc1,o1,u1,v1,hg1,hr1,ha⟩ := (h.edges a).1 ha
  obtain ⟨c2,hc2,o2,u2,v2,hg2,hr2,hb⟩ := (h.edges b).1 hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals simp only [eKey,FEdge.creator,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hk
  all_goals try omega
  all_goals
    have he : c1 = c2 := by omega
    subst c2
    have ho : o1 = o2 := Option.some.inj (hg1.symm.trans hg2)
    subst o2
    have hr : Raw.ins u1 v1 = Raw.ins u2 v2 := hr1.symm.trans hr2
    cases hr
    rfl

theorem canonical_incoming_key_target {E : Env} {s : FL} (h : LP.Cons E s)
    {x y : Nat} {a b : FEdge} (ha : a ∈ incoming s x) (hb : b ∈ incoming s y)
    (hk : eKey a = eKey b) : x = y := by
  have ha := (h.inc x a).1 ha
  have hb := (h.inc y b).1 hb
  have he := canonical_edge_key_unique h ha.1 hb.1 hk
  subst b
  exact Anchor.atom.inj (ha.2.symm.trans hb.2)

theorem canonical_incoming_nonempty {E : Env} {s : FL} (h : LP.Cons E s) {x : Nat}
    (hx : s.verts.contains x = true) : ∃ e, e ∈ incoming s x := by
  obtain ⟨hxo,o,u,v,hg,hr⟩ := (h.verts x).1 hx
  let e : FEdge := (u,.atom x,x,false)
  have he : e ∈ s.edgesRev := (h.edges e).2 ⟨x,hxo,o,u,v,hg,hr,Or.inl rfl⟩
  exact ⟨e,(h.inc x e).2 ⟨he,rfl⟩⟩

def seesIncoming (E : Env) (o : COp) (s : FL) (x : Nat) : Prop :=
  ∀ e ∈ incoming s x, (match E.ops[e.creator]? with | some c => E.hb c o | none => false) = true

theorem causal_delete_dead {E : Env} {s : FL} {o : COp} {x : Nat}
    (hr : o.raw = .del x) (hs : seesIncoming E o s x) (k : Nat) :
    (step E o s).dead.contains k = true ↔
      s.dead.contains k = true ∨ ∃ e ∈ incoming s x, eKey e = k := by
  simp only [step,hr]
  rw [LP.foldl_insert_contains]
  constructor
  · rintro (hd | ⟨e,he,hk⟩)
    · exact Or.inl hd
    · exact Or.inr ⟨e,(List.mem_filter.1 he).1,hk⟩
  · rintro (hd | ⟨e,he,hk⟩)
    · exact Or.inl hd
    · exact Or.inr ⟨e,List.mem_filter.2 ⟨he,hs e he⟩,hk⟩

theorem causal_delete_other_dead {E : Env} {s : FL} (h : LP.Cons E s) {o : COp} {x y : Nat}
    (hr : o.raw = .del x) (hs : seesIncoming E o s x) (hy : x ≠ y)
    {e : FEdge} (he : e ∈ incoming s y) : deadE (step E o s) e = deadE s e := by
  apply Bool.eq_iff_iff.2
  rw [deadE,deadE,causal_delete_dead hr hs]
  constructor
  · rintro (hd | ⟨old,ho,hk⟩)
    · exact hd
    · exact (hy (canonical_incoming_key_target h ho he hk)).elim
  · exact Or.inl


theorem causal_delete_alive {E : Env} {s : FL} (h : LP.Cons E s) {o : COp} {x : Nat}
    (hr : o.raw = .del x) (hs : seesIncoming E o s x) (hx : alive s x = true) (y : Nat) :
    alive (step E o s) y = if y = x then false else alive s y := by
  have hv : (step E o s).verts = s.verts := by simp only [step,hr]
  have hi : incoming (step E o s) y = incoming s y := by simp only [incoming,step,hr]
  by_cases hy : y = x
  · subst y
    rw [if_pos rfl]
    cases ht : alive (step E o s) x with
    | false => rfl
    | true =>
      have hx' : s.verts.contains x = true ∧ (incoming s x).all (fun e => !deadE s e) = true := by
        simpa only [alive,Bool.and_eq_true] using hx
      obtain ⟨e,he⟩ := canonical_incoming_nonempty h hx'.1
      have hd := (causal_delete_dead hr hs (eKey e)).2 (Or.inr ⟨e,he,rfl⟩)
      have ht' : (step E o s).verts.contains x = true ∧
          (incoming (step E o s) x).all (fun e => !deadE (step E o s) e) = true := by
        simpa only [alive,Bool.and_eq_true] using ht
      have hc := List.all_eq_true.1 ht'.2 e (hi.symm ▸ he)
      simp only [deadE,hd] at hc
      cases hc
  · rw [if_neg hy]
    simp only [alive,hv,hi]
    apply congrArg (fun b => s.verts.contains y && b)
    exact all_mem_congr (incoming s y) _ _ (fun e he =>
      congrArg Bool.not (causal_delete_other_dead h hr hs (Ne.symm hy) he))



def noFuture (E : Env) (o : COp) (s : FL) : Prop :=
  ∀ q ∈ s.ops, ∀ qo, E.ops[q]? = some qo → E.hb o qo = false

theorem killIns_no_future {E : Env} {s t : FL} (h : LP.Cons E s) {o : COp}
    (hf : noFuture E o s) (hd : t.dels = s.dels) (e : FEdge) : killIns E o t e = t := by
  have hnone (y : Nat) : (t.dels.getD y []).any (fun q => match E.ops[q]? with
      | some q => E.hb o q | none => false) = false := by
    rw [hd]
    apply Bool.eq_false_iff.2
    intro ht
    obtain ⟨q,hq,qo,hqo,_,hh⟩ := (LP.any_dels_iff h o y).1 ht
    rw [hf q hq qo hqo] at hh
    cases hh
  unfold killIns
  split
  · rename_i y he
    split
    · next hc => have hh : false = true := (hnone y).symm.trans hc; cases hh
    · rfl
  · rfl

theorem causal_insert_dead {E : Env} {s : FL} (h : LP.Cons E s) {o : COp}
    (hf : noFuture E o s) {u v : Anchor} (hr : o.raw = .ins u v) :
    (step E o s).dead = s.dead := by
  simp only [step,hr]
  rw [killIns_no_future h hf (by simp only [LP.killIns_dels,LP.addEdge_dels]),
    killIns_no_future h hf (by simp only [LP.addEdge_dels])]
  simp only [LP.addEdge_dead]

theorem canonical_fresh_dead {E : Env} {s : FL} (h : LP.Cons E s) {i : Nat}
    (hf : i ∉ s.ops) (e : FEdge) (hi : e.creator = i) : deadE s e = false := by
  apply Bool.eq_false_iff.2
  intro hd
  obtain ⟨old,he,hkey,_⟩ := (h.dead (eKey e)).1 hd
  obtain ⟨c,hc,o,u,v,ho,hr,hold⟩ := (h.edges old).1 he
  have keysCreator (a b : FEdge) (he : eKey a = eKey b) : a.creator = b.creator := by
    cases ha : a.2.2.2 <;> cases hb : b.2.2.2 <;>
      simp only [eKey,ha,hb,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at he <;> omega
  have hid : old.creator = i := (keysCreator old e hkey).trans hi
  have : c = i := by rcases hold with rfl | rfl <;> exact hid
  exact hf (this ▸ hc)




theorem insert_incoming {E : Env} {s : FL} {o : COp} {u v : Anchor}
    (hr : o.raw = .ins u v) (y : Nat) (e : FEdge) :
    e ∈ incoming (step E o s) y ↔
      e ∈ incoming s y ∨ (e = (u,.atom o.id,o.id,false) ∧ y = o.id) ∨
        (e = (.atom o.id,v,o.id,true) ∧ v = .atom y) := by
  simp only [incoming,step,hr,LP.killIns_inc]
  rw [LP.addEdge_inc,LP.addEdge_inc]
  simp only [Anchor.atom.injEq,eq_comm,or_assoc]

theorem causal_insert_alive {E : Env} {s : FL} (h : LP.Cons E s) {o : COp}
    (hf : noFuture E o s) (hi : o.id ∉ s.ops) (hi0 : incoming s o.id = [])
    {u v : Anchor} (hr : o.raw = .ins u v) (y : Nat) :
    alive (step E o s) y = (y == o.id || alive s y) := by
  have hd := causal_insert_dead h hf hr
  have hnew (e : FEdge) (he : e.creator = o.id) : deadE (step E o s) e = false := by
    change (step E o s).dead.contains (eKey e) = false
    rw [hd]
    exact canonical_fresh_dead h hi e he
  have hnew1 := hnew (u,.atom o.id,o.id,false) rfl
  have hnew2 := hnew (.atom o.id,v,o.id,true) rfl
  have hv : (step E o s).verts = s.verts.insert o.id := by
    simp only [step,hr,LP.killIns_verts,LP.addEdge_verts]
  by_cases hy : y = o.id
  · subst y
    simp only [beq_self_eq_true,Bool.true_or]
    simp only [alive,hv,pPresent_insert,beq_self_eq_true,Bool.true_or,Bool.true_and]
    apply List.all_eq_true.2
    intro e he
    rcases (insert_incoming hr o.id e).1 he with he | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rw [hi0] at he; cases he
    · simp only [hnew1,Bool.not_false]
    · simp only [hnew2,Bool.not_false]
  · have hyo : (o.id == y) = false := beq_eq_false_iff_ne.2 (Ne.symm hy)
    have hoy : (y == o.id) = false := beq_eq_false_iff_ne.2 hy
    simp only [hoy,Bool.false_or,alive,hv,pPresent_insert,hyo,Bool.false_or]
    apply congrArg (fun b => s.verts.contains y && b)
    apply Bool.eq_iff_iff.2
    rw [List.all_eq_true,List.all_eq_true]
    constructor
    · intro ha e he
      have he' := ha e ((insert_incoming hr y e).2 (Or.inl he))
      simpa only [deadE,hd] using he'
    · intro ha e he
      rcases (insert_incoming hr y e).1 he with he | ⟨_,he⟩ | ⟨rfl,_⟩
      · simpa only [deadE,hd] using ha e he
      · exact (hy he).elim
      · simp only [hnew2,Bool.not_false]




theorem zombie_false_iff (s : FL) : zombie s = false ↔ ∀ x, badAt s x = false := by
  have ht : zombie s = true ↔ ∃ x, badAt s x = true := by
    simp only [zombie,badAt,List.any_eq_true,Bool.and_eq_true,Std.TreeSet.mem_toList,
      Std.TreeSet.mem_iff_contains,and_assoc]
  constructor
  · intro hz x
    apply Bool.eq_false_iff.2
    intro hb
    have := ht.2 ⟨x,hb⟩
    rw [hz] at this
    cases this
  · intro ha
    apply Bool.eq_false_iff.2
    intro hz
    obtain ⟨x,hx⟩ := ht.1 hz
    rw [ha x] at hx
    cases hx

theorem badAt_false_of_all_live (s : FL) (x : Nat)
    (h : ∀ e ∈ incoming s x, deadE s e = false) : badAt s x = false := by
  have ha : (incoming s x).any (deadE s) = false := by
    apply Bool.eq_false_iff.2
    intro he
    obtain ⟨e,he,hd⟩ := List.any_eq_true.1 he
    rw [h e he] at hd
    cases hd
  simp only [badAt,ha,Bool.and_false,Bool.false_and]

theorem causal_delete_zombie {E : Env} {s : FL} (h : LP.Cons E s) {o : COp} {x : Nat}
    (hr : o.raw = .del x) (hs : seesIncoming E o s x) (hz : zombie s = false) :
    zombie (step E o s) = false := by
  rw [zombie_false_iff] at hz ⊢
  intro y
  have hi : incoming (step E o s) y = incoming s y := by simp only [incoming,step,hr]
  by_cases hy : y = x
  · subst y
    have ha : (incoming (step E o s) x).any (fun e => !deadE (step E o s) e) = false := by
      apply Bool.eq_false_iff.2
      intro he
      obtain ⟨e,he,hd⟩ := List.any_eq_true.1 he
      have hh := (causal_delete_dead hr hs (eKey e)).2 (Or.inr ⟨e,hi ▸ he,rfl⟩)
      simp only [deadE,hh,Bool.not_true] at hd
      cases hd
    simp only [badAt,ha,Bool.and_false]
  · have hv : (step E o s).verts = s.verts := by simp only [step,hr]
    have hd (e : FEdge) (he : e ∈ incoming s y) :
        deadE (step E o s) e = deadE s e := causal_delete_other_dead h hr hs (Ne.symm hy) he
    have ha := any_mem_congr (incoming s y) (deadE (step E o s)) (deadE s) hd
    have hl := any_mem_congr (incoming s y) (fun e => !deadE (step E o s) e)
      (fun e => !deadE s e) (fun e he => congrArg Bool.not (hd e he))
    simp only [badAt,hv,hi,ha,hl]
    exact hz y




theorem causal_insert_zombie {E : Env} {s : FL} (h : LP.Cons E s) {o : COp}
    (hf : noFuture E o s) (hi : o.id ∉ s.ops) (hi0 : incoming s o.id = [])
    {u v : Anchor} (hr : o.raw = .ins u v) (hvLive : ∀ y, v = .atom y → alive s y = true)
    (hz : zombie s = false) : zombie (step E o s) = false := by
  have hd := causal_insert_dead h hf hr
  have hnew1 : deadE (step E o s) (u,.atom o.id,o.id,false) = false := by
    change (step E o s).dead.contains _ = false
    rw [hd]
    exact canonical_fresh_dead h hi _ rfl
  have hnew2 : deadE (step E o s) (.atom o.id,v,o.id,true) = false := by
    change (step E o s).dead.contains _ = false
    rw [hd]
    exact canonical_fresh_dead h hi _ rfl
  have hv : (step E o s).verts = s.verts.insert o.id := by
    simp only [step,hr,LP.killIns_verts,LP.addEdge_verts]
  rw [zombie_false_iff] at hz ⊢
  intro y
  by_cases hy : y = o.id ∨ v = .atom y
  · apply badAt_false_of_all_live
    intro e he
    rcases (insert_incoming hr y e).1 he with he | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rcases hy with hy | hy
      · rw [hy,hi0] at he; cases he
      · have hla := hvLive y hy
        have hla : s.verts.contains y = true ∧ (incoming s y).all (fun e => !deadE s e) = true := by
          simpa only [alive,Bool.and_eq_true] using hla
        have hla := hla.2
        have he := List.all_eq_true.1 hla e he
        change (step E o s).dead.contains (eKey e) = false
        rw [hd]
        simpa only [Bool.not_eq_true',deadE] using he
    · exact hnew1
    · exact hnew2
  · have hyi : y ≠ o.id := fun he => hy (Or.inl he)
    have hyv : v ≠ .atom y := fun he => hy (Or.inr he)
    have hm (e : FEdge) : e ∈ incoming (step E o s) y ↔ e ∈ incoming s y := by
      rw [insert_incoming hr]
      simp only [hyi,hyv,and_false,or_false]
    have hd' (e : FEdge) : deadE (step E o s) e = deadE s e := by simp only [deadE,hd]
    have ha : (incoming (step E o s) y).any (deadE (step E o s)) = (incoming s y).any (deadE s) := by
      exact LP.any_corr id (fun e he => ⟨(hm e).1 he,hd' e⟩) (fun e he => ⟨e,(hm e).2 he,rfl⟩)
    have hl : (incoming (step E o s) y).any (fun e => !deadE (step E o s) e) =
        (incoming s y).any (fun e => !deadE s e) := by
      exact LP.any_corr id (fun e he => ⟨(hm e).1 he,congrArg Bool.not (hd' e)⟩)
        (fun e he => ⟨e,(hm e).2 he,rfl⟩)
    simp only [badAt,hv,pPresent_insert,beq_eq_false_iff_ne.2 (Ne.symm hyi),Bool.false_or,ha,hl]
    exact hz y

def allPast (E : Env) (o : COp) (s : FL) : Prop :=
  ∀ i ∈ s.ops, ∀ a, E.ops[i]? = some a → E.hb a o = true

structure DocReady (E : Env) (s : FL) (o : COp) : Prop where
  fresh : o.id ∉ s.ops
  future : noFuture E o s
  past : allPast E o s

inductive DocTrace (E : Env) : FL → List Nat → Prop where
  | nil (s : FL) : DocTrace E s []
  | cons (s : FL) (i : Nat) (ids : List Nat) (o : COp)
      (look : E.ops[i]? = some o) (id : o.id = i) (ready : DocReady E s o)
      (tail : DocTrace E (step E o s) ids) : DocTrace E s (i::ids)

def DocRefs.stepChecked (m : DocRefs) (o : COp) : Option DocRefs :=
  match o.raw with
  | .ins u v => m.insertChecked (aKey u) (o.id+2) (aKey v)
  | .del x => m.eraseChecked (x+2)

def DocRefs.runChecked (get : Nat → Option COp) (ids : List Nat) (m : DocRefs) : Option DocRefs :=
  ids.foldlM (fun m i => (get i).bind (fun o => m.stepChecked o)) m

def docDelta (get : Nat → Option COp) (ids : List Nat) (D : List Nat) : Option (List Nat) := do
  let refs ← DocRefs.runChecked get ids (DocRefs.ofDoc D)
  return refs.read

theorem DocReady.sees {E : Env} {s : FL} {o : COp} (h : DocReady E s o)
    (hc : LP.Cons E s) (x : Nat) : seesIncoming E o s x := by
  intro e he
  obtain ⟨ec,hec,co,u,v,hco,_,heq⟩ := (hc.edges e).1 ((hc.inc x e).1 he).1
  have hcr : e.creator = ec := by rcases heq with rfl | rfl <;> rfl
  rw [hcr,hco]
  exact h.past ec hec co hco

theorem FlatView.insert_checked {E : Env} {s : FL} {L D : List Nat} (view : FlatView E s L D)
    (hE : E.WF) (hs : LP.Cons E s) {o : COp} {u v : Anchor}
    (ho : E.ops[o.id]? = some o) (hr : o.raw = .ins u v)
    (hf : noFuture E o s) (fresh : o.id ∉ s.ops)
    {m out : DocRefs} (hm : m.OK (docKeys D))
    (he : m.insertChecked (aKey u) (o.id+2) (aKey v) = some out) :
    ∃ K D', FlatView E (step E o s) K D' ∧ out.OK (docKeys D') ∧ out.read = D' := by
  obtain ⟨P,Q,hS,_,hmodel⟩ := DocRefs.insertChecked_ok m (docKeys D) (aKey u) (o.id+2) (aKey v) hm he
  obtain ⟨D',hnd',hS',hread⟩ := DocRefs.read_ok hmodel
  have hmodel' : out.OK (docKeys D') := hS' ▸ hmodel
  have hD : Mochi.Lines.full D = P.map keyAnchor ++ u::v::Q.map keyAnchor := by
    have hh := congrArg (List.map keyAnchor) hS
    simpa only [docKeys_anchors,List.map_append,List.map_cons,keyAnchor_aKey] using hh
  have hD' : Mochi.Lines.full D' = P.map keyAnchor ++ u::.atom o.id::v::Q.map keyAnchor := by
    have hh := congrArg (List.map keyAnchor) hS'.symm
    simpa only [docKeys_anchors,List.map_append,List.map_cons,keyAnchor_aKey,
      show keyAnchor (o.id+2) = .atom o.id from keyAnchor_aKey (.atom o.id)] using hh
  have hab : RefRel s L u v := by
    apply List.pairwise_iff_forall_sublist.1 view.refs
    rw [hD]
    exact List.sublist_append_of_sublist_right (List.Sublist.cons_cons u
      (List.singleton_sublist.2 List.mem_cons_self))
  have freshL : o.id ∉ L := fun hi => fresh (view.candidate_mem hE hi)
  have hp := insert_candidate_bounds view.graph.nd hab.1 o.id
  let K := insertAt o.id (LP.posA L u) L
  have hnp : L.contains o.id = false := by
    apply Bool.eq_false_iff.2
    intro hi
    exact freshL (List.contains_iff_mem.1 hi)
  have hstep : LP.lstep E L o.id = some K := by
    simp only [LP.lstep,ho,hr,hnp,Bool.false_eq_true,ite_false,hp.1,hp.2.1,
      Bool.and_self,Bool.not_true]
    rfl
  have hsub := LP.lstep_sub hstep view.graph.nd
  have hgraph : GraphRanked (step E o s) K := view.graph.ins_step E o u v hr hsub.2 hsub.1
    (SwapProof.mem_insertAt.2 (Or.inl rfl)) hp.2.2.1 hp.2.2.2
  have hnewu : RefRel (step E o s) K u (.atom o.id) := by
    apply RefRel.of_edge hp.2.2.1
    intro x y hu hy
    cases hu; cases hy
    exact ⟨(.atom x,.atom o.id,o.id,false),(insert_incoming hr o.id _).2
      (Or.inr (Or.inl ⟨rfl,rfl⟩)),rfl⟩
  have hnewv : RefRel (step E o s) K (.atom o.id) v := by
    apply RefRel.of_edge hp.2.2.2
    intro x y hx hv
    cases hx; cases hv
    exact ⟨(.atom o.id,.atom y,o.id,true),(insert_incoming hr y _).2
      (Or.inr (Or.inr ⟨rfl,rfl⟩)),rfl⟩
  have href : (Mochi.Lines.full D').Pairwise (RefRel (step E o s) K) := by
    have old : (Mochi.Lines.full D).Pairwise (RefRel (step E o s) K) :=
      view.refs.imp (fun h => h.expand (step_incIncl E o s) hsub.1)
    rw [hD] at old
    rw [hD']
    exact pairwise_insert_between _ _ _ u (.atom o.id) v
      (fun _ _ _ ha hb => ha.trans hsub.2 hb) old hnewu hnewv
  have hi0 : incoming s o.id = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro e he
    have he0 := (hs.inc o.id e).1 he
    have hb := SwapProof.before_mem (view.graph.edges e he0.1)
    rw [he0.2] at hb
    have hx : o.id ∈ L := by simpa [Mochi.Lines.full] using hb.2
    exact freshL hx
  have hmem (x : Nat) : x ∈ D' ↔ alive (step E o s) x = true := by
    have hnodes := DocRefs.insertChecked_nodes he (x+2)
    rw [hmodel'.links.nodes,hm.links.nodes] at hnodes
    simp only [docKeys_mem,beq_iff_eq,Nat.add_right_cancel_iff] at hnodes
    rw [causal_insert_alive hs hf fresh hi0 hr]
    simp only [Bool.or_eq_true]
    rw [← view.mem x]
    have hbool := Bool.eq_iff_iff.1 hnodes
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Nat.add_right_cancel_iff] at hbool ⊢
    constructor
    · intro hx
      rcases hbool.1 hx with heq | hold
      · exact Or.inl heq.symm
      · exact Or.inr hold
    · intro hx
      rcases hx with heq | hold
      · exact hbool.2 (Or.inl heq.symm)
      · exact hbool.2 (Or.inr hold)
  have hvLive : ∀ y, v = .atom y → alive s y = true := by
    intro y hy
    have hv : v ∈ Mochi.Lines.full D := by rw [hD]; simp
    rw [hy] at hv
    exact (view.mem y).1 (by simpa [Mochi.Lines.full] using hv)
  have hord : (step E o s).ops.foldlM (LP.lstep E) [] = some K := by
    rw [LP.step_ops,List.foldlM_append,view.order]
    change (LP.lstep E L o.id).bind (fun x => some x) = some K
    rw [hstep]
    rfl
  exact ⟨K,D',⟨hgraph,hord,filter_eq_of_refs hgraph hnd' href hmem,href,
    causal_insert_zombie hs hf fresh hi0 hr hvLive view.zombie⟩,hmodel',hread⟩

theorem FlatView.erase_checked {E : Env} {s : FL} {L D : List Nat} (view : FlatView E s L D)
    (hs : LP.Cons E s) {o : COp} {x : Nat}
    (ho : E.ops[o.id]? = some o) (hr : o.raw = .del x) (hsees : seesIncoming E o s x)
    {m out : DocRefs} (hm : m.OK (docKeys D)) (he : m.eraseChecked (x+2) = some out) :
    ∃ D', FlatView E (step E o s) L D' ∧ out.OK (docKeys D') ∧ out.read = D' := by
  obtain ⟨P,Q,u,v,hS,hmodel⟩ := DocRefs.eraseChecked_ok m (docKeys D) (x+2) hm he
  obtain ⟨D',hnd',hS',hread⟩ := DocRefs.read_ok hmodel
  have hmodel' : out.OK (docKeys D') := hS' ▸ hmodel
  have hD : Mochi.Lines.full D = P.map keyAnchor ++ keyAnchor u::.atom x::keyAnchor v::Q.map keyAnchor := by
    have hh := congrArg (List.map keyAnchor) hS
    simpa only [docKeys_anchors,List.map_append,List.map_cons,
      show keyAnchor (x+2) = .atom x from keyAnchor_aKey (.atom x)] using hh
  have hD' : Mochi.Lines.full D' = P.map keyAnchor ++ keyAnchor u::keyAnchor v::Q.map keyAnchor := by
    have hh := congrArg (List.map keyAnchor) hS'.symm
    simpa only [docKeys_anchors,List.map_append,List.map_cons] using hh
  have hdocSub : (Mochi.Lines.full D').Sublist (Mochi.Lines.full D) := by
    rw [hD',hD]
    exact (List.Sublist.refl _).append (List.Sublist.cons_cons _
      (List.Sublist.cons _ (List.Sublist.refl _)))
  have href : (Mochi.Lines.full D').Pairwise (RefRel (step E o s) L) :=
    (view.refs.imp (fun h => h.expand (step_incIncl E o s) (List.Sublist.refl _))).sublist hdocSub
  have hxlive : alive s x = true := by
    apply (view.mem x).1
    rw [←docKeys_mem D x,hS]
    simp
  have hgraph := view.graph.del_step E o x hr
  have hmem (y : Nat) : y ∈ D' ↔ alive (step E o s) y = true := by
    have hnodes := DocRefs.eraseChecked_nodes he (y+2)
    rw [hmodel'.links.nodes,hm.links.nodes] at hnodes
    simp only [docKeys_mem] at hnodes
    have hbool := Bool.eq_iff_iff.1 hnodes
    rw [causal_delete_alive hs hr hsees hxlive]
    by_cases hy : y = x
    · subst y
      simpa only [decide_eq_true_eq,beq_self_eq_true,Bool.not_true,Bool.and_false,
        Bool.false_eq_true,iff_false,ite_true] using hbool
    · rw [if_neg hy,←view.mem y]
      simpa only [decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,
        ne_eq,Nat.add_right_cancel_iff,Ne.symm hy,not_false_eq_true,true_and,and_true] using hbool
  have hxp : L.contains x = true := List.contains_iff_mem.2
    (view.graph.verts x (by
      have ht : s.verts.contains x = true ∧ (incoming s x).all (fun e => !deadE s e) = true := by
        simpa only [alive,Bool.and_eq_true] using hxlive
      exact ht.1))
  have hstep : LP.lstep E L o.id = some L := by simp only [LP.lstep,ho,hr,hxp,ite_true]
  have hord : (step E o s).ops.foldlM (LP.lstep E) [] = some L := by
    rw [LP.step_ops,List.foldlM_append,view.order]
    change (LP.lstep E L o.id).bind (fun x => some x) = some L
    rw [hstep]
    rfl
  exact ⟨D',⟨hgraph,hord,filter_eq_of_refs hgraph hnd' href hmem,href,
    causal_delete_zombie hs hr hsees view.zombie⟩,hmodel',hread⟩

theorem DocRefs.stepChecked_view {E : Env} {s : FL} {L D : List Nat} (view : FlatView E s L D)
    (hE : E.WF) (hs : LP.Cons E s) {o : COp} (ho : E.ops[o.id]? = some o)
    (hr : DocReady E s o) {m out : DocRefs} (hm : m.OK (docKeys D))
    (he : m.stepChecked o = some out) :
    ∃ K D', FlatView E (step E o s) K D' ∧ out.OK (docKeys D') ∧ out.read = D' := by
  cases hraw : o.raw with
  | ins u v =>
    exact view.insert_checked hE hs ho hraw hr.future hr.fresh hm
      (show m.insertChecked (aKey u) (o.id+2) (aKey v) = some out by
        simpa only [DocRefs.stepChecked,hraw] using he)
  | del x =>
    obtain ⟨D',hv,hm',ho'⟩ := view.erase_checked hs ho hraw (hr.sees hs x) hm
      (show m.eraseChecked (x+2) = some out by simpa only [DocRefs.stepChecked,hraw] using he)
    exact ⟨L,D',hv,hm',ho'⟩

theorem DocRefs.runChecked_view {E : Env} (hE : E.WF) :
    ∀ {s : FL} {ids : List Nat}, DocTrace E s ids → ∀ {L D : List Nat}, FlatView E s L D →
      LP.Cons E s → LP.HasOK s → ∀ {m out : DocRefs}, m.OK (docKeys D) →
        m.runChecked (fun i => E.ops[i]?) ids = some out →
        ∃ K D', FlatView E (apply E ids s) K D' ∧ out.OK (docKeys D') ∧ out.read = D' := by
  intro s ids trace
  induction trace with
  | nil s =>
    intro L D view hc hhas m out hm he
    change some m = some out at he
    cases he
    have hread := (m.links.read_ok D (view.graph.nd.sublist (by rw [←view.live]; exact List.filter_sublist)) hm.links)
    have hcount : m.count = D.length := by
      have := hm.count
      simp only [docKeys,List.length_append,List.length_cons,List.length_map,List.length_nil] at this
      omega
    exact ⟨L,D,view,hm,by unfold DocRefs.read; rw [hcount]; exact hread⟩
  | cons s i ids o hlook hid ready trace ih =>
    intro L D view hc hhas m out hm he
    have hlookup : E.ops[o.id]? = some o := hid.symm ▸ hlook
    have hfresh : s.has.contains i = false := by
      apply Bool.eq_false_iff.2
      intro hi
      exact ready.fresh (hid.symm ▸ ((hhas i).1 hi))
    have happly : apply E (i::ids) s = apply E ids (step E o s) := by
      simp only [apply,List.foldl_cons,hfresh,Bool.false_eq_true,ite_false,hlook]
    change ((E.ops[i]?).bind (fun o => m.stepChecked o)).bind
      (fun m' => m'.runChecked (fun i => E.ops[i]?) ids) = some out at he
    rw [hlook] at he
    change (m.stepChecked o).bind (fun m' => m'.runChecked (fun i => E.ops[i]?) ids) = some out at he
    cases hstep : m.stepChecked o with
    | none => rw [hstep] at he; cases he
    | some mid =>
      rw [hstep] at he
      change mid.runChecked (fun i => E.ops[i]?) ids = some out at he
      obtain ⟨M,Dm,vm,hmm,_⟩ := DocRefs.stepChecked_view view hE hc hlookup ready hm hstep
      rw [happly]
      exact ih vm (LP.cons_step hc hlook hid (hid ▸ ready.fresh)) (LP.hasOK_step hhas) hmm he

theorem docDelta_sound {E : Env} {s : FL} (hE : E.WF) (hc : LP.Cons E s) (hhas : LP.HasOK s)
    {ids D out : List Nat} (trace : DocTrace E s ids) (hD : FL.flatten E s = some D)
    (he : docDelta (fun i => E.ops[i]?) ids D = some out) :
    FL.flatten E (apply E ids s) = some out := by
  obtain ⟨L,view⟩ := FlatView.of_flatten hD
  have hnd : D.Nodup := by rw [←view.live]; exact view.graph.nd.sublist List.filter_sublist
  unfold docDelta at he
  cases hrun : DocRefs.runChecked (fun i => E.ops[i]?) ids (DocRefs.ofDoc D) with
  | none => rw [hrun] at he; cases he
  | some refs =>
    rw [hrun] at he
    change some refs.read = some out at he
    have hout : refs.read = out := Option.some.inj he
    obtain ⟨K,D',view',_,hread⟩ := DocRefs.runChecked_view hE trace view hc hhas (DocRefs.ofDoc_ok D hnd) hrun
    rw [view'.flatten,←hout,hread]

end Mochi.Impl.Fast.FL

namespace Mochi.Impl.Fast
open Mochi.Lines

def FState.BeforeAt (st : FState) (h j : Nat) (s : FL) : Prop :=
  ∀ i ∈ s.ops, ∀ co, st.env.ops[i]? = some co →
    co.chg ∈ st.env.anc.getD h {} ∨ co.chg = h ∧ co.pos < j

theorem FState.BeforeAt.ready {st : FState} (I : st.Inv) {h j : Nat} {s : FL}
    (hb : st.BeforeAt h j s) {o : COp} (ho : st.env.ops[o.id]? = some o)
    (hchg : o.chg = h) (hpos : o.pos = j) : FL.DocReady st.env s o := by
  have hself : (st.env.anc.getD h {}).contains h = false := by
    apply Bool.eq_false_iff.2
    intro hx
    exact I.ancIrr h (Std.TreeSet.contains_iff_mem.1 hx)
  have relations (i : Nat) (hi : i ∈ s.ops) (co : COp) (hco : st.env.ops[i]? = some co) :
      st.env.hb co o = true ∧ st.env.hb o co = false := by
    rcases hb i hi co hco with ha | ⟨hc,hp⟩
    · have hne : co.chg ≠ h := by intro he; rw [he] at ha; exact I.ancIrr h ha
      have hanc : (st.env.anc.getD h {}).contains co.chg = true := Std.TreeSet.contains_iff_mem.2 ha
      have hrev : (st.env.anc.getD co.chg {}).contains h = false := by
        apply Bool.eq_false_iff.2
        intro hr
        exact I.ancIrr h (Std.TreeSet.contains_iff_mem.1 (I.anc_trans h co.chg hanc h hr))
      constructor
      · simp only [Env.hb,hchg,hanc,Bool.or_true]
      · simp only [Env.hb,hchg,beq_eq_false_iff_ne.2 (Ne.symm hne),Bool.false_and,hrev,Bool.false_or]
    · have hlt : ¬j < co.pos := by omega
      constructor
      · simp only [Env.hb,hchg,hc,beq_self_eq_true,Bool.true_and,hpos,
          decide_eq_true hp,Bool.true_or]
      · simp only [Env.hb,hchg,hc,beq_self_eq_true,Bool.true_and,hpos,
          decide_eq_false hlt,hself,Bool.false_or]
  refine ⟨?_,?_,?_⟩
  · intro hi
    rcases hb o.id hi o ho with ha | ⟨hc,hp⟩
    · rw [hchg] at ha; exact I.ancIrr h ha
    · rw [hpos] at hp; omega
  · exact fun i hi co hco => (relations i hi co hco).2
  · exact fun i hi co hco => (relations i hi co hco).1

theorem FState.BeforeAt.step {st : FState} {h j : Nat} {s : FL}
    (hb : st.BeforeAt h j s) {o : COp} (ho : st.env.ops[o.id]? = some o)
    (hchg : o.chg = h) (hpos : o.pos = j) : st.BeforeAt h (j+1) (FL.step st.env o s) := by
  intro i hi co hco
  rw [LP.step_ops] at hi
  rcases List.mem_append.1 hi with hi | hi
  · rcases hb i hi co hco with ha | ⟨hc,hp⟩
    · exact Or.inl ha
    · exact Or.inr ⟨hc,by omega⟩
  · have he : i = o.id := List.mem_singleton.1 hi
    subst i
    have he : co = o := Option.some.inj (hco.symm.trans ho)
    subst co
    exact Or.inr ⟨hchg,by rw [hpos]; omega⟩

theorem FState.BeforeAt.parent {st : FState} (I : st.Inv) {n h : Nat}
    (hn : n ∈ st.main.toList) {child : CObj} (hchild : st.changes[h]? = some child)
    (hd : child.deps = [n]) (k : String) (ks : List String) :
    st.BeforeAt h 0 (st.snapAt n (k::ks)).asLines := by
  intro i hi co hco
  have hi' : i ∈ FState.frcIds (k::ks) (st.snapAt n (k::ks)) := hi
  obtain ⟨c,hc,hi⟩ := (I.snapIds n hn (k::ks) i).1 hi'
  have hreg : st.changes.contains c = true := by
    rcases hc with he | ha
    · rw [he]; exact I.mainReg n hn
    · exact I.ancReg n c ha
  obtain ⟨obj,hobj⟩ : ∃ obj, st.changes[c]? = some obj := by
    cases hx : st.changes[c]? with
    | none => rw [Std.HashMap.contains_eq_isSome_getElem?,hx] at hreg; cases hreg
    | some obj => exact ⟨obj,rfl⟩
  obtain ⟨j,hj,hid⟩ := I.mem_lineIds hobj hi
  have hlookup := I.opsReg c obj hobj k ks j hj
  rw [hid] at hlookup
  have hcoeq : co = ⟨i,((atKey obj.edits (k::ks))[j]).lraw,c,j⟩ := by
    apply Option.some.inj
    simpa only [hid] using hco.symm.trans hlookup
  have hcc : co.chg = c := by rw [hcoeq]
  apply Or.inl
  rw [hcc]
  apply (I.ancEq h child hchild c).2
  exact ⟨n,by rw [hd]; simp,hc⟩

theorem FState.BeforeAt.trace {st : FState} (I : st.Inv) {h : Nat} :
    ∀ (ids : List Nat) (j : Nat) (s : FL), st.BeforeAt h j s →
      (∀ t (ht : t < ids.length), ∃ co, st.env.ops[ids[t]]? = some co ∧
        co.id = ids[t] ∧ co.chg = h ∧ co.pos = j+t) → FL.DocTrace st.env s ids := by
  intro ids
  induction ids with
  | nil => intro j s hb hl; exact .nil s
  | cons i ids ih =>
    intro j s hb hl
    obtain ⟨o,ho,hid,hchg,hpos⟩ := hl 0 (by simp)
    have ho' : st.env.ops[o.id]? = some o := by simpa only [hid,List.getElem_cons_zero] using ho
    have hpos' : o.pos = j := by simpa only [Nat.add_zero] using hpos
    refine .cons s i ids o ho hid (hb.ready I ho' hchg hpos') ?_
    apply ih (j+1) _ (hb.step ho' hchg hpos')
    intro t ht
    obtain ⟨co,hco,hcid,hcc,hcp⟩ := hl (t+1) (by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using ht)
    exact ⟨co,hco,hcid,hcc,by omega⟩

theorem FState.Inv.child_trace {st : FState} (I : st.Inv) {n h : Nat}
    (hn : n ∈ st.main.toList) {child : CObj} (hchild : st.changes[h]? = some child)
    (hd : child.deps = [n]) (k : String) (ks : List String) :
    FL.DocTrace st.env (st.snapAt n (k::ks)).asLines (st.lineIds h (k::ks)) := by
  rw [I.lineIds h child hchild k ks]
  apply FState.BeforeAt.trace I _ 0 _ (FState.BeforeAt.parent I hn hchild hd k ks)
  intro t ht
  have ht' : t < (atKey child.edits (k::ks)).length := by simpa only [List.length_map] using ht
  refine ⟨⟨((atKey child.edits (k::ks))[t]).id,((atKey child.edits (k::ks))[t]).lraw,h,t⟩,?_,?_,rfl,by simp⟩
  · simpa only [List.getElem_map] using I.opsReg h child hchild k ks t ht'
  · simp only [List.getElem_map]

end Mochi.Impl.Fast

#print axioms Mochi.Impl.Fast.FL.docDelta_sound
#print axioms Mochi.Impl.Fast.FState.Inv.child_trace
