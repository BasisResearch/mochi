import Mochi.Impl.Fast.Proof.StoreBase

/-!
# Fast line snapshots under a larger environment

Submitting a change registers new ops and a new change in the `Env`. A line
snapshot built before only ever looks up its own ops (the deletes recorded in
`dels`, the creators of the edges in `inc`) and their changes' ancestors, so
building it again under the larger `Env` gives the same snapshot
(`apply_congr`). With it, canonical snapshots stay canonical.
-/

namespace Mochi.Impl.Fast

open Mochi.Lines

namespace FL

/-- Every op a snapshot's indexes mention is one of its ops. -/
def Refs (s : FL) : Prop :=
  (∀ y q, q ∈ s.dels.getD y [] → q ∈ s.ops) ∧ (∀ x e, e ∈ s.inc.getD x [] → FEdge.creator e ∈ s.ops)

theorem refs_empty : Refs FL.empty :=
  ⟨fun _ _ h => by simp [FL.empty] at h, fun _ _ h => by simp [FL.empty] at h⟩

/-- `E'` agrees with `E` on op `q`. -/
def Agree (E E' : Env) (q : Nat) : Prop :=
  E'.ops[q]? = E.ops[q]? ∧ ∀ c, E.ops[q]? = some c → E'.anc.getD c.chg {} = E.anc.getD c.chg {}

def insBase (o : COp) (s : FL) (u v : Anchor) : FL :=
  let s1 : FL := { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id }
  addEdge (addEdge { s1 with verts := s1.verts.insert o.id } (u, .atom o.id, o.id, false))
    (.atom o.id, v, o.id, true)

def delBase (o : COp) (s : FL) (x : Nat) : FL :=
  let s1 : FL := { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id }
  { s1 with dels := s1.dels.insert x (o.id :: s1.dels.getD x []) }

def delKills (E : Env) (o : COp) (t : FL) (x : Nat) : List FEdge :=
  (t.inc.getD x []).filter fun e => match E.ops[e.creator]? with
    | some c => E.hb c o
    | none => false

theorem step_ins {E : Env} {o : COp} {s : FL} {u v : Anchor} (h : o.raw = .ins u v) :
    step E o s = killIns E o (killIns E o (insBase o s u v) (u, .atom o.id, o.id, false))
      (.atom o.id, v, o.id, true) := by
  unfold step
  split
  · next u' v' h' =>
    rw [h] at h'; cases h'; rfl
  · next x h' => rw [h] at h'; cases h'

theorem step_del {E : Env} {o : COp} {s : FL} {x : Nat} (h : o.raw = .del x) :
    step E o s = { delBase o s x with
      dead := (delKills E o (delBase o s x) x).foldl (fun d e => d.insert (eKey e)) (delBase o s x).dead } := by
  unfold step
  split
  · next u' v' h' => rw [h] at h'; cases h'
  · next x' h' => rw [h] at h'; cases h'; rfl

theorem any_congr' {α} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons]
    rw [h a (.head _), any_congr' fun x hx => h x (.tail _ hx)]

theorem hb_congr {E E' : Env} {a b : COp} (h : E'.anc.getD b.chg {} = E.anc.getD b.chg {}) :
    E'.hb a b = E.hb a b := by
  simp only [Env.hb, h]

theorem killIns_congr {E E' : Env} {o : COp} {t : FL} (e : FEdge)
    (h : ∀ y q, q ∈ t.dels.getD y [] → Agree E E' q) : killIns E' o t e = killIns E o t e := by
  unfold killIns
  split
  · next y _ =>
    congr 2
    apply any_congr'
    intro q hq
    obtain ⟨h1, h2⟩ := h y q hq
    rw [h1]
    split
    · next c hc => exact hb_congr (h2 c hc)
    · rfl
  · rfl

theorem killIns_dels (E : Env) (o : COp) (t : FL) (e : FEdge) : (killIns E o t e).dels = t.dels := by
  unfold killIns; split
  · split <;> rfl
  · rfl

theorem killIns_ops (E : Env) (o : COp) (t : FL) (e : FEdge) : (killIns E o t e).opsRev = t.opsRev := by
  unfold killIns; split
  · split <;> rfl
  · rfl

theorem killIns_inc (E : Env) (o : COp) (t : FL) (e : FEdge) : (killIns E o t e).inc = t.inc := by
  unfold killIns; split
  · split <;> rfl
  · rfl

theorem insBase_dels (o : COp) (s : FL) (u v : Anchor) : (insBase o s u v).dels = s.dels := by
  unfold insBase addEdge; split <;> split <;> rfl

theorem insBase_ops (o : COp) (s : FL) (u v : Anchor) : (insBase o s u v).opsRev = o.id :: s.opsRev := by
  unfold insBase addEdge; split <;> split <;> rfl

theorem step_congr {E E' : Env} {o : COp} {s : FL} (hr : Refs s) (hs : ∀ q ∈ s.ops, Agree E E' q)
    (ho : E'.anc.getD o.chg {} = E.anc.getD o.chg {}) : step E' o s = step E o s := by
  cases h : o.raw with
  | ins u v =>
    rw [step_ins h, step_ins h]
    have hd : ∀ y q, q ∈ (insBase o s u v).dels.getD y [] → Agree E E' q := by
      intro y q hq; rw [insBase_dels] at hq; exact hs q (hr.1 y q hq)
    rw [killIns_congr _ hd, killIns_congr _ (by rw [killIns_dels]; exact hd)]
  | del x =>
    rw [step_del h, step_del h]
    have : delKills E' o (delBase o s x) x = delKills E o (delBase o s x) x := by
      unfold delKills
      apply List.filter_congr
      intro e he
      have hc : FEdge.creator e ∈ s.ops := hr.2 x e (by simpa [delBase] using he)
      obtain ⟨h1, _⟩ := hs _ hc
      rw [h1]
      cases E.ops[FEdge.creator e]? with
      | none => rfl
      | some c => exact hb_congr ho
    rw [this]

theorem ops_cons (s : FL) (i : Nat) (t : FL) (h : t.opsRev = i :: s.opsRev) : t.ops = s.ops ++ [i] := by
  simp [ops, h]

theorem addEdge_inc (s : FL) (e' : FEdge) {x : Nat} {e : FEdge}
    (h : e ∈ (addEdge s e').inc.getD x []) : e = e' ∨ e ∈ s.inc.getD x [] := by
  unfold addEdge at h
  split at h
  · next y _ =>
    simp only [Std.TreeMap.getD_insert] at h
    split at h
    · next hy =>
      have hyx : y = x := Nat.compare_eq_eq.1 hy
      subst hyx
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr h
    · exact .inr h
  · exact .inr h

theorem refs_step (E : Env) (o : COp) {s : FL} (hr : Refs s) : Refs (step E o s) := by
  have hops := step_ops E o s
  cases h : o.raw with
  | ins u v =>
    rw [step_ins h] at hops ⊢
    refine ⟨fun y q hq => ?_, fun x e he => ?_⟩
    · rw [hops]
      rw [killIns_dels, killIns_dels, insBase_dels] at hq
      exact List.mem_append_left _ (hr.1 y q hq)
    · rw [hops]
      rw [killIns_inc, killIns_inc] at he
      unfold insBase at he
      rcases addEdge_inc _ _ he with he | he
      · subst he; exact List.mem_append_right _ (.head _)
      · rcases addEdge_inc _ _ he with he | he
        · subst he; exact List.mem_append_right _ (.head _)
        · exact List.mem_append_left _ (hr.2 x e he)
  | del x =>
    rw [step_del h] at hops ⊢
    refine ⟨fun y q hq => ?_, fun x' e he => ?_⟩
    · rw [hops]
      simp only [delBase, Std.TreeMap.getD_insert] at hq
      split at hq
      · next hy =>
        have hyx : x = y := Nat.compare_eq_eq.1 hy
        subst hyx
        rcases List.mem_cons.1 hq with hq | hq
        · subst hq; exact List.mem_append_right _ (.head _)
        · exact List.mem_append_left _ (hr.1 x q hq)
      · exact List.mem_append_left _ (hr.1 y q hq)
    · rw [hops]
      exact List.mem_append_left _ (hr.2 x' e he)

theorem apply_cons (E : Env) (i : Nat) (l : List Nat) (s : FL) :
    apply E (i :: l) s = apply E l (if s.has.contains i then s else match E.ops[i]? with
      | some o => step E o s | none => s) := rfl

/-- Building again under an agreeing environment gives the same snapshot. -/
theorem apply_congr {E E' : Env} (hreg : ∀ (i : Nat) (o : COp), E.ops[i]? = some o → o.id = i) :
    ∀ (l : List Nat) (s : FL), Refs s → (∀ q ∈ s.ops ++ l, Agree E E' q) → apply E' l s = apply E l s
  | [], _, _, _ => rfl
  | i :: l, s, hr, ha => by
    rw [apply_cons, apply_cons]
    have hai := ha i (List.mem_append_right _ (.head _))
    have ha' : ∀ q ∈ s.ops ++ l, Agree E E' q := fun q hq => ha q (by
      rcases List.mem_append.1 hq with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (.tail _ h))
    by_cases hc : s.has.contains i = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact apply_congr hreg l s hr ha'
    · rw [ite_eq_right hc, ite_eq_right hc, hai.1]
      cases ho : E.ops[i]? with
      | none => exact apply_congr hreg l s hr ha'
      | some o =>
        simp only
        rw [step_congr hr (fun q hq => ha q (List.mem_append_left _ hq)) (hai.2 o ho)]
        refine apply_congr hreg l _ (refs_step E o hr) fun q hq => ?_
        rw [step_ops] at hq
        rcases List.mem_append.1 hq with h | h
        · rcases List.mem_append.1 h with h | h
          · exact ha q (List.mem_append_left _ h)
          · rw [List.mem_singleton.1 h, hreg i o ho]; exact hai
        · exact ha' q (List.mem_append_right _ h)

theorem refs_apply (E : Env) : ∀ (l : List Nat) (s : FL), Refs s → Refs (apply E l s)
  | [], _, h => h
  | i :: l, s, hr => by
    rw [apply_cons]
    apply refs_apply E l
    split
    · exact hr
    · split
      · exact refs_step E _ hr
      · exact hr

theorem refs_join (E : Env) (a b : FL) (ha : Refs a) : Refs (join E a b) := by
  unfold join; split
  · exact ha
  · exact refs_apply E _ a ha

/-- A canonical snapshot whose ops agree stays canonical under a larger environment. -/
theorem canon_congr {E E' : Env} (hreg : ∀ (i : Nat) (o : COp), E.ops[i]? = some o → o.id = i) {s : FL}
    (hs : Canon E s) (ha : ∀ q ∈ s.ops, Agree E E' q) : Canon E' s := by
  unfold Canon at *
  rw [apply_congr hreg s.ops FL.empty refs_empty (by simpa [FL.empty, ops] using ha)]
  exact hs

theorem refs_of_canon {E : Env} {s : FL} (hs : Canon E s) : Refs s := by
  rw [hs]; exact refs_apply E _ _ refs_empty

end FL

end Mochi.Impl.Fast
