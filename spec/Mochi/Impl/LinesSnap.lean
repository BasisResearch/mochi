import Mochi.Lines.Incremental
import Mochi.Store.Snapshot
import Std.Data.HashMap

/-!
# Line snapshots over the incremental graph `G`

A line snapshot keeps Track 1's explicit graph state `G` together with the
list of ops it was built from. Ops are applied one at a time by `step`, the
total, order-independent form of `Incr.apply`:

* an insert adds its vertex and two edges, plus the kills of those edges by
  deletes already present that saw the insert (none in an hb-respecting
  order, where `step` is exactly `Incr.apply`: `step_eq_apply`);
* a delete adds the kills of the edges it saw into its line.

`step` never fails, so landing an arbitrary change is total (T1). Merging two
snapshots applies the ops of the second that the first lacks (`join`).

Theorems:

* `inv_*`: every snapshot's `G` has exactly the vertices, edges and kills of
  `canon ops`, the set-defined state of its ops (up to list order and
  repetition).
* `abs_apply`, `abs_join`: the snapshot abstracts to the Level A view
  `linesKind.render ops`, and `apply`/`join` are the view's merge. These are
  the laws the store refinement (`Impl/Store.lean`) needs.
* `denotes_iff`: reading the graggle off `G` gives the Level A view's
  denotation.
* `build_eq`: on a well-formed history, applying its ops from empty gives
  exactly Track 1's `build`.
-/

namespace Mochi.Impl.LinesS

open Mochi.Lines Mochi.Lines.Incr

structure LSnap where
  ops : List Op
  g : G

namespace LSnap

def empty : LSnap := ⟨[], G.empty⟩

/-- The two edges an insert creates. -/
def newEdges (o : Op) (u v : Anchor) : List Edge := [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩]

/-- Apply one op (total `Incr.apply`). -/
def step (o : Op) (s : LSnap) : LSnap :=
  match o.raw with
  | .ins u v =>
    let es := newEdges o u v
    ⟨s.ops ++ [o], ⟨s.g.verts ++ [o.id], s.g.edges ++ es, s.g.kills ++ s.ops.flatMap (killsBy es)⟩⟩
  | .del _ => ⟨s.ops ++ [o], ⟨s.g.verts, s.g.edges, s.g.kills ++ killsBy s.g.edges o⟩⟩

/-- Apply a list of ops, skipping ops already present. -/
def apply (l : List Op) (s : LSnap) : LSnap :=
  l.foldl (fun s o => if s.ops.contains o then s else step o s) s

/-- Merge: apply the ops of `b` that `a` lacks. -/
def join (a b : LSnap) : LSnap := apply b.ops a

/-- The Level A view. -/
def abs (s : LSnap) : Store.Graggle := Store.render s.ops

/-- Same vertices, edges and kills, up to order and repetition. -/
def Same (g h : G) : Prop :=
  (∀ x, x ∈ g.verts ↔ x ∈ h.verts) ∧ (∀ e, e ∈ g.edges ↔ e ∈ h.edges) ∧
    (∀ k, k ∈ g.kills ↔ k ∈ h.kills)

/-- `G` is the set-defined state of the ops. -/
def Inv (s : LSnap) : Prop := Same s.g (canon s.ops)

/-! ## Helpers -/

section Helpers
open Proof

theorem killsBy_ins {es : List Edge} {o : Op} {u v : Anchor} (hr : o.raw = .ins u v) :
    killsBy es o = [] := by
  simp [killsBy, hr]

theorem mem_killsBy_append {A B : List Edge} {q : Op} {k : Edge × OpId} :
    k ∈ killsBy (A ++ B) q ↔ k ∈ killsBy A q ∨ k ∈ killsBy B q := by
  obtain ⟨e, i⟩ := k
  simp only [mem_killsBy, List.mem_append, or_and_right]

theorem mem_killsBy_congr {A B : List Edge} (h : ∀ e, e ∈ A ↔ e ∈ B) {q : Op}
    {k : Edge × OpId} : k ∈ killsBy A q ↔ k ∈ killsBy B q := by
  obtain ⟨e, i⟩ := k
  simp only [mem_killsBy, h]

theorem any_congr_mem {α} {f g : α → Bool} {l l' : List α} (hl : ∀ a, a ∈ l ↔ a ∈ l')
    (h : ∀ a ∈ l', f a = g a) : l.any f = l'.any g := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hf⟩
    exact ⟨a, (hl a).1 ha, by rw [← h a ((hl a).1 ha)]; exact hf⟩
  · rintro ⟨a, ha, hg⟩
    exact ⟨a, (hl a).2 ha, by rw [h a ha]; exact hg⟩

theorem all_congr_mem {α} {f g : α → Bool} {l l' : List α} (hl : ∀ a, a ∈ l ↔ a ∈ l')
    (h : ∀ a ∈ l', f a = g a) : l.all f = l'.all g := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  constructor
  · intro hf a ha
    rw [← h a ha]; exact hf a ((hl a).2 ha)
  · intro hg a ha
    rw [h a ((hl a).1 ha)]; exact hg a ((hl a).1 ha)

theorem Same.dead {ops : List Op} {g : G} (hg : LSnap.Same g (canon ops)) {e : Edge}
    (he : e ∈ edges ops) : g.dead e = e.dead ops :=
  (any_congr_mem hg.2.2 fun _ _ => rfl).trans (dead_canon he)

theorem Same.incoming {g h : G} (hs : LSnap.Same g h) (x : OpId) :
    ∀ e, e ∈ g.incoming x ↔ e ∈ h.incoming x := by
  intro e
  simp only [G.incoming, List.mem_filter, hs.2.1 e]

theorem alive_eq' {ops : List Op} {g : G} (hg : LSnap.Same g (canon ops)) (x : OpId) :
    g.alive x = alive ops x := by
  unfold G.alive alive
  congr 1
  · apply Bool.eq_iff_iff.2
    rw [List.contains_iff_mem, decide_eq_true_iff]
    exact hg.1 x
  · refine all_congr_mem (hg.incoming x) fun e hm => ?_
    rw [hg.dead (List.mem_filter.1 hm).1]

theorem zombie_eq' {ops : List Op} {g : G} (hg : LSnap.Same g (canon ops)) :
    g.zombie = graggleZombie ops := by
  unfold G.zombie graggleZombie
  refine any_congr_mem hg.1 fun x _ => ?_
  have hm : ∀ e ∈ incoming ops x, e ∈ edges ops := fun e h => (List.mem_filter.1 h).1
  rw [any_congr_mem (hg.incoming x) (fun e h => hg.dead (hm e h)),
    any_congr_mem (hg.incoming x) (fun e h => by rw [hg.dead (hm e h)])]
  rfl

theorem reach_iff' {ops : List Op} {g : G} (hg : LSnap.Same g (canon ops)) (a b : Anchor) :
    g.Reach a b ↔ Reach ops a b := by
  constructor
  · intro r
    induction r with
    | edge hm => exact .edge ((hg.2.1 _).1 hm)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro r
    induction r with
    | edge hm => exact .edge ((hg.2.1 _).2 hm)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem g_denotes_iff {ops : List Op} {g : G} (hg : LSnap.Same g (canon ops)) (d : Doc) :
    g.Denotes d ↔ GraggleDenotes ops d := by
  unfold G.Denotes GraggleDenotes
  simp only [alive_eq' hg, zombie_eq' hg, reach_iff' hg]

end Helpers

theorem inv_empty : Inv empty := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp [empty, G.empty, canon, inserted, edges, killsOf]

theorem inv_step {s : LSnap} (o : Op) (h : Inv s) : Inv (step o s) := by
  obtain ⟨hv, he, hk⟩ := h
  unfold step
  split
  · rename_i u v hr
    refine ⟨fun x => ?_, fun e => ?_, fun k => ?_⟩
    · simp only [canon, Proof.inserted_append, Proof.inserted_ins hr, List.mem_append, hv]
    · simp only [canon, edges_append, edges_ins hr, newEdges, List.mem_append, he]
    · simp only [canon, killsOf, edges_append, edges_ins hr, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, killsBy_ins hr, List.append_nil, List.mem_append, hk, newEdges]
      simp only [List.mem_flatMap, mem_killsBy_append, and_or_left, exists_or]
  · rename_i x hr
    refine ⟨fun y => ?_, fun e => ?_, fun k => ?_⟩
    · simp only [canon, Proof.inserted_append, Proof.inserted_del hr, List.append_nil, hv]
    · simp only [canon, edges_append, edges_del hr, List.append_nil, he]
    · simp only [canon, killsOf_snoc_del hr, List.mem_append, hk, mem_killsBy_congr he]

theorem inv_apply {s : LSnap} (l : List Op) (h : Inv s) : Inv (apply l s) := by
  induction l generalizing s with
  | nil => exact h
  | cons o l ih =>
    simp only [apply, List.foldl_cons]
    apply ih
    split
    · exact h
    · exact inv_step o h

theorem inv_join {a : LSnap} (b : LSnap) (h : Inv a) : Inv (join a b) := inv_apply _ h

theorem mem_apply_ops {s : LSnap} {l : List Op} {o : Op} :
    o ∈ (apply l s).ops ↔ o ∈ s.ops ∨ o ∈ l := by
  induction l generalizing s with
  | nil => simp [apply]
  | cons p l ih =>
    simp only [apply, List.foldl_cons] at ih ⊢
    rw [ih]
    split
    · rename_i hc
      have := List.contains_iff_mem.1 hc
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl this
        · exact .inr h
    · have hops : (step p s).ops = s.ops ++ [p] := by unfold step; split <;> rfl
      rw [hops]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr (.inl rfl)
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inl h)
        · exact .inl (.inr rfl)
        · exact .inr h

theorem abs_empty : abs empty = Store.linesMerge.empty := rfl

theorem abs_apply (l : List Op) (s : LSnap) :
    abs (apply l s) = Store.linesMerge.join (abs s) (Store.linesKind.render l) := by
  show Store.render (apply l s).ops = Store.union (Store.render s.ops) (Store.render l)
  rw [← Store.render_append]
  exact Store.render_perm fun o => by rw [mem_apply_ops, List.mem_append]

theorem abs_join (a b : LSnap) : abs (join a b) = Store.linesMerge.join (abs a) (abs b) := by
  exact abs_apply b.ops a

/-- The graggle read off `G` is the Level A view's. -/
theorem denotes_iff {s : LSnap} (h : Inv s) (d : Doc) : s.g.Denotes d ↔ (abs s).Denotes d := by
  exact (g_denotes_iff h d).trans (Store.denotes_iff s.ops d).symm

/-- In an hb-respecting order, `step` is Track 1's `apply`. -/
theorem step_eq_apply {s : LSnap} {o : Op} {g' : G} (ha : Incr.apply o s.g = some g')
    (hhb : ∀ q ∈ s.ops, hb o q = false) : (step o s).g = g' := by
  unfold Incr.apply at ha
  unfold step
  split
  · rename_i u v hr
    rw [hr] at ha
    simp only at ha
    split at ha
    · cases ha
      have : s.ops.flatMap (killsBy (newEdges o u v)) = [] := by
        apply List.flatMap_eq_nil_iff.2
        intro q hq
        unfold killsBy
        split
        · have := hhb q hq
          simp [newEdges, this]
        · rfl
      simp only at this ⊢
      rw [this, List.append_nil]; rfl
    · cases ha
  · rename_i x hr
    rw [hr] at ha
    simp only at ha
    split at ha
    · cases ha
      simp [killsBy, hr]
    · cases ha

/-- On a well-formed history, `apply` from empty is Track 1's `build`. -/
theorem build_eq {ops : List Op} (h : Hist ops) : build ops = some (apply ops empty).g := by
  obtain ⟨hnd, -, hpw, -⟩ := Proof.hist_basic h
  have hres : respects ops = true := Proof.respects_of_pairwise hpw
  suffices key : ∀ l B, l ++ B = ops →
      build l = some (apply l empty).g ∧ (apply l empty).ops = l by
    exact (key ops [] (List.append_nil _)).1
  intro l
  obtain ⟨r, rfl⟩ : ∃ r, l = r.reverse := ⟨l.reverse, by simp⟩
  induction r with
  | nil => intro _ _; exact ⟨rfl, rfl⟩
  | cons o r ih =>
    intro B hB
    rw [List.reverse_cons] at hB ⊢
    generalize r.reverse = l at ih hB ⊢
    have hB' : l ++ o :: B = ops := by simpa using hB
    obtain ⟨ihb, iho⟩ := ih (o :: B) hB'
    have hnot : o ∉ l := by
      intro hm
      have hndl := hnd
      rw [← hB', List.map_append, List.map_cons] at hndl
      exact (List.nodup_append.1 hndl).2.2 _ (List.mem_map_of_mem hm) _ (List.mem_cons_self ..) rfl
    have happ : apply (l ++ [o]) empty = step o (apply l empty) := by
      rw [apply, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      show (if (apply l empty).ops.contains o = true then _ else _) = _
      rw [iho]
      have : l.contains o = false := by
        cases hc : l.contains o
        · rfl
        · exact absurd (List.contains_iff_mem.1 hc) hnot
      rw [this]; rfl
    have hbp : build (l ++ [o]) = some (canon (l ++ [o])) :=
      build_prefix h (B := B) (by rw [List.append_assoc]; simp [hB']) (by
        rw [List.append_assoc]; simpa [hB'] using hres)
    have hstep : Incr.apply o (apply l empty).g = some (canon (l ++ [o])) := by
      rw [← hbp, build_snoc, ihb]; rfl
    have hhb : ∀ q ∈ (apply l empty).ops, hb o q = false := by
      intro q hq
      rw [iho] at hq
      have hpw' := hpw
      rw [← hB'] at hpw'
      have := (List.pairwise_append.1 hpw').2.2 q hq o (List.mem_cons_self ..)
      simp only [hb]
      cases hc : q.past.contains o.id
      · rfl
      · exact absurd (List.contains_iff_mem.1 hc) this
    refine ⟨?_, ?_⟩
    · rw [happ, step_eq_apply hstep hhb]; exact hbp
    · rw [happ]
      have hops : (step o (apply l empty)).ops = (apply l empty).ops ++ [o] := by
        unfold step; split <;> rfl
      rw [hops, iho]

/-! ## Applying in linear time

`apply` checks `s.ops.contains o`, appends to three lists and, for an insert,
scans every op for deletes that kill its edges: quadratic in the snapshot.
The landing engine replays the store through it on every `land`
(`Agent/Engine.lean`), so `applyF` computes the same snapshot with the new
items accumulated in reverse, the ops indexed by id for the membership test,
and the deletes kept apart (the only ops whose kills are not empty,
`killsBy_ins`). `applyF_eq`: it is `apply`; it replaces `apply` (and `join`)
in compiled code (`@[csimp]`). A delete still filters the edges, so the cost
is linear in the ops plus deletes × edges. -/

def isDelOp (o : Op) : Bool := match o.raw with
  | .del _ => true
  | .ins _ _ => false

/-- The new items since `base`, newest first, the deletes (newest first) and
the ops by id. -/
structure Acc where
  base : LSnap
  newRev : List Op
  vRev : List OpId
  eRev : List Edge
  kRev : List (List (Edge × OpId))
  dels : List Op
  byId : Std.HashMap Nat (List Op)

def Acc.abs (a : Acc) : LSnap :=
  ⟨a.base.ops ++ a.newRev.reverse,
    ⟨a.base.g.verts ++ a.vRev.reverse, a.base.g.edges ++ a.eRev.reverse, a.base.g.kills ++ a.kRev.reverse.flatten⟩⟩

def indexOps (l : List Op) : Std.HashMap Nat (List Op) :=
  l.foldl (fun m o => m.insert o.id (o :: m.getD o.id [])) {}

def Acc.init (s : LSnap) : Acc := ⟨s, [], [], [], [], (s.ops.filter isDelOp).reverse, indexOps s.ops⟩

def Acc.step (a : Acc) (o : Op) : Acc :=
  if (a.byId.getD o.id []).contains o then a else
  let byId := a.byId.insert o.id (o :: a.byId.getD o.id [])
  match o.raw with
  | .ins u v =>
    let es := newEdges o u v
    { a with newRev := o :: a.newRev, vRev := o.id :: a.vRev, eRev := es.reverse ++ a.eRev,
             kRev := a.dels.reverse.flatMap (killsBy es) :: a.kRev, byId }
  | .del _ =>
    { a with newRev := o :: a.newRev, kRev := killsBy (a.base.g.edges ++ a.eRev.reverse) o :: a.kRev,
             dels := o :: a.dels, byId }

def applyF (l : List Op) (s : LSnap) : LSnap := (l.foldl Acc.step (Acc.init s)).abs

/-- The index lists, at each id, the ops with that id. -/
def Acc.Inv (a : Acc) : Prop :=
  a.dels.reverse = a.abs.ops.filter isDelOp ∧ ∀ i o, o ∈ a.byId.getD i [] ↔ o ∈ a.abs.ops ∧ o.id = i

theorem mem_getD_insert_cons (m : Std.HashMap Nat (List Op)) (k i : Nat) (o p : Op) :
    p ∈ (m.insert k (o :: m.getD k [])).getD i [] ↔ (p = o ∧ k = i) ∨ p ∈ m.getD i [] := by
  rw [Std.HashMap.getD_insert]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem indexOps_mem : ∀ (l : List Op) (m : Std.HashMap Nat (List Op)) (i : Nat) (p : Op),
    p ∈ (l.foldl (fun m o => m.insert o.id (o :: m.getD o.id [])) m).getD i [] ↔
      (p ∈ l ∧ p.id = i) ∨ p ∈ m.getD i []
  | [], _, _, _ => by simp
  | o :: l, m, i, p => by
    rw [List.foldl_cons, indexOps_mem l _ i p, mem_getD_insert_cons]
    constructor
    · rintro ((⟨h1, h2⟩) | (⟨rfl, rfl⟩ | h))
      · exact .inl ⟨List.mem_cons_of_mem _ h1, h2⟩
      · exact .inl ⟨List.mem_cons_self .., rfl⟩
      · exact .inr h
    · rintro (⟨h1, h2⟩ | h)
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact .inr (.inl ⟨rfl, h2⟩)
        · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr h)

theorem init_abs (s : LSnap) : (Acc.init s).abs = s := by
  simp [Acc.init, Acc.abs]

theorem init_inv (s : LSnap) : (Acc.init s).Inv := by
  refine ⟨?_, fun i o => ?_⟩
  · simp [Acc.init, Acc.abs]
  · show o ∈ (indexOps s.ops).getD i [] ↔ _
    rw [init_abs, indexOps, indexOps_mem]
    simp

theorem flatMap_killsBy_dels (es : List Edge) : ∀ l : List Op,
    l.flatMap (killsBy es) = (l.filter isDelOp).flatMap (killsBy es)
  | [] => rfl
  | q :: l => by
    rw [List.flatMap_cons, List.filter_cons, flatMap_killsBy_dels es l]
    cases hr : q.raw with
    | del x => simp [isDelOp, hr]
    | ins u v => simp [isDelOp, hr, killsBy_ins hr]

theorem step_sim (a : Acc) (o : Op) (h : a.Inv) :
    (a.step o).abs = (if a.abs.ops.contains o then a.abs else step o a.abs) ∧ (a.step o).Inv := by
  have hc : (a.byId.getD o.id []).contains o = a.abs.ops.contains o := by
    apply Bool.eq_iff_iff.2
    rw [List.contains_iff_mem, List.contains_iff_mem, h.2]
    simp
  unfold Acc.step
  rw [hc]
  split
  · exact ⟨rfl, h⟩
  · next hn =>
    have hb : ∀ i p, p ∈ (a.byId.insert o.id (o :: a.byId.getD o.id [])).getD i [] ↔
        p ∈ a.abs.ops ++ [o] ∧ p.id = i := by
      intro i p
      rw [mem_getD_insert_cons, h.2]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
        · exact ⟨.inr rfl, rfl⟩
        · exact ⟨.inl h1, h2⟩
      · rintro ⟨h1 | rfl, h2⟩
        · exact .inr ⟨h1, h2⟩
        · exact .inl ⟨rfl, h2⟩
    unfold step
    split
    · next u v hr =>
      have hk : a.dels.reverse.flatMap (killsBy (newEdges o u v)) = a.abs.ops.flatMap (killsBy (newEdges o u v)) := by
        rw [h.1, ← flatMap_killsBy_dels]
      refine ⟨?_, ?_, ?_⟩
      · simp only [Acc.abs, List.reverse_cons, List.reverse_append, List.reverse_reverse, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_assoc, hk]
        simp [List.flatten_reverse]
      · rw [h.1]; simp [Acc.abs, List.filter_append, isDelOp, hr]
      · intro i p; rw [hb]; simp [Acc.abs]
    · next x hr =>
      refine ⟨?_, ?_, ?_⟩
      · simp [Acc.abs]
      · simp only [List.reverse_cons]; rw [h.1]; simp [Acc.abs, List.filter_append, isDelOp, hr]
      · intro i p; rw [hb]; simp [Acc.abs]

theorem fold_sim : ∀ (l : List Op) (a : Acc), a.Inv → (l.foldl Acc.step a).abs = apply l a.abs
  | [], _, _ => rfl
  | o :: l, a, h => by
    rw [List.foldl_cons, fold_sim l _ (step_sim a o h).2, (step_sim a o h).1]
    rfl

@[csimp] theorem apply_eq_applyF : @apply = @applyF := by
  funext l s
  unfold applyF
  rw [fold_sim l _ (init_inv s), init_abs]

def joinF (a b : LSnap) : LSnap := applyF b.ops a

@[csimp] theorem join_eq_joinF : @join = @joinF := by
  funext a b
  unfold join joinF
  rw [apply_eq_applyF]

end LSnap
end Mochi.Impl.LinesS
