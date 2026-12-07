import Mochi.Lines.Main

/-!
# Incremental graggles (Pijul's "patches commute")

`Graggle.lean` defines the graggle of a history as a function of the *set* of
ops. A real implementation keeps an explicit graph and updates it one op at a
time. This file defines that graph state `G` and its update `apply`, and proves:

1. **Commutation** (`commute`): folding `apply` over any two hb-respecting
   orders of a history succeeds for both, with the same `G` up to permutation
   of its lists.
2. **Adequacy** (`adequacy`, `build_eq_canon`): the folded `G` has exactly
   `edges ops`, with dead flags `Edge.dead ops`. So aliveness, zombies,
   reachability and the flattening computed from `G` are the set-defined ones,
   and `graggle_iff_spec` transfers (`incremental_iff_spec`, `flatten_build`).
3. **Inverses** (`unrecord`): removing a hb-maximal op from `G` with
   `unapply` gives exactly the `G` of the other ops.

**Kills, not a bare dead flag.** Each edge's dead flag is derived from `kills`,
the list of (edge, delete) pairs recording which deletes killed it (Pijul
likewise labels a deleted edge by the change that deleted it). With only a
flag, `unapply` of a delete is not a function of `(G, o)`: two concurrent
deletes of `x` from the same view leave the same flags as one does, but
unrecording one must revive the edge in the second case and not the first
(`tools/incr_check.py`, C5: about 700 such cases per 1,500 histories).

Brute-force checked before stating: `tools/incr_check.py` (4,500 histories,
63,000 hb-respecting orders, 9,000 maximal ops; 0 failures).
-/

namespace Mochi.Lines

deriving instance DecidableEq for Edge

namespace Incr

/-- The explicit graph state: vertices (inserted lines; the sentinels are
implicit), edges labelled by their creator, and the kills of each edge. -/
structure G where
  verts : List OpId
  edges : List Edge
  kills : List (Edge × OpId)
  deriving DecidableEq

def G.empty : G := ⟨[], [], []⟩

/-- `a` is a vertex of `g` (sentinels always are). -/
def G.has (g : G) : Anchor → Bool
  | .atom y => g.verts.contains y
  | _ => true

/-- An edge is dead once some delete has killed it. -/
def G.dead (g : G) (e : Edge) : Bool := g.kills.any (·.1 == e)

/-- Apply one op. An insert needs a fresh id and its anchors as vertices (live
or dead); a delete of `x` needs `x` as a vertex and kills the edges into `x`
whose creator it saw. -/
def apply (o : Op) (g : G) : Option G :=
  match o.raw with
  | .ins u v =>
    if !g.verts.contains o.id && g.has u && g.has v then
      some ⟨g.verts ++ [o.id], g.edges ++ [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩], g.kills⟩
    else none
  | .del x =>
    if g.verts.contains x then
      some ⟨g.verts, g.edges,
        g.kills ++ (g.edges.filter fun e => e.dst == .atom x && hb e.creator o).map (·, o.id)⟩
    else none

/-- Fold `apply` over a schedule from the empty graph. -/
def build (l : List Op) : Option G := l.foldlM (fun g o => apply o g) G.empty

/-- Pijul's unrecord: drop an insert's vertex and edges, or a delete's kills. -/
def unapply (o : Op) (g : G) : G :=
  match o.raw with
  | .ins _ _ => ⟨g.verts.filter (· != o.id), g.edges.filter (·.creator.id != o.id),
      g.kills.filter (·.1.creator.id != o.id)⟩
  | .del _ => ⟨g.verts, g.edges, g.kills.filter (·.2 != o.id)⟩

/-- Equal up to permutation of each list. -/
def G.Equiv (g g' : G) : Prop :=
  g.verts.Perm g'.verts ∧ g.edges.Perm g'.edges ∧ g.kills.Perm g'.kills

/-! ## The set-defined state -/

/-- The edges among `es` that the op `q` kills, paired with `q`'s id. -/
def killsBy (es : List Edge) (q : Op) : List (Edge × OpId) :=
  match q.raw with
  | .del x => (es.filter fun e => e.dst == .atom x && hb e.creator q).map (·, q.id)
  | .ins _ _ => []

/-- Every (edge, delete) pair where the delete kills the edge. -/
def killsOf (ops : List Op) : List (Edge × OpId) := ops.flatMap (killsBy (edges ops))

/-- The graph state determined by the set of ops. -/
def canon (ops : List Op) : G := ⟨inserted ops, edges ops, killsOf ops⟩

/-! ## The graggle read off `G` -/

def G.incoming (g : G) (x : OpId) : List Edge := g.edges.filter (·.dst == .atom x)

def G.alive (g : G) (x : OpId) : Bool :=
  g.verts.contains x && (g.incoming x).all fun e => !g.dead e

def G.zombie (g : G) : Bool :=
  g.verts.any fun x => (g.incoming x).any g.dead && (g.incoming x).any fun e => !g.dead e

inductive G.Reach (g : G) : Anchor → Anchor → Prop
  | edge {e} : e ∈ g.edges → G.Reach g e.src e.dst
  | trans {a b c} : G.Reach g a b → G.Reach g b c → G.Reach g a c

/-- `G` is clean and flattens to `d` (as `GraggleDenotes`). -/
def G.Denotes (g : G) (d : Doc) : Prop :=
  g.zombie = false ∧
  (∀ x, x ∈ d ↔ g.alive x = true) ∧ d.Nodup ∧
  d.Pairwise (fun a b => g.Reach (.atom a) (.atom b)) ∧
  (∀ x, g.alive x = true → ¬ g.Reach (.atom x) (.atom x))

def G.reachB (g : G) (a b : Anchor) : Bool :=
  let es := g.edges
  let rec go : Nat → List Anchor → List Anchor
    | 0, seen => seen
    | n + 1, seen =>
      let nxt := es.filterMap fun e => if seen.contains e.src && !seen.contains e.dst then some e.dst else none
      if nxt.isEmpty then seen else go n (seen ++ nxt.eraseDups)
  let firstStep := es.filterMap fun e => if e.src == a then some e.dst else none
  (go (es.length + 1) firstStep).contains b

/-- Executable flattening of `G` (as `graggleFlatten`). -/
def G.flatten (g : G) : Option Doc :=
  if g.zombie then none else
  let live := g.verts.filter g.alive
  let ok := live.all (fun a => !g.reachB (.atom a) (.atom a)) &&
    live.all (fun a => live.all fun b => a == b || (g.reachB (.atom a) (.atom b) != g.reachB (.atom b) (.atom a)))
  if !ok then none else
  some (live.mergeSort fun a b => g.reachB (.atom a) (.atom b))

/-! ## Helpers -/

section Helpers
open Proof

theorem respects_iff : ∀ {l : List Op},
    respects l = true ↔ l.Pairwise (fun a b => b.id ∉ a.past)
  | [] => by simp [respects]
  | o :: l => by
    simp only [respects, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons, respects_iff, hb,
      Bool.not_eq_true']
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun p hp hm => ?_, h₂⟩
      have := h₁ p hp
      rw [List.contains_iff_mem.2 hm] at this
      cases this
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun p hp => ?_, h₂⟩
      cases hc : o.past.contains p.id
      · rfl
      · exact absurd (List.contains_iff_mem.1 hc) (h₁ p hp)

theorem flatMap_perm_congr {α β} {f g : α → List β} : ∀ {l : List α},
    (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a (List.mem_cons_self ..)).append
      (flatMap_perm_congr fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem flatMap_congr' {α β} {f g : α → List β} : ∀ {l : List α},
    (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), flatMap_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem any_congr_perm {α} {f g : α → Bool} {l l' : List α} (hl : l.Perm l')
    (h : ∀ a ∈ l', f a = g a) : l.any f = l'.any g := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hf⟩
    exact ⟨a, hl.mem_iff.1 ha, by rw [← h a (hl.mem_iff.1 ha)]; exact hf⟩
  · rintro ⟨a, ha, hg⟩
    exact ⟨a, hl.mem_iff.2 ha, by rw [h a ha]; exact hg⟩

theorem all_congr_perm {α} {f g : α → Bool} {l l' : List α} (hl : l.Perm l')
    (h : ∀ a ∈ l', f a = g a) : l.all f = l'.all g := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  constructor
  · intro hf a ha
    rw [← h a ha]; exact hf a (hl.mem_iff.2 ha)
  · intro hg a ha
    rw [h a (hl.mem_iff.1 ha)]; exact hg a (hl.mem_iff.1 ha)

theorem killsBy_perm {es es' : List Edge} (h : es.Perm es') (q : Op) :
    (killsBy es q).Perm (killsBy es' q) := by
  unfold killsBy
  split
  · exact (h.filter _).map _
  · exact List.Perm.refl _

theorem edges_append (A B : List Op) : edges (A ++ B) = edges A ++ edges B :=
  List.flatMap_append

theorem edges_ins {o : Op} {u v : Anchor} (hr : o.raw = .ins u v) :
    edges [o] = [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩] := by
  simp [edges, hr]

theorem edges_del {o : Op} {x : OpId} (hr : o.raw = .del x) : edges [o] = [] := by
  simp [edges, hr]

theorem mem_edges {ops : List Op} {e : Edge} (he : e ∈ edges ops) :
    e.creator ∈ ops ∧ ∃ u v, e.creator.raw = .ins u v := by
  unfold edges at he
  obtain ⟨o, ho, he⟩ := List.mem_flatMap.1 he
  cases hr : o.raw with
  | ins u v =>
    rw [hr] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨ho, u, v, hr⟩
  | del _ => rw [hr] at he; cases he

theorem mem_killsBy {es : List Edge} {q : Op} {e : Edge} {i : OpId} :
    (e, i) ∈ killsBy es q ↔
      e ∈ es ∧ i = q.id ∧ ∃ x, q.raw = .del x ∧ e.dst = .atom x ∧ e.creator.id ∈ q.past := by
  unfold killsBy
  cases hr : q.raw with
  | ins u v => simp
  | del x =>
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, hb,
      List.contains_iff_mem, Prod.mk.injEq, Raw.del.injEq]
    constructor
    · rintro ⟨e', ⟨he', hd, hp⟩, rfl, rfl⟩
      exact ⟨he', rfl, x, rfl, hd, hp⟩
    · rintro ⟨he', rfl, _, rfl, hd, hp⟩
      exact ⟨e, ⟨he', hd, hp⟩, rfl, rfl⟩

theorem dead_canon {ops : List Op} {e : Edge} (he : e ∈ edges ops) :
    (canon ops).dead e = e.dead ops := by
  apply Bool.eq_iff_iff.2
  simp only [G.dead, canon, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, i⟩, hm, rfl⟩
    obtain ⟨q, hq, hk⟩ := List.mem_flatMap.1 hm
    obtain ⟨-, -, x, hr, hd, hp⟩ := mem_killsBy.1 hk
    exact (dead_iff hd).2 ⟨q, hq, hr, hp⟩
  · intro hd
    cases hdst : e.dst with
    | atom x =>
      obtain ⟨q, hq, hr, hp⟩ := (dead_iff hdst).1 hd
      exact ⟨(e, q.id), List.mem_flatMap.2 ⟨q, hq, mem_killsBy.2 ⟨he, rfl, x, hr, hdst, hp⟩⟩, rfl⟩
    | start => simp [Edge.dead, hdst] at hd
    | stop => simp [Edge.dead, hdst] at hd

theorem dead_perm {l ops : List Op} (hl : l.Perm ops) (e : Edge) : e.dead l = e.dead ops := by
  unfold Edge.dead
  split
  · exact any_congr_perm hl fun _ _ => rfl
  · rfl

theorem killsOf_snoc_ins {A : List Op} {o : Op} {u v : Anchor} (hr : o.raw = .ins u v)
    (hpast : ∀ q ∈ A, o.id ∉ q.past) : killsOf (A ++ [o]) = killsOf A := by
  unfold killsOf
  rw [List.flatMap_append, edges_append, edges_ins hr]
  have ho : killsBy (edges A ++ [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩]) o = [] := by
    simp [killsBy, hr]
  simp only [List.flatMap_cons, List.flatMap_nil, ho, List.append_nil]
  apply flatMap_congr'
  intro q hq
  unfold killsBy
  split
  · have hc : q.past.contains o.id = false := by
      cases hc : q.past.contains o.id
      · rfl
      · exact absurd (List.contains_iff_mem.1 hc) (hpast q hq)
    simp [List.filter_append, hb, hpast q hq]
  · rfl

theorem killsOf_snoc_del {A : List Op} {o : Op} {x : OpId} (hr : o.raw = .del x) :
    killsOf (A ++ [o]) = killsOf A ++ killsBy (edges A) o := by
  unfold killsOf
  rw [List.flatMap_append, edges_append, edges_del hr, List.append_nil]
  simp

theorem apply_canon {A : List Op} {o : Op} (hfresh : o.id ∉ A.map (·.id))
    (hpast : ∀ q ∈ A, o.id ∉ q.past)
    (hctx : ∀ u v, o.raw = .ins u v → ∀ y, (u = .atom y ∨ v = .atom y) → y ∈ inserted A)
    (hdel : ∀ x, o.raw = .del x → x ∈ inserted A) :
    apply o (canon A) = some (canon (A ++ [o])) := by
  unfold apply
  cases hr : o.raw with
  | ins u v =>
    have hni : o.id ∉ inserted A := fun h => by
      obtain ⟨p, hp, hid, -⟩ := mem_inserted.1 h
      exact hfresh (hid ▸ List.mem_map_of_mem hp)
    have hu : (canon A).has u = true := by
      cases u with
      | atom y => exact List.contains_iff_mem.2 (hctx _ _ hr y (.inl rfl))
      | _ => rfl
    have hv : (canon A).has v = true := by
      cases v with
      | atom y => exact List.contains_iff_mem.2 (hctx _ _ hr y (.inr rfl))
      | _ => rfl
    have hc : (canon A).verts.contains o.id = false := by
      cases hc : (canon A).verts.contains o.id
      · rfl
      · exact absurd (List.contains_iff_mem.1 hc) hni
    simp only [hu, hv, hc, Bool.not_false, Bool.and_self, ite_true]
    simp [canon, inserted_append, inserted_ins hr, edges_append, edges_ins hr,
      killsOf_snoc_ins hr hpast]
  | del x =>
    have hc : (canon A).verts.contains x = true := List.contains_iff_mem.2 (hdel x hr)
    simp only [hc, ite_true]
    simp [canon, inserted_append, inserted_del hr, edges_append, edges_del hr,
      killsOf_snoc_del hr, killsBy, hr]

theorem build_snoc (l : List Op) (o : Op) : build (l ++ [o]) = (build l).bind (apply o) := by
  unfold build
  rw [List.foldlM_append]
  cases l.foldlM (fun g o => apply o g) G.empty <;> simp

/-- Every prefix of an hb-respecting order of a history builds its set-defined state. -/
theorem build_prefix {ops : List Op} (h : Hist ops) : ∀ {l B : List Op}, (l ++ B).Perm ops →
    respects (l ++ B) = true → build l = some (canon l) := by
  intro l
  obtain ⟨r, rfl⟩ : ∃ r, l = r.reverse := ⟨l.reverse, by simp⟩
  induction r with
  | nil => intro _ _ _; rfl
  | cons o r ih =>
    intro B hp hr
    rw [List.reverse_cons] at hp hr ⊢
    generalize r.reverse = l at ih hp hr ⊢
    have hp' : (l ++ o :: B).Perm ops := by simpa using hp
    have hr' : respects (l ++ o :: B) = true := by simpa using hr
    rw [build_snoc, ih hp' hr']
    obtain ⟨hnd, -, -, hirr⟩ := hist_basic h
    have hpw := respects_iff.1 hr'
    have hndl : ((l ++ o :: B).map (·.id)).Nodup := (hp'.map _).nodup_iff.2 hnd
    have ho : o ∈ ops := hp'.mem_iff.1 (by simp)
    have hsaw : ∀ y, y ∈ o.past → y ∈ inserted ops → y ∈ inserted l := by
      intro y hy hins
      obtain ⟨p, hp, rfl, u, v, hpr⟩ := mem_inserted.1 hins
      exact mem_inserted.2 ⟨p, earlier rfl hpw (hirr o ho) (hp'.mem_iff.2 hp) hy, rfl, u, v, hpr⟩
    refine apply_canon ?_ ?_ ?_ ?_
    · intro hm
      rw [List.map_append, List.map_cons] at hndl
      exact (List.nodup_append.1 hndl).2.2 _ hm _ (List.mem_cons_self ..) rfl
    · exact fun q hq => (List.pairwise_append.1 hpw).2.2 q hq o (List.mem_cons_self ..)
    · intro u v hr y hy
      obtain ⟨h₁, h₂⟩ := ins_saw_ctx h o ho u v hr y hy
      exact hsaw y h₁ h₂
    · intro x hr
      obtain ⟨h₁, h₂⟩ := del_saw_ins h o ho x hr
      exact hsaw x h₁ h₂

theorem G.Equiv.refl (g : G) : g.Equiv g := ⟨.refl _, .refl _, .refl _⟩

theorem G.Equiv.symm {g g' : G} (h : g.Equiv g') : g'.Equiv g := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem G.Equiv.trans {g g' g'' : G} (h : g.Equiv g') (h' : g'.Equiv g'') : g.Equiv g'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem alive_eq {ops : List Op} {g : G} (hg : g.Equiv (canon ops)) (x : OpId) :
    g.alive x = alive ops x := by
  obtain ⟨hv, he, hk⟩ := hg
  unfold G.alive alive
  congr 1
  · apply Bool.eq_iff_iff.2
    rw [List.contains_iff_mem, decide_eq_true_iff]
    exact hv.mem_iff
  · refine all_congr_perm (he.filter _) fun e hm => ?_
    have hm' : e ∈ edges ops := (List.mem_filter.1 hm).1
    rw [any_congr_perm hk (fun _ _ => rfl) |>.trans (dead_canon hm') |> fun h => (show g.dead e = _ from h)]

theorem zombie_eq {ops : List Op} {g : G} (hg : g.Equiv (canon ops)) :
    g.zombie = graggleZombie ops := by
  obtain ⟨hv, he, hk⟩ := hg
  have hdead : ∀ e ∈ edges ops, g.dead e = e.dead ops := fun e hm =>
    (any_congr_perm hk fun _ _ => rfl).trans (dead_canon hm)
  unfold G.zombie graggleZombie
  refine any_congr_perm hv fun x _ => ?_
  have hinc : (g.incoming x).Perm (incoming ops x) := he.filter _
  have hm : ∀ e ∈ incoming ops x, e ∈ edges ops := fun e h => (List.mem_filter.1 h).1
  rw [any_congr_perm hinc (fun e h => hdead e (hm e h)),
    any_congr_perm hinc (fun e h => by rw [hdead e (hm e h)])]

theorem reach_iff {ops : List Op} {g : G} (hg : g.Equiv (canon ops)) (a b : Anchor) :
    g.Reach a b ↔ Reach ops a b := by
  constructor
  · intro r
    induction r with
    | edge hm => exact .edge (hg.2.1.mem_iff.1 hm)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro r
    induction r with
    | edge hm => exact .edge (hg.2.1.mem_iff.2 hm)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem unapply_equiv {g g' : G} (o : Op) (h : g.Equiv g') : (unapply o g).Equiv (unapply o g') := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  unfold unapply
  split
  · exact ⟨h₁.filter _, h₂.filter _, h₃.filter _⟩
  · exact ⟨h₁, h₂, h₃.filter _⟩

theorem unapply_canon {l : List Op} {o : Op} (hfresh : o.id ∉ l.map (·.id))
    (hpast : ∀ q ∈ l, o.id ∉ q.past) : unapply o (canon (l ++ [o])) = canon l := by
  have hne : ∀ p ∈ l, p.id ≠ o.id := fun p hp e => hfresh (e ▸ List.mem_map_of_mem hp)
  have hins : ∀ y ∈ inserted l, y ≠ o.id := by
    intro y hy
    obtain ⟨p, hp, rfl, -⟩ := mem_inserted.1 hy
    exact hne p hp
  have hed : ∀ e ∈ edges l, e.creator.id ≠ o.id := fun e he => hne _ (mem_edges he).1
  have hkl : ∀ k ∈ killsOf l, k.1.creator.id ≠ o.id ∧ k.2 ≠ o.id := by
    rintro ⟨e, i⟩ hk
    obtain ⟨q, hq, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨he, rfl, -⟩ := mem_killsBy.1 hk
    exact ⟨hed e he, hne q hq⟩
  unfold unapply
  cases hr : o.raw with
  | ins u v =>
    simp only [canon, inserted_append, inserted_ins hr, edges_append, edges_ins hr,
      killsOf_snoc_ins hr hpast, List.filter_append]
    have h₁ : (inserted l).filter (· != o.id) = inserted l :=
      List.filter_eq_self.2 fun a ha => by simpa using hins a ha
    have h₂ : (edges l).filter (·.creator.id != o.id) = edges l :=
      List.filter_eq_self.2 fun a ha => by simpa using hed a ha
    have h₃ : (killsOf l).filter (·.1.creator.id != o.id) = killsOf l :=
      List.filter_eq_self.2 fun a ha => by simpa using (hkl a ha).1
    simp [h₁, h₂, h₃]
  | del x =>
    simp only [canon, inserted_append, inserted_del hr, edges_append, edges_del hr,
      killsOf_snoc_del hr, List.filter_append, List.append_nil]
    rw [List.filter_eq_self.2 (fun a ha => by simpa using (hkl a ha).2)]
    have : (killsBy (edges l) o).filter (·.2 != o.id) = [] := by
      apply List.filter_eq_nil_iff.2
      rintro ⟨e, i⟩ hk
      obtain ⟨-, rfl, -⟩ := mem_killsBy.1 hk
      simp
    rw [this, List.append_nil]

end Helpers

/-! ## Theorems -/

/-- Adequacy, exact form: along any hb-respecting order, the fold succeeds and
is the set-defined state of the ops in that order. -/
theorem build_eq_canon {ops l : List Op} (h : Hist ops) (hl : l.Perm ops)
    (hr : respects l = true) : build l = some (canon l) := by
  have := build_prefix h (l := l) (B := []) (by simpa using hl) (by simpa using hr)
  exact this

/-- The set-defined state does not depend on the order. -/
theorem canon_perm {l ops : List Op} (hl : l.Perm ops) : (canon l).Equiv (canon ops) := by
  refine ⟨hl.filterMap _, hl.flatMap_right _, ?_⟩
  exact (flatMap_perm_congr fun q _ => killsBy_perm (hl.flatMap_right _) q).trans
    (hl.flatMap_right _)

/-- **Commutation.** Any two hb-respecting orders fold to the same graph. -/
theorem commute {ops l₁ l₂ : List Op} (h : Hist ops)
    (h₁ : l₁.Perm ops) (r₁ : respects l₁ = true) (h₂ : l₂.Perm ops) (r₂ : respects l₂ = true) :
    ∃ g₁ g₂, build l₁ = some g₁ ∧ build l₂ = some g₂ ∧ g₁.Equiv g₂ := by
  exact ⟨_, _, build_eq_canon h h₁ r₁, build_eq_canon h h₂ r₂,
    (canon_perm h₁).trans (canon_perm h₂).symm⟩

/-- **Adequacy.** The fold has exactly the graggle's vertices, edges and dead flags. -/
theorem adequacy {ops l : List Op} (h : Hist ops) (hl : l.Perm ops) (hr : respects l = true) :
    ∃ g, build l = some g ∧ g.verts.Perm (inserted ops) ∧ g.edges.Perm (edges ops) ∧
      g.kills.Perm (killsOf ops) ∧ ∀ e ∈ g.edges, g.dead e = e.dead ops := by
  obtain ⟨hv, he, hk⟩ := canon_perm hl
  refine ⟨_, build_eq_canon h hl hr, hv, he, hk, fun e hm => ?_⟩
  rw [dead_canon hm, dead_perm hl]

/-- Reading the graggle off any state equivalent to the set-defined one gives
the set-defined graggle. -/
theorem denotes_iff {ops : List Op} {g : G} (hg : g.Equiv (canon ops)) (d : Doc) :
    g.Denotes d ↔ GraggleDenotes ops d := by
  unfold G.Denotes GraggleDenotes
  simp only [alive_eq hg, zombie_eq hg, reach_iff hg]

/-- `graggle_iff_spec` for the incremental implementation, in any order. -/
theorem incremental_iff_spec {ops l : List Op} (h : Hist ops) (hl : l.Perm ops)
    (hr : respects l = true) :
    ∃ g, build l = some g ∧ ∀ d, g.Denotes d ↔ SpecDenotes ops d := by
  exact ⟨_, build_eq_canon h hl hr,
    fun d => (denotes_iff (canon_perm hl) d).trans (graggle_iff_spec h d)⟩

/-- The executable flattening of the fold, in history order, is `graggleFlatten`. -/
theorem flatten_build {ops : List Op} (h : Hist ops) :
    ∃ g, build ops = some g ∧ g.flatten = graggleFlatten ops := by
  refine ⟨_, build_eq_canon h (.refl _) (Proof.respects_of_pairwise (Proof.hist_basic h).2.2.1), ?_⟩
  have hz := zombie_eq (G.Equiv.refl (canon ops))
  have ha : (canon ops).alive = alive ops := funext (alive_eq (G.Equiv.refl _))
  have hgo : ∀ n seen, G.reachB.go (canon ops).edges n seen = reachB.go (edges ops) n seen := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro seen; simp only [G.reachB.go, reachB.go, ih]; rfl
  have hr : (canon ops).reachB = reachB ops := by
    funext a b
    simp only [G.reachB, reachB, hgo]; rfl
  unfold G.flatten graggleFlatten
  rw [hz, ha, hr]
  rfl

/-- Exact form: `unapply` undoes the last `apply`. -/
theorem unapply_last {ops l : List Op} {o : Op} (h : Hist ops)
    (hl : (l ++ [o]).Perm ops) (hr : respects (l ++ [o]) = true) :
    ∃ g, build (l ++ [o]) = some g ∧ build l = some (unapply o g) := by
  obtain ⟨hnd, -⟩ := Proof.hist_basic h
  have hpw := respects_iff.1 hr
  refine ⟨_, build_eq_canon h hl hr, ?_⟩
  rw [build_prefix h (l := l) (B := [o]) hl hr, unapply_canon]
  · intro hm
    have hndl : ((l ++ [o]).map (·.id)).Nodup := (hl.map _).nodup_iff.2 hnd
    rw [List.map_append] at hndl
    exact (List.nodup_append.1 hndl).2.2 _ hm _ (List.mem_singleton_self _) rfl
  · exact fun q hq => (List.pairwise_append.1 hpw).2.2 q hq o (List.mem_singleton_self _)

/-- **Inverses.** Unrecording a hb-maximal op gives the graph of the other ops,
built in any hb-respecting order. -/
theorem unrecord {ops l l' : List Op} {o : Op} (h : Hist ops) (ho : o ∈ ops)
    (hmax : ∀ p ∈ ops, o.id ∉ p.past)
    (hl : l.Perm ops) (hr : respects l = true)
    (hl' : l'.Perm (ops.erase o)) (hr' : respects l' = true) :
    ∃ g g', build l = some g ∧ build l' = some g' ∧ (unapply o g).Equiv g' := by
  have hsub : ∀ a ∈ l', a ∈ ops := fun a ha => List.mem_of_mem_erase (hl'.mem_iff.1 ha)
  have hlo : (l' ++ [o]).Perm ops :=
    (List.perm_append_singleton o l').trans ((hl'.cons o).trans (List.perm_cons_erase ho).symm)
  have hro : respects (l' ++ [o]) = true :=
    respects_iff.2 (List.pairwise_append.2 ⟨respects_iff.1 hr', List.pairwise_singleton _ _,
      fun a ha b hb => (List.mem_singleton.1 hb) ▸ hmax a (hsub a ha)⟩)
  obtain ⟨g₀, hb₀, hb'⟩ := unapply_last h hlo hro
  rw [build_eq_canon h hlo hro, Option.some.injEq] at hb₀
  subst hb₀
  exact ⟨_, _, build_eq_canon h hl hr, hb',
    unapply_equiv o ((canon_perm hl).trans (canon_perm hlo).symm)⟩

/-! ## Tests -/

section Tests
open Anchor

-- `crossedAnchors` from `Tests.lean`, in history order and in another hb order.
private def ca : List Op :=
  [⟨0, .ins start stop, []⟩, ⟨1, .ins (atom 0) stop, [0]⟩, ⟨2, .ins (atom 0) (atom 1), [0, 1]⟩,
   ⟨3, .del 1, [0, 1, 2]⟩, ⟨4, .ins (atom 0) (atom 2), [0, 1, 2, 3]⟩,
   ⟨5, .del 0, [0, 1]⟩, ⟨6, .ins (atom 1) stop, [0, 1, 5]⟩]
private def ca' : List Op := [0, 1, 5, 6, 2, 3, 4].filterMap fun k => ca.find? (·.id == k)
#guard build ca == some (canon ca)
#guard (build ca).bind G.flatten == some [4, 2, 6]
#guard (build ca').bind G.flatten == some [4, 2, 6]
#guard build ca' == some (canon ca')
-- two concurrent deletes of 0: unrecording one keeps the edge dead
private def twoDels : List Op :=
  [⟨0, .ins start stop, []⟩, ⟨1, .del 0, [0]⟩, ⟨2, .del 0, [0]⟩]
#guard (build twoDels).map (fun g => (unapply ⟨2, .del 0, [0]⟩ g).dead ⟨start, atom 0, ⟨0, .ins start stop, []⟩⟩) == some true
#guard (build (twoDels.take 2)).map (fun g => (unapply ⟨1, .del 0, [0]⟩ g).dead ⟨start, atom 0, ⟨0, .ins start stop, []⟩⟩) == some false

end Tests

end Incr
end Mochi.Lines
