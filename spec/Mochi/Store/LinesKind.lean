import Mochi.Lines.Main
import Mochi.Spec.Kind

/-!
# Level D, part 1: lines as a Level A kind

The view of a set of line ops is the *set-defined* graggle: which lines exist,
which edges exist (each labelled by the insert that created it), and which ops
delete which lines. All three are predicates on the op set, so the view is
order-blind by construction (`render_perm`), and every op is visible in it
(`conserve`). Dead flags are derived: an edge into `x` is dead when some
delete of `x` saw the edge's creator.

`Clean` is "denotes some document". `denotes_iff_spec` connects it to
`graggle_iff_spec`: on a well-formed history, the set-defined graggle denotes
`d` iff the serial specification does.

Brute-force evidence: `tools/store_check.py` (part 1).
-/

namespace Mochi.Store

open Mochi.Lines

/-- A graggle given by predicates, so it is a function of the op set. -/
structure Graggle where
  vertex : OpId → Prop
  edge : Edge → Prop
  /-- `deleter x q`: op `q` deletes line `x`. -/
  deleter : OpId → Op → Prop

namespace Graggle

variable (g : Graggle)

/-- An edge into `x` is dead when a delete of `x` saw the edge's creator. -/
def dead (e : Edge) : Prop :=
  match e.dst with
  | .atom x => ∃ q, g.deleter x q ∧ e.creator.id ∈ q.past
  | _ => False

def alive (x : OpId) : Prop :=
  g.vertex x ∧ ∀ e, g.edge e → e.dst = .atom x → ¬ g.dead e

/-- A line with both a dead and a live incoming edge. -/
def Zombie : Prop :=
  ∃ x, g.vertex x ∧ (∃ e, g.edge e ∧ e.dst = .atom x ∧ g.dead e) ∧
    ∃ e, g.edge e ∧ e.dst = .atom x ∧ ¬ g.dead e

inductive Reach : Anchor → Anchor → Prop
  | edge {e} : g.edge e → Reach e.src e.dst
  | trans {a b c} : Reach a b → Reach b c → Reach a c

/-- The graggle is clean and flattens to `d`. -/
def Denotes (d : Doc) : Prop :=
  ¬ g.Zombie ∧ (∀ x, x ∈ d ↔ g.alive x) ∧ d.Nodup ∧
  d.Pairwise (fun a b => g.Reach (.atom a) (.atom b)) ∧
  (∀ x, g.alive x → ¬ g.Reach (.atom x) (.atom x))

def Clean : Prop := ∃ d, g.Denotes d

/-- An insert is visible as its line and its two edges; a delete as its record. -/
def Reflected (o : Op) : Prop :=
  match o.raw with
  | .ins u v => g.vertex o.id ∧ g.edge ⟨u, .atom o.id, o⟩ ∧ g.edge ⟨.atom o.id, v, o⟩
  | .del x => g.deleter x o

end Graggle

/-! ## Membership in the list graggle -/

/-- The edges one op creates. -/
def opEdges (o : Op) : List Edge := edges [o]

theorem mem_opEdges {o : Op} {e : Edge} (h : e ∈ opEdges o) : e.creator = o := by
  unfold opEdges edges at h
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  cases hr : o.raw with
  | ins u v =>
    rw [hr] at h
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · rw [List.mem_singleton.1 h]
  | del x => rw [hr] at h; cases h

theorem edges_cons (o : Op) (l : List Op) : edges (o :: l) = opEdges o ++ edges l := by
  unfold opEdges edges
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem mem_edges {l : List Op} {e : Edge} : e ∈ edges l ↔ e.creator ∈ l ∧ e ∈ opEdges e.creator := by
  induction l with
  | nil => simp [edges]
  | cons o l ih =>
    rw [edges_cons, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨h₁, h₂⟩)
      · have := mem_opEdges h
        exact ⟨.inl this, this ▸ h⟩
      · exact ⟨.inr h₁, h₂⟩
    · rintro ⟨h₁ | h₁, h₂⟩
      · exact .inl (h₁ ▸ h₂)
      · exact .inr ⟨h₁, h₂⟩

theorem out_edge_mem {ops : List Op} {i : Op} {u v : Anchor} (hi : i ∈ ops)
    (hr : i.raw = .ins u v) : (⟨.atom i.id, v, i⟩ : Edge) ∈ edges ops := by
  unfold edges
  rw [List.mem_flatMap]
  exact ⟨i, hi, by rw [hr]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

/-- The set-defined graggle of an op set. -/
def render (ops : List Op) : Graggle where
  vertex x := x ∈ inserted ops
  edge e := e ∈ edges ops
  deleter x q := q ∈ ops ∧ q.raw = .del x

theorem render_perm {l₁ l₂ : List Op} (h : ∀ o, o ∈ l₁ ↔ o ∈ l₂) : render l₁ = render l₂ := by
  have hi : ∀ x, x ∈ inserted l₁ ↔ x ∈ inserted l₂ := fun x => by
    simp only [Proof.mem_inserted, h]
  have he : ∀ e, e ∈ edges l₁ ↔ e ∈ edges l₂ := fun e => by
    simp only [mem_edges, h]
  simp only [render, hi, he, h]

theorem conserve (ops : List Op) (o : Op) (ho : o ∈ ops) : (render ops).Reflected o := by
  unfold Graggle.Reflected
  cases hr : o.raw with
  | ins u v =>
    exact ⟨Proof.mem_inserted.2 ⟨o, ho, rfl, u, v, hr⟩, Proof.own_edge_mem ho hr, out_edge_mem ho hr⟩
  | del x => exact ⟨ho, hr⟩

/-- Lines as a Level A kind. -/
def linesKind : Kind where
  Op := Op
  View := Graggle
  render := render
  render_perm := render_perm
  Reflected := Graggle.Reflected
  conserve := conserve
  Clean := Graggle.Clean

/-- The set-defined graggle denotes exactly what the list graggle does. -/
theorem render_dead (ops : List Op) (e : Edge) : (render ops).dead e ↔ e.dead ops = true := by
  unfold Graggle.dead
  cases hd : e.dst with
  | atom x =>
    rw [Proof.dead_iff hd]
    simp only [render]
    constructor
    · rintro ⟨q, ⟨hq, hr⟩, hp⟩; exact ⟨q, hq, hr, hp⟩
    · rintro ⟨q, hq, hr, hp⟩; exact ⟨q, ⟨hq, hr⟩, hp⟩
  | start => simp [Edge.dead, hd]
  | stop => simp [Edge.dead, hd]

theorem render_alive (ops : List Op) (x : OpId) : (render ops).alive x ↔ alive ops x = true := by
  unfold Graggle.alive alive
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  apply and_congr Iff.rfl
  constructor
  · intro h e he
    obtain ⟨hdst, -, -⟩ := Proof.mem_incoming he
    have := h e (List.mem_filter.1 he).1 hdst
    rw [render_dead] at this
    simpa using this
  · intro h e he hdst hdead
    have := h e (Proof.mem_incoming_of he hdst)
    rw [render_dead] at hdead
    rw [hdead] at this; cases this

theorem render_zombie (ops : List Op) : (render ops).Zombie ↔ graggleZombie ops = true := by
  rw [Proof.graggleZombie_true]
  unfold Graggle.Zombie
  constructor
  · rintro ⟨x, hx, ⟨e₁, h₁, hd₁, hk₁⟩, e₂, h₂, hd₂, hk₂⟩
    rw [render_dead] at hk₁ hk₂
    exact ⟨x, hx, ⟨e₁, Proof.mem_incoming_of h₁ hd₁, hk₁⟩, e₂, Proof.mem_incoming_of h₂ hd₂, by simpa using hk₂⟩
  · rintro ⟨x, hx, ⟨e₁, h₁, hk₁⟩, e₂, h₂, hk₂⟩
    refine ⟨x, hx, ⟨e₁, (List.mem_filter.1 h₁).1, (Proof.mem_incoming h₁).1, (render_dead _ _).2 hk₁⟩,
      e₂, (List.mem_filter.1 h₂).1, (Proof.mem_incoming h₂).1, ?_⟩
    rw [render_dead, hk₂]; simp

theorem render_reach (ops : List Op) (a b : Anchor) : (render ops).Reach a b ↔ Reach ops a b := by
  constructor
  · intro h
    induction h with
    | edge he => exact Reach.edge he
    | trans _ _ ih₁ ih₂ => exact Reach.trans ih₁ ih₂
  · intro h
    induction h with
    | edge he => exact Graggle.Reach.edge he
    | trans _ _ ih₁ ih₂ => exact Graggle.Reach.trans ih₁ ih₂

theorem denotes_iff (ops : List Op) (d : Doc) :
    (render ops).Denotes d ↔ GraggleDenotes ops d := by
  unfold Graggle.Denotes GraggleDenotes
  simp only [render_zombie, render_alive, render_reach, Bool.not_eq_true]

/-- A graggle denotes at most one document. -/
theorem Graggle.denotes_unique {g : Graggle} {d₁ d₂ : Doc}
    (h₁ : g.Denotes d₁) (h₂ : g.Denotes d₂) : d₁ = d₂ := by
  obtain ⟨-, hm₁, hn₁, hp₁, hi⟩ := h₁
  obtain ⟨-, hm₂, hn₂, hp₂, -⟩ := h₂
  refine eq_of_pairwise hn₁ hn₂ (fun x => (hm₁ x).trans (hm₂ x).symm) hp₁ ?_
  refine List.Pairwise.imp_of_mem ?_ hp₂
  intro a b ha _ hab hba
  exact hi a ((hm₂ a).1 ha) (Graggle.Reach.trans hab hba)

/-- `Clean` meets the spec: on a well-formed history, the view denotes `d`
iff no deletion conflict and every serial explanation gives `d`. -/
theorem denotes_iff_spec {ops : List Op} (h : Hist ops) (d : Doc) :
    (linesKind.render ops).Denotes d ↔ SpecDenotes ops d :=
  (denotes_iff ops d).trans (graggle_iff_spec h d)

theorem clean_iff_spec {ops : List Op} (h : Hist ops) :
    linesKind.Clean (linesKind.render ops) ↔ ∃ d, SpecDenotes ops d :=
  exists_congr (denotes_iff_spec h)

end Mochi.Store
