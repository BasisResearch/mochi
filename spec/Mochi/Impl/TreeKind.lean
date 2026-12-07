import Mochi.Tree.Main
import Mochi.Store.Snapshot

/-!
# Trees as a Level A kind, with a merge

The view of a set of tree ops is the Pijul-style candidate graph of
`Tree/Graph.lean`, given by predicates so that it is a function of the op
set: which candidates exist. Dead flags, aliveness and reachability are
derived. Order blindness (`render_perm`) and conservation hold by
construction. `denotes_iff` connects the predicate view to `TreeDenotes`,
so with `tree_iff_spec`, `Clean` is the tree specification
(`denotes_iff_spec`).

The views merge (`treeMerge : Mochi.Merge treeKind`): the candidate graph of
a concatenation is the union of the candidate graphs, so the generic
snapshot store of `Store/Snapshot.lean` applies to trees.
-/

namespace Mochi.Impl.TreeK

open Mochi.Tree

/-- A candidate graph, given by which candidates exist. -/
structure TGraph where
  cand : Cand → Prop

namespace TGraph

variable (g : TGraph)

/-- A candidate is dead once another candidate on its inode saw it. -/
def dead (c : Cand) : Prop := ∃ c', g.cand c' ∧ c'.inode = c.inode ∧ hb c.creator c'.creator = true

def Alive (f : Inode) (x : Option Loc) : Prop :=
  ∃ c, g.cand c ∧ c.inode = f ∧ ¬ g.dead c ∧ c.target = x

inductive Reach : Inode → Inode → Prop
  | edge {f d : Inode} {n : Name} : g.Alive f (some (.inode d, n)) → Reach f d
  | trans {a b c : Inode} : Reach a b → Reach b c → Reach a c

/-- As `TreeDenotes`, over the predicate view. -/
def Denotes (t : Tree) : Prop :=
  (∀ f l, g.Alive f none → ¬ g.Alive f (some l)) ∧
  (∀ f l₁ l₂, g.Alive f (some l₁) → g.Alive f (some l₂) → l₁ = l₂) ∧
  (∀ f l, t f = some l ↔ g.Alive f (some l)) ∧
  (∀ f d n, g.Alive f (some (.inode d, n)) → ∃ l, g.Alive d (some l)) ∧
  (∀ f h l, g.Alive f (some l) → g.Alive h (some l) → f = h) ∧
  (∀ f, ¬ g.Reach f f)

def Clean : Prop := ∃ t, g.Denotes t

/-- An op is visible as its candidate. -/
def Reflected (o : Op) : Prop := g.cand ⟨o.inode, o.effect, o⟩

end TGraph

def render (ops : List Op) : TGraph := ⟨fun c => c ∈ cands ops⟩

theorem mem_cands {ops : List Op} {c : Cand} :
    c ∈ cands ops ↔ ∃ o ∈ ops, (⟨o.inode, o.effect, o⟩ : Cand) = c := by
  unfold cands; exact List.mem_map

theorem render_perm {l₁ l₂ : List Op} (h : ∀ o, o ∈ l₁ ↔ o ∈ l₂) : render l₁ = render l₂ := by
  unfold render
  congr 1
  funext c
  apply propext
  rw [mem_cands, mem_cands]
  exact ⟨fun ⟨o, ho, e⟩ => ⟨o, (h o).1 ho, e⟩, fun ⟨o, ho, e⟩ => ⟨o, (h o).2 ho, e⟩⟩

theorem conserve (ops : List Op) (o : Op) (ho : o ∈ ops) : (render ops).Reflected o := by
  show _ ∈ cands ops
  exact mem_cands.2 ⟨o, ho, rfl⟩

def treeKind : Mochi.Kind where
  Op := Op
  View := TGraph
  render := render
  render_perm := render_perm
  Reflected := TGraph.Reflected
  conserve := conserve
  Clean := TGraph.Clean

def union (g h : TGraph) : TGraph := ⟨fun c => g.cand c ∨ h.cand c⟩

theorem render_append (l₁ l₂ : List Op) : render (l₁ ++ l₂) = union (render l₁) (render l₂) := by
  unfold render union
  congr 1
  funext c
  apply propext
  unfold cands
  rw [List.map_append, List.mem_append]

def treeMerge : Mochi.Merge treeKind where
  join := union
  empty := render []
  render_nil := rfl
  render_append := render_append

theorem dead_iff (ops : List Op) (c : Cand) : (render ops).dead c ↔ c.dead ops = true := by
  unfold TGraph.dead Cand.dead
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c', hc', hi, hh⟩
    obtain ⟨o, ho, rfl⟩ := mem_cands.1 hc'
    exact ⟨o, ho, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hi, hh⟩⟩
  · rintro ⟨o, ho, hc⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨⟨o.inode, o.effect, o⟩, mem_cands.2 ⟨o, ho, rfl⟩, hc.1, hc.2⟩

theorem alive_eq (ops : List Op) : (render ops).Alive = Alive ops := by
  funext f x
  apply propext
  unfold TGraph.Alive Alive
  constructor
  · rintro ⟨c, hc, hi, hd, ht⟩
    refine ⟨c, hc, hi, ?_, ht⟩
    cases h : c.dead ops
    · rfl
    · exact absurd ((dead_iff ops c).2 h) hd
  · rintro ⟨c, hc, hi, hd, ht⟩
    refine ⟨c, hc, hi, fun h => ?_, ht⟩
    rw [(dead_iff ops c).1 h] at hd; cases hd

theorem reach_eq (ops : List Op) : (render ops).Reach = Reach ops := by
  funext a b
  apply propext
  constructor
  · intro h
    induction h with
    | edge ha => rw [alive_eq] at ha; exact .edge ha
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro h
    induction h with
    | edge ha => rw [← alive_eq] at ha; exact .edge ha
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem denotes_iff (ops : List Op) (t : Tree) : (render ops).Denotes t ↔ TreeDenotes ops t := by
  unfold TGraph.Denotes TreeDenotes
  rw [alive_eq, reach_eq]

theorem denotes_iff_spec {ops : List Op} (h : Hist ops) (t : Tree) :
    (treeKind.render ops).Denotes t ↔ SpecDenotes ops t :=
  (denotes_iff ops t).trans (tree_iff_spec h t)

end Mochi.Impl.TreeK
