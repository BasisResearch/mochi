import Mochi.Spec.Kind

/-!
# Level A0: the line kind (graggles)

Mimram & Di Giusto's free pushout completion, as in Pijul: a file is a graph
of lines. An insertion names its neighbours; a deletion marks a line dead.
A file is clean when its live lines have exactly one order consistent with the
edges (dead lines are passed through). Otherwise the graph *is* the conflict.

**Known gap (2026-11-15):** this `Clean` misses Pijul's *deletion conflicts*.
If one change deletes a block while a concurrent change inserts a line inside
it, the inserted line survives in a clean view, a silent fault. The intended
contract is `Serial.lean`: this graggle must be proved a refinement of the
generic serializable kind for lines, which flags that case (the insert reads
the deleted anchor, the delete reads the gap the insert writes, a cycle).
Graggles are the efficient representation, not the definition.
-/

namespace Mochi.NaiveLines

inductive Op where
  | ins (a : AtomId) (text : String) (prev next : Option AtomId)
  | del (a : AtomId)
  deriving DecidableEq

/-- A graggle, given by predicates so that it is a function of the op set. -/
structure Graggle where
  inserted : AtomId → Prop
  deleted : AtomId → Prop
  text : AtomId → String → Prop
  edge : AtomId → AtomId → Prop

def render (ops : List Op) : Graggle where
  inserted a := ∃ s p n, Op.ins a s p n ∈ ops
  deleted a := Op.del a ∈ ops
  text a s := ∃ p n, Op.ins a s p n ∈ ops
  -- `b` was inserted after `a`, or `a` was inserted before `b`
  edge a b := (∃ s n, Op.ins b s (some a) n ∈ ops) ∨ (∃ s p, Op.ins a s p (some b) ∈ ops)

def Graggle.alive (g : Graggle) (a : AtomId) : Prop := g.inserted a ∧ ¬ g.deleted a

/-- Reachability through any lines, dead or alive (dead lines keep order). -/
inductive Graggle.Before (g : Graggle) : AtomId → AtomId → Prop
  | step {a b} : g.edge a b → g.Before a b
  | trans {a b c} : g.Before a b → g.Before b c → g.Before a c

/-- Clean: exactly one listing of the live lines respects the order. -/
def Graggle.Clean (g : Graggle) : Prop :=
  ∃ l : List AtomId, (∀ a, a ∈ l ↔ g.alive a) ∧ l.Nodup ∧
    (∀ l' : List AtomId, (∀ a, a ∈ l' ↔ g.alive a) → l'.Nodup →
      (∀ i j (hi : i < l'.length) (hj : j < l'.length),
        g.Before (l'[i]) (l'[j]) → i < j) → l' = l) ∧
    (∀ i j (hi : i < l.length) (hj : j < l.length),
        g.Before (l[i]) (l[j]) → i < j)

def reflected (g : Graggle) : Op → Prop
  | .ins a s _ _ => g.text a s
  | .del a => g.deleted a

def kind : Kind where
  Op := Op
  View := Graggle
  render := render
  render_perm := by
    intro l₁ l₂ h
    simp only [render, h]
  Reflected := reflected
  conserve := by
    intro ops o ho
    cases o with
    | ins a s p n => exact ⟨p, n, ho⟩
    | del a => exact ho
  Clean := Graggle.Clean

end Mochi.NaiveLines
