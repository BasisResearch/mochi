import Mochi.Facts.Fingerprint

/-! Parent evidence for the joined-tree checker. The driver supplies only
numbered current heads as donors. A baseline is a comparison input, never
an extra donor. Equality is on the complete elaborated node. -/
namespace Mochi.Facts.Join
open Fp

structure Parent where
  number : Nat
  nodes : Nodes
  statements : List String
  meanings : List (String × String)

/-- A changed declaration and, for a retired compiler auxiliary, the
written declaration whose new body no longer produces it. -/
structure Claim where
  name : String
  owner : String
  fingerprint : Option String
  deriving Inhabited

def pinned (statements : List String) (meanings : List (String × String)) (c : Claim) : Bool :=
  match c.fingerprint with
  | none => statements.contains c.owner
  | some fp => meanings.contains (c.owner,fp)

def matchesNode (target : Nodes) (c : Claim) (p : Parent) : Bool :=
  target[c.owner]?.isSome && p.nodes[c.owner]? == target[c.owner]? &&
    p.nodes[c.name]? == target[c.name]? && pinned p.statements p.meanings c

def origin (source : Nat) (parents : List Parent) (target : Nodes) (c : Claim) : Option Parent :=
  parents.find? fun p => p.number != source && matchesNode target c p

/-- No unresolved requirement may disappear from the verdict. -/
def residual (source : Nat) (parents : List Parent) (target : Nodes) (cs : List Claim) :=
  cs.filter fun c => (origin source parents target c).isNone

theorem residual_empty_iff (source parents target cs) :
    residual source parents target cs = [] ↔
      ∀ c ∈ cs, ∃ p ∈ parents, p.number ≠ source ∧
        target[c.owner]?.isSome = true ∧ p.nodes[c.owner]? = target[c.owner]? ∧
        p.nodes[c.name]? = target[c.name]? ∧ pinned p.statements p.meanings c = true := by
  simp [residual, List.filter_eq_nil_iff, origin, List.find?_eq_none, matchesNode,
    Bool.and_eq_true, and_assoc]

#print axioms residual_empty_iff
end Mochi.Facts.Join
