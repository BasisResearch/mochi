import Mochi.Remote.TreeGate

/-! A checked merge must publish the heads whose joined tree was checked.
The shell reads this witness at the commit lane, before WAL or audit effects.
The ordinary planner is unchanged. The statement check itself is the existing
LeanFacts tree check, performed by tools/checked_refresh.py before sending.
-/
namespace Mochi.Remote.CheckedMerge
open Mochi Mochi.Impl.Agent

def message : String :=
  "refused: main moved since the joined tree's statement check; nothing written. Run checked_refresh.py again.\n"

def refusal (expected actual : Option (List Nat)) : Option Resp :=
  match expected with
  | none => none
  | some heads => if actual = some heads then none else some (.fail message)

def guard (expected actual : Option (List Nat)) (p : Plan) : Plan :=
  match refusal expected actual with
  | none => p
  | some r => ⟨none, [], r⟩

theorem guard_eq_old (expected actual : Option (List Nat)) (p : Plan)
    (h : refusal expected actual = none) : guard expected actual p = p := by
  simp [guard, h]

theorem guard_matching (heads : List Nat) (p : Plan) :
    guard (some heads) (some heads) p = p := by simp [guard, refusal]

theorem guard_unchecked (actual : Option (List Nat)) (p : Plan) :
    guard none actual p = p := rfl

theorem guard_moved (heads : List Nat) (actual : Option (List Nat)) (p : Plan)
    (h : actual ≠ some heads) :
    guard (some heads) actual p = ⟨none, [], .fail message⟩ := by
  simp [guard, refusal, h]

/-- Absent is ordinary traffic; malformed or duplicate witnesses fail closed. -/
def parseTarget (target : String) : Except String (Option (List Nat)) := do
  let qs := ((target.splitOn "?").drop 1).flatMap (·.splitOn "&")
  let fields := qs.filter (fun q => (q.splitOn "=").headD "" == "mochi-checked-head")
  match fields with
  | [] => pure none
  | [q] =>
    let [_, value] := q.splitOn "=" | throw "invalid checked-merge head witness\n"
    if value.isEmpty then return some []
    let mut ids := []
    for s in value.splitOn "," do
      let some n := s.toNat? | throw "invalid checked-merge head witness\n"
      ids := ids ++ [n]
    pure (some ids)
  | _ => throw "duplicate checked-merge head witness\n"

#guard (parseTarget "/api/v1").toOption == some none
#guard (parseTarget "/api/v1?mochi-checked-head=").toOption == some (some [])
#guard (parseTarget "/api/v1?mochi-adopt=1&mochi-checked-head=12,14").toOption == some (some [12,14])
#guard (parseTarget "/api/v1?mochi-checked-head=oops").toOption.isNone
#guard (parseTarget "/api/v1?mochi-checked-head=1&mochi-checked-head=2").toOption.isNone

#print axioms guard_eq_old
#print axioms guard_matching
#print axioms guard_unchecked
#print axioms guard_moved
end Mochi.Remote.CheckedMerge
