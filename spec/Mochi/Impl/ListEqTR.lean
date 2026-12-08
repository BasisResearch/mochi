/-!
# Tail-recursive equality of lists in compiled code

Core's `DecidableEq (List α)` (`List.hasDecEq`) recurses once per element and
is not a tail call, so comparing two long lists overflows the stack. Mochi
compares whole files as `Bytes = List UInt8`: the boot's fast path tests
`valid co = co` on the `objects` file (`Crash.fastOK`), and an `objects` file
of about 20 MB aborted every `mochi` command with "Stack overflow detected"
(found by the full-history mogi sweep, `docs/mogi-sweep.md`).

`decEqTR` decides the same proposition with a loop; the `@[csimp]` theorems
make the compiler use it wherever `instDecidableEqList` or `List.hasDecEq`
appears in code compiled after this file is imported. The theorems are
proved (decidability instances are subsingletons), so nothing is trusted.
-/

namespace Mochi.Impl

/-- Equal lists, compared by a loop (each recursive call is a tail call). -/
def listEqTR {α : Type u} [DecidableEq α] : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then listEqTR as bs else false
  | _, _ => false

theorem listEqTR_iff {α : Type u} [DecidableEq α] :
    ∀ (as bs : List α), listEqTR as bs = true ↔ as = bs
  | [], [] => by simp [listEqTR]
  | [], _ :: _ => by simp [listEqTR]
  | _ :: _, [] => by simp [listEqTR]
  | a :: as, b :: bs => by
      by_cases h : a = b
      · subst h; simp [listEqTR, listEqTR_iff as bs]
      · simp [listEqTR, h]

/-- `DecidableEq (List α)` by `listEqTR`. -/
def decEqTR {α : Type u} [DecidableEq α] (as bs : List α) : Decidable (as = bs) :=
  decidable_of_iff _ (listEqTR_iff as bs)

@[csimp] theorem hasDecEq_eq_decEqTR : @List.hasDecEq = @decEqTR := by
  funext α _ as bs; exact Subsingleton.elim _ _

@[csimp] theorem instDecidableEqList_eq_decEqTR : @instDecidableEqList = @decEqTR := by
  funext α _ as bs; exact Subsingleton.elim _ _

end Mochi.Impl
