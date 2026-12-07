import Mochi.Impl.WorkspaceDefs
import Mochi.Impl.BCodec

/-!
# Comparing lines with bytes without converting them

`eqLinesB ls b` decides `ls = splitLines b.toList` by walking `b` once,
without building `b.toList` or its lines (`eqLinesB_eq`). The fast snapshot
over `ByteArray` workspaces (`Fast/SnapshotB.lean`) uses it to recognise
unchanged files.
-/

namespace Mochi.Impl.Fast

/-- Match the rest of the current line `cur`, then the lines `rest`, against
the bytes. -/
def eqGo : List UInt8 → List Bytes → List UInt8 → Bool
  | cur, rest, [] => cur.isEmpty && rest.isEmpty
  | cur, rest, x :: xs =>
    if x == nl then cur.isEmpty && (match rest with
      | l :: r => eqGo l r xs
      | [] => false)
    else match cur with
      | c :: cs => c == x && eqGo cs rest xs
      | [] => false

theorem splitOn_cons_nl (xs : List UInt8) : (nl :: xs).splitOn nl = [] :: xs.splitOn nl := by
  simp [List.splitOn, List.splitOnP_cons_eq_ite_modifyHead]

theorem splitOn_cons_ne {x : UInt8} (hx : x ≠ nl) (xs : List UInt8) :
    (x :: xs).splitOn nl = (xs.splitOn nl).modifyHead (x :: ·) := by
  simp [List.splitOn, List.splitOnP_cons_eq_ite_modifyHead, hx]

theorem eqGo_eq : ∀ (xs : List UInt8) (cur : List UInt8) (rest : List Bytes),
    eqGo cur rest xs = decide (cur :: rest = xs.splitOn nl)
  | [], cur, rest => by
    simp only [eqGo, List.splitOn_nil]
    cases cur <;> cases rest <;> simp
  | x :: xs, cur, rest => by
    simp only [eqGo]
    by_cases hx : x = nl
    · subst hx
      simp only [beq_self_eq_true, if_true, splitOn_cons_nl]
      cases rest with
      | nil =>
        have := List.splitOnP_ne_nil (· == nl) xs
        cases cur <;> simp_all [List.splitOn]
      | cons l r => cases cur <;> simp [eqGo_eq xs l r]
    · have hb : (x == nl) = false := by simpa using hx
      simp only [hb, Bool.false_eq_true, if_false, splitOn_cons_ne hx]
      have hne := List.splitOnP_ne_nil (· == nl) xs
      obtain ⟨s, ss, hs⟩ : ∃ s ss, xs.splitOn nl = s :: ss := by
        cases h : xs.splitOn nl with
        | nil => exact absurd h (by simpa [List.splitOn] using hne)
        | cons s ss => exact ⟨s, ss, rfl⟩
      rw [hs]
      cases cur with
      | nil => simp
      | cons c cs =>
        dsimp only
        rw [eqGo_eq xs cs rest, hs]
        simp only [List.modifyHead_cons, List.cons.injEq]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- `eqGo` over a `ByteArray` from index `i`. -/
def eqGoB (b : ByteArray) (cur : List UInt8) (rest : List Bytes) (i : Nat) : Bool :=
  if h : i < b.size then
    let x := b[i]
    if x == nl then cur.isEmpty && (match rest with
      | l :: r => eqGoB b l r (i + 1)
      | [] => false)
    else match cur with
      | c :: cs => c == x && eqGoB b cs rest (i + 1)
      | [] => false
  else cur.isEmpty && rest.isEmpty
termination_by b.size - i

theorem eqGoB_eq (b : ByteArray) (cur : List UInt8) (rest : List Bytes) (i : Nat) :
    eqGoB b cur rest i = eqGo cur rest (b.toList.drop i) := by
  induction h : b.size - i using Nat.strongRecOn generalizing cur rest i with
  | _ n ih =>
    unfold eqGoB
    split
    · rename_i hi
      rw [BA.drop_cons b hi]
      simp only [eqGo]
      have ih' := fun cur rest => ih (b.size - (i + 1)) (by omega) cur rest (i + 1) rfl
      split
      · cases rest with
        | nil => rfl
        | cons l r => simp only [ih']
      · cases cur with
        | nil => rfl
        | cons c cs => simp only [ih']
    · rename_i hi
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp [eqGo]

/-- `ls = splitLines b.toList`, decided in one pass over `b`. -/
def eqLinesB (ls : List Bytes) (b : ByteArray) : Bool :=
  match ls with
  | [] => false
  | l :: r => eqGoB b l r 0

theorem eqLinesB_eq (ls : List Bytes) (b : ByteArray) :
    eqLinesB ls b = decide (ls = splitLines b.toList) := by
  cases ls with
  | nil =>
    have := List.splitOnP_ne_nil (· == nl) b.toList
    simp only [eqLinesB, splitLines]
    simp only [List.splitOn] at *
    simp [Ne.symm this]
  | cons l r =>
    simp only [eqLinesB, eqGoB_eq, eqGo_eq, splitLines, List.drop_zero]
    exact decide_eq_decide.mpr Iff.rfl

end Mochi.Impl.Fast
