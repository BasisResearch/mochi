import Mochi.Impl.BCodec

/-!
# C16-R-disk S5: decoding ASCII strings at once

`BCodec.string` decodes a string one character at a time (each a varint through `iso nat`),
into an array, then a list, then the string. Its strings (paths, line keys, agents, intents)
are almost always ASCII, and an ASCII character is its own byte: `stringF` checks the bytes
and pushes them into the string in one loop, and falls back to `string` otherwise. It is the
same codec (`string_eq_stringF`), so compiled code runs it (`@[csimp]`).
-/

namespace Mochi.Impl
namespace BCodec

/-- The `n` bytes from `j` are all ASCII. -/
def allA (arr : ByteArray) : Nat → Nat → Bool
  | _, 0 => true
  | j, n + 1 => if h : j < arr.size then decide (arr[j] < 128) && allA arr (j + 1) n else false

/-- Push the `n` bytes from `j` onto `s` as characters. -/
def strA (arr : ByteArray) : Nat → Nat → String → String
  | _, 0, s => s
  | j, n + 1, s => strA arr (j + 1) n (s.push (Char.ofNat arr[j]!.toNat))

theorem char_dec_ascii (arr : ByteArray) (j : Nat) (h : j < arr.size) (hb : arr[j] < 128) :
    char.dec arr j = some (Char.ofNat arr[j].toNat, j + 1) := by
  show (decNatB arr j).map _ = _
  unfold decNatB
  rw [dif_pos h]
  have : arr[j].toNat < 128 := hb
  simp [this]

theorem ofList_push (l : List Char) (c : Char) : String.ofList (l ++ [c]) = (String.ofList l).push c :=
  String.toList_injective (by rw [String.toList_ofList, String.toList_push, String.toList_ofList])

theorem decNB_ascii (arr : ByteArray) : ∀ (n j : Nat) (acc : Array Char), allA arr j n = true →
    (decNB char arr n j acc).map (fun (l, k) => (String.ofList l, k)) =
      some (strA arr j n (String.ofList acc.toList), j + n)
  | 0, j, acc, _ => by simp [decNB, strA]
  | n + 1, j, acc, h => by
    unfold allA at h
    split at h
    · rename_i hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      unfold decNB
      rw [char_dec_ascii arr j hj h.1]
      simp only []
      rw [decNB_ascii arr n (j + 1) (acc.push _) h.2, Array.toList_push, ofList_push]
      simp only [strA, getElem!_pos arr j hj, Nat.add_right_comm j 1 n, Nat.add_assoc]
    · cases h

/-- `string`'s decoder, ASCII strings at once. -/
def decStrF (arr : ByteArray) (i : Nat) : Option (String × Nat) :=
  match decNatB arr i with
  | some (n, j) => if allA arr j n then some (strA arr j n "", j + n) else string.dec arr i
  | none => none

theorem decStrF_eq : decStrF = string.dec := by
  funext arr i
  unfold decStrF
  cases hd : decNatB arr i with
  | none =>
    show none = ((do let (n, j) ← decNatB arr i; decNB char arr n j #[]) : Option _).map _
    rw [hd]; rfl
  | some p =>
    obtain ⟨n, j⟩ := p
    simp only []
    split
    · rename_i ha
      show _ = ((do let (n, j) ← decNatB arr i; decNB char arr n j #[]) : Option _).map _
      rw [hd]
      have := decNB_ascii arr n j #[] ha
      simp only [Array.toList_empty] at this
      have e : String.ofList [] = "" := String.toList_injective (by simp)
      rw [e] at this
      simp only [Option.bind_some]
      exact this.symm
    · rfl

def stringF : BCodec Codec.string :=
  { string with dec := decStrF, dec_ok := by rw [decStrF_eq]; exact string.dec_ok }

theorem ext_ed {α : Type} {c : Codec α} {B B' : BCodec c} (he : B.enc = B'.enc) (hd : B.dec = B'.dec) :
    B = B' := by
  cases B; cases B'; cases he; cases hd; rfl

@[csimp] theorem string_eq_stringF : @string = @stringF :=
  ext_ed rfl decStrF_eq.symm

end BCodec
end Mochi.Impl
