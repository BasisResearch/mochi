import Mochi.Impl.Fast.CkptB

/-!
# Asking for the objects early

`loadC` reads only the first bytes of the checkpoint when it has no objects
file; `loadC_eq`: this changes nothing (`loadC = loadC0`). A decodable
checkpoint's first bytes give its `logLen` (`peek_of_readCkpt`), and without
the objects `loadC0` loads only when the checkpoint covers the whole log.
-/

namespace Mochi.Impl.Fast

open Codec Cli

theorem decNat_append : ∀ {b r : Bytes} {n : Nat} (q : Bytes), decNat b = some (n, r) →
    decNat (b ++ q) = some (n, r ++ q)
  | [], _, _, _, h => by cases h
  | x :: b, r, n, q, h => by
    simp only [List.cons_append, decNat] at h ⊢
    split at h
    · rename_i hx
      simp only [hx, ↓reduceIte]
      cases h; rfl
    · rename_i hx
      simp only [hx, ↓reduceIte]
      cases h' : decNat b with
      | none => rw [h'] at h; cases h
      | some p =>
        obtain ⟨m, r'⟩ := p
        rw [h'] at h
        cases h
        rw [decNat_append q h']
        rfl

theorem prod_dec_some {α β : Type} {ca : Codec α} {cb : Codec β} {b r : Bytes} {a : α} {x : β}
    (h : (prod ca cb).dec b = some ((a, x), r)) : ∃ r1, ca.dec b = some (a, r1) ∧ cb.dec r1 = some (x, r) := by
  cases h1 : ca.dec b with
  | none => simp [prod, h1] at h
  | some p =>
    obtain ⟨a', r1⟩ := p
    cases h2 : cb.dec r1 with
    | none => simp [prod, h1, h2] at h
    | some q =>
      obtain ⟨x', r2⟩ := q
      simp [prod, h1, h2] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨r1, rfl, h2⟩

/-- A decodable checkpoint's first bytes give its `logLen`. -/
theorem peek_of_readCkpt {b : Bytes} {k : Ckpt} (h : readCkpt b = some k) : peekLogLen b = some k.logLen := by
  rw [readCkpt_eq] at h
  cases hu : unframe b with
  | none => rw [hu] at h; cases h
  | some pr =>
    obtain ⟨p, t⟩ := pr
    rw [hu] at h
    cases t with
    | cons _ _ => cases h
    | nil =>
      simp only at h
      unfold unframe at hu
      cases hn : decNat b with
      | none => rw [hn] at hu; cases hu
      | some nr =>
        obtain ⟨n, r0⟩ := nr
        rw [hn] at hu
        simp only at hu
        split at hu
        · simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, -⟩ := hu
          have hd : ckptC.dec (r0.take n) = some (k, []) := by
            unfold Codec.decode at h
            split at h
            · cases h; assumption
            · cases h
          simp only [ckptC, iso, Option.map_eq_some_iff] at hd
          obtain ⟨⟨⟨v, o, l, rest⟩, r⟩, hd, he⟩ := hd
          cases he
          obtain ⟨r1, h1, hd⟩ := prod_dec_some hd
          obtain ⟨r2, h2, hd⟩ := prod_dec_some hd
          obtain ⟨r3, h3, -⟩ := prod_dec_some hd
          have h1' := decNat_append (r0.drop n) h1
          rw [List.take_append_drop] at h1'
          have h2' := decNat_append (r0.drop n) h2
          have h3' := decNat_append (r0.drop n) h3
          simp [peekLogLen, peekLog, hn, h1', h2', h3']
        · cases hu

/-- Without the objects, `loadC0` loads only from a checkpoint covering the
whole log. -/
theorem loadC0_none {ck log : Bytes} (h : peekLogLen ck ≠ some log.length) : loadC0 ck log none = .needObjects := by
  unfold loadC0
  cases hk : readCkpt ck with
  | none => rfl
  | some k =>
    simp only
    have hl := peek_of_readCkpt hk
    split
    · rfl
    · split
      · rfl
      · rename_i hc _ _
        have hlen : (log.take k.logLen).length = k.logLen := by
          revert hc; cases (log.take k.logLen).length == k.logLen <;> simp_all
        have hne : (log.drop k.logLen).isEmpty = false := by
          cases he : (log.drop k.logLen).isEmpty
          · rfl
          · exfalso
            rw [List.isEmpty_iff] at he
            have : log.length ≤ k.logLen := List.drop_eq_nil_iff.1 he
            have : log.length = k.logLen := by
              rw [List.length_take] at hlen; omega
            exact h (by rw [hl, this])
        simp only [hne, Bool.false_eq_true, ↓reduceIte]

theorem loadC_eq (ck log : Bytes) (objs : Option Bytes) : loadC ck log objs = loadC0 ck log objs := by
  unfold loadC
  cases objs with
  | some _ => rfl
  | none =>
    by_cases h : peekLogLen ck = some log.length
    · simp [h]
    · simp only [Option.isNone_none, Bool.true_and]
      rw [loadC0_none h]
      simp [h]

end Mochi.Impl.Fast
