import Mochi.Git.Proof.Bytes

/-! Codec proofs for tree bodies, header lines and header fields. -/

namespace Mochi.Git.Proof

/-! ## Trees -/

theorem encodeTree_cons (e : Entry) (es : List Entry) :
    encodeTree (e :: es) = e.mode ++ 0x20 :: (e.name ++ 0 :: (e.hash ++ encodeTree es)) := by
  simp [encodeTree, Entry.encode]

theorem decodeTree_encodeTree {hl : Nat} {es : List Entry} (h : ∀ e ∈ es, e.WF hl) :
    decodeTree hl (encodeTree es) = some es := by
  induction es with
  | nil => simp [encodeTree, decodeTree]
  | cons e es ih =>
    obtain ⟨hm, hn, hh⟩ := h e (by simp)
    have ih := ih (fun e' he' => h e' (by simp [he']))
    rw [encodeTree_cons]
    have hs1 := splitOn?_append' (r := e.name ++ 0 :: (e.hash ++ encodeTree es)) hm
    have hs2 := splitOn?_append' (r := e.hash ++ encodeTree es) hn
    generalize hX : e.mode ++ 0x20 :: (e.name ++ 0 :: (e.hash ++ encodeTree es)) = X at hs1
    obtain ⟨y, b', rfl⟩ : ∃ y b', X = y :: b' := by
      cases X with
      | nil => cases e.mode <;> simp at hX
      | cons y b' => exact ⟨y, b', rfl⟩
    rw [decodeTree]
    split
    · rename_i hc; rw [hs1] at hc; cases hc
    · rename_i mode r hc
      rw [hs1] at hc; cases hc
      split
      · rename_i hc; rw [hs2] at hc; cases hc
      · rename_i name r' hc
        rw [hs2] at hc; cases hc
        have hlen : ¬ (e.hash ++ encodeTree es).length < hl := by simp [hh]
        rw [ite_eq_right hlen]
        subst hh
        rw [List.drop_left, List.take_left, ih]
        rfl

theorem encodeTree_decodeTree {hl : Nat} {b : Bytes} {es : List Entry}
    (h : decodeTree hl b = some es) : encodeTree es = b ∧ ∀ e ∈ es, e.WF hl := by
  induction b using decodeTree.induct hl generalizing es with
  | case1 => simp [decodeTree] at h; subst h; simp [encodeTree]
  | case2 x r hs =>
    rw [decodeTree] at h; split at h
    · cases h
    · rename_i hc; rw [hs] at hc; cases hc
  | case3 x r mode r' hs hs2 =>
    rw [decodeTree] at h; split at h
    · cases h
    · rename_i hc; rw [hs] at hc; cases hc
      split at h
      · cases h
      · rename_i hc; rw [hs2] at hc; cases hc
  | case4 x r mode r' hs name r'' hs2 hlt =>
    rw [decodeTree] at h; split at h
    · cases h
    · rename_i hc; rw [hs] at hc; cases hc
      split at h
      · cases h
      · rename_i hc; rw [hs2] at hc; cases hc
        rw [ite_eq_left hlt] at h; cases h
  | case5 x r mode r' hs name r'' hs2 hlt ih =>
    rw [decodeTree] at h; split at h
    · cases h
    · rename_i hc; rw [hs] at hc; cases hc
      split at h
      · cases h
      · rename_i hc; rw [hs2] at hc; cases hc
        rw [ite_eq_right hlt] at h
        cases e : decodeTree hl (List.drop hl r'') with
        | none => rw [e] at h; cases h
        | some es' =>
          rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨ih1, ih2⟩ := ih e
          obtain ⟨h1, h1n⟩ := splitOn?_some hs
          obtain ⟨h2, h2n⟩ := splitOn?_some hs2
          refine ⟨?_, ?_⟩
          · rw [encodeTree_cons, ih1, List.take_append_drop, h1, h2]
          · intro e' he'
            simp only [List.mem_cons] at he'
            rcases he' with rfl | he'
            · exact ⟨h1n, h2n, by simp; omega⟩
            · exact ih2 e' he'

/-! ## Header lines -/

theorem decodeHeaded_encode {c : Headed} (h : c.WF) : decodeHeaded c.encode = some c := by
  obtain ⟨lines, msg⟩ := c
  simp only [Headed.WF] at h
  simp only [Headed.encode]
  induction lines with
  | nil => simp [decodeHeaded]
  | cons l ls ih =>
    obtain ⟨hne, hnl⟩ := h l (by simp)
    have ih := ih (fun l' hl' => h l' (by simp [hl']))
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    obtain ⟨y, l', rfl⟩ : ∃ y l', l = y :: l' := by
      cases l with
      | nil => exact absurd rfl hne
      | cons y l' => exact ⟨y, l', rfl⟩
    have hy : y ≠ 0x0a := fun e => hnl (by simp [e])
    have hs := splitOn?_append' (r := List.flatMap (· ++ [0x0a]) ls ++ 0x0a :: msg) hnl
    simp only [List.cons_append] at hs ⊢
    rw [decodeHeaded]
    · split
      · rename_i hc; rw [hs] at hc; cases hc
      · rename_i hc
        rw [hs] at hc; cases hc
        rw [ih]; rfl
    · exact hy

theorem encode_decodeHeaded {b : Bytes} {c : Headed} (h : decodeHeaded b = some c) :
    c.encode = b ∧ c.WF := by
  induction b using decodeHeaded.induct generalizing c with
  | case1 => simp [decodeHeaded] at h
  | case2 m =>
    simp [decodeHeaded] at h; subst h
    simp [Headed.encode, Headed.WF]
  | case3 y b hy hs =>
    rw [decodeHeaded] at h
    · split at h
      · cases h
      · rename_i hc; rw [hs] at hc; cases hc
    · exact hy
  | case4 y b hy l r hs ih =>
    rw [decodeHeaded] at h
    · split at h
      · cases h
      · rename_i hc; rw [hs] at hc; cases hc
        cases e : decodeHeaded r with
        | none => rw [e] at h; cases h
        | some c' =>
          rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨ih1, ih2⟩ := ih e
          obtain ⟨h1, h1n⟩ := splitOn?_some hs
          refine ⟨?_, ?_⟩
          · unfold Headed.encode at ih1 ⊢
            rw [h1, ← ih1]; simp
          · intro l' hl'
            simp only [List.mem_cons] at hl'
            rcases hl' with rfl | hl'
            · refine ⟨?_, h1n⟩
              rintro rfl
              simp at h1; exact hy h1.1
            · exact ih2 l' hl'
    · exact hy

end Mochi.Git.Proof
