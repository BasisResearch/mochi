import Mochi.Git.Proof.Bytes

/-! Codec proofs for header fields with continuation lines. -/

namespace Mochi.Git.Proof

theorem splitLines_ne_nil (x : Bytes) : splitLines x ≠ [] := by
  induction x with
  | nil => simp [splitLines]
  | cons y r ih =>
    simp only [splitLines]
    split
    · simp
    · split <;> simp

theorem splitLines_append {v r : Bytes} (hv : 0x0a ∉ v) {l : Bytes} {ls : List Bytes}
    (hr : splitLines r = l :: ls) : splitLines (v ++ r) = (v ++ l) :: ls := by
  induction v with
  | nil => simpa using hr
  | cons y v ih =>
    simp only [List.mem_cons, not_or] at hv
    simp only [List.cons_append, splitLines, Ne.symm hv.1, ite_false, ih hv.2]

theorem splitLines_joinLines {v : Bytes} {cs : List Bytes} (hv : 0x0a ∉ v)
    (hc : ∀ c ∈ cs, 0x0a ∉ c) : splitLines (joinLines v cs) = v :: cs := by
  induction cs generalizing v with
  | nil =>
    have := splitLines_append (r := []) hv (l := []) (ls := []) (by simp [splitLines])
    simpa [joinLines] using this
  | cons c cs ih =>
    have ih := ih (hc c (by simp)) (fun c' h => hc c' (by simp [h]))
    have h0 : splitLines (0x0a :: joinLines c cs) = [] :: c :: cs := by
      simp [splitLines, ih]
    have := splitLines_append hv h0
    simpa [joinLines] using this

theorem joinLines_cons (x : UInt8) (l : Bytes) (ls : List Bytes) :
    joinLines (x :: l) ls = x :: joinLines l ls := by
  cases ls <;> simp [joinLines]

theorem joinLines_splitLines {x v : Bytes} {vs : List Bytes} (h : splitLines x = v :: vs) :
    joinLines v vs = x := by
  induction x generalizing v vs with
  | nil => simp [splitLines] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | cons y r ih =>
    simp only [splitLines] at h
    split at h
    · rename_i hy
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases e : splitLines r with
      | nil => exact absurd e (splitLines_ne_nil r)
      | cons v' vs' => simp [joinLines, ih e, hy]
    · cases e : splitLines r with
      | nil => exact absurd e (splitLines_ne_nil r)
      | cons l ls =>
        rw [e] at h; simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [joinLines_cons, ih e]

theorem splitLines_newline_free (x : Bytes) : ∀ w ∈ splitLines x, 0x0a ∉ w := by
  induction x with
  | nil => simp [splitLines]
  | cons y r ih =>
    simp only [splitLines]
    split
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp
      · exact ih w hw
    · rename_i hy
      cases e : splitLines r with
      | nil => exact absurd e (splitLines_ne_nil r)
      | cons l ls =>
        rw [e] at ih
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · simp only [List.mem_cons, not_or]
          exact ⟨fun h => hy h.symm, ih l (by simp)⟩
        · exact ih w (by simp [hw])

theorem Field.lines_eq {f : Field} {v : Bytes} {vs : List Bytes} (h : splitLines f.value = v :: vs) :
    f.lines = (f.key ++ 0x20 :: v) :: vs.map (0x20 :: ·) := by
  simp [Field.lines, h]

theorem linesFieldsAux_conts {L : List Bytes} {cs : List Bytes} {fs : List Field}
    (hL : linesFieldsAux L = some (cs, fs)) (vs : List Bytes) (hv : ∀ c ∈ vs, 0x0a ∉ c) :
    linesFieldsAux (vs.map (0x20 :: ·) ++ L) = some (vs ++ cs, fs) := by
  induction vs with
  | nil => simpa using hL
  | cons c vs ih =>
    have ih := ih (fun c' h => hv c' (by simp [h]))
    have hc : (0x0a : UInt8) ∉ (0x20 : UInt8) :: c := by
      simp only [List.mem_cons, not_or]; exact ⟨by decide, hv c (by simp)⟩
    simp only [List.map_cons, List.cons_append, linesFieldsAux, hc, ite_false, ih]
    rfl

theorem linesFieldsAux_fieldsLines {fs : List Field} (h : ∀ f ∈ fs, f.WF) :
    linesFieldsAux (fieldsLines fs) = some ([], fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨hk, hks, hkn⟩ := h f (by simp)
    have ih := ih (fun f' hf => h f' (by simp [hf]))
    obtain ⟨key, value⟩ := f
    simp only [fieldsLines, List.flatMap_cons] at ih ⊢
    cases e : splitLines value with
    | nil => exact absurd e (splitLines_ne_nil value)
    | cons v vs =>
      have hnf := splitLines_newline_free value
      rw [e] at hnf
      have hconts := linesFieldsAux_conts ih vs (fun c hc => hnf c (by simp [hc]))
      rw [Field.lines_eq (f := ⟨key, value⟩) e]
      simp only [List.cons_append, List.append_nil] at hconts ⊢
      have hl : (0x0a : UInt8) ∉ key ++ 0x20 :: v := by
        simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨hkn, by decide, hnf v (by simp)⟩
      obtain ⟨k0, kr, rfl⟩ : ∃ k0 kr, key = k0 :: kr := by
        cases key with
        | nil => exact absurd rfl hk
        | cons k0 kr => exact ⟨k0, kr, rfl⟩
      have hk0 : k0 ≠ 0x20 := fun e => hks (by simp [e])
      rw [linesFieldsAux, ite_eq_right hl, hconts]
      simp only [Option.bind_eq_bind, Option.bind_some, List.cons_append]
      split
      · rename_i heq; simp at heq; exact absurd heq.1 hk0
      · rw [← List.cons_append, splitOn?_append' hks]
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
          Field.mk.injEq, true_and, and_true]
        exact joinLines_splitLines e

theorem linesFieldsAux_sound {ls : List Bytes} {cs : List Bytes} {fs : List Field}
    (h : linesFieldsAux ls = some (cs, fs)) :
    (∀ c ∈ cs, 0x0a ∉ c) ∧ ls = cs.map (0x20 :: ·) ++ fieldsLines fs := by
  induction ls using linesFieldsAux.induct generalizing cs fs with
  | case1 => simp [linesFieldsAux] at h; obtain ⟨rfl, rfl⟩ := h; simp [fieldsLines]
  | case2 l ls hl => simp [linesFieldsAux, hl] at h
  | case3 l ls hl ih =>
    rw [linesFieldsAux, ite_eq_right hl] at h
    cases e : linesFieldsAux ls with
    | none => simp [e] at h
    | some r =>
      obtain ⟨cs', fs'⟩ := r
      obtain ⟨ih1, ih2⟩ := ih e
      simp only [e, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i rest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, by simp [ih2]⟩
        intro c hc; simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact fun hm => hl (by simp [hm])
        · exact ih1 c hc
      · cases es : splitOn? 0x20 l with
        | none => simp [es] at h
        | some kv =>
          obtain ⟨k, v⟩ := kv
          simp only [es, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hlkv, -⟩ := splitOn?_some es
          have hv : (0x0a : UInt8) ∉ v := fun hm => hl (by simp [hlkv, hm])
          refine ⟨by simp, ?_⟩
          simp only [List.map_nil, List.nil_append, fieldsLines, List.flatMap_cons]
          rw [Field.lines_eq (splitLines_joinLines hv ih1), List.cons_append, ih2, hlkv]
          rfl

theorem linesFields_fieldsLines {fs : List Field} (h : ∀ f ∈ fs, f.WF) :
    linesFields (fieldsLines fs) = some fs := by
  simp [linesFields, linesFieldsAux_fieldsLines h]

theorem fieldsLines_linesFields {ls : List Bytes} {fs : List Field} (h : linesFields ls = some fs) :
    fieldsLines fs = ls := by
  unfold linesFields at h
  cases e : linesFieldsAux ls with
  | none => simp [e] at h
  | some r =>
    obtain ⟨cs, fs'⟩ := r
    simp only [e, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hc; cases h
      have := (linesFieldsAux_sound e).2
      rw [hc] at this; simpa using this.symm
    · cases h

end Mochi.Git.Proof
