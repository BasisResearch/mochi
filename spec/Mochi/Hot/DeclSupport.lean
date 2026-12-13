import Mochi.Hot.DeclReadsIndex

/-! A declaration parser never invents line ids. This permits a presence-only
check before parsing files that the candidate has not touched. -/
namespace Mochi.Search.DeclSupport
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

def Good (P : Nat → Prop) (s : PState) : Prop :=
  (∀ d ∈ s.cur, ∀ i ∈ d.ids, P i) ∧
  (∀ x ∈ s.pend, P x.2.1) ∧ (∀ d ∈ s.out, ∀ i ∈ d.ids, P i)

theorem flush {P : Nat → Prop} {s : PState} (h : Good P s) : Good P s.flush := by
  unfold PState.flush
  cases hc : s.cur with
  | none => exact ⟨fun d hd => by simp at hd, by simp, h.2.2⟩
  | some d =>
    refine ⟨by simp, by simp, ?_⟩
    intro e he i hi
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1 d (by simp [hc]) i (List.mem_reverse.1 hi)
    · exact h.2.2 e he i hi

theorem mono {P Q : Nat → Prop} {s : PState} (h : Good P s) (hp : ∀ i, P i → Q i) : Good Q s :=
  ⟨fun d hd i hi => hp i (h.1 d hd i hi), fun x hx => hp _ (h.2.1 x hx), fun d hd i hi => hp i (h.2.2 d hd i hi)⟩

theorem step {P : Nat → Prop} {s : PState} (h : Good P s) (path : List String)
    (ln : Nat × Nat × Bytes) (hi : P ln.2.1) : Good P (s.step path ln) := by
  obtain ⟨no, id, text⟩ := ln
  unfold PState.step
  dsimp only
  generalize hs : scan s.depth false text = scanResult
  obtain ⟨code, depth⟩ := scanResult
  dsimp only
  have hb : Good P {s with depth := depth} := h
  have hf := flush hb
  try dsimp only at hf
  cases hc : classify code with
  | some cmd =>
    cases cmd with
    | decl kw n =>
      refine ⟨?_, ?_, hf.2.2⟩
      · intro d hd i hii
        simp only [Option.mem_def, Option.some.injEq] at hd
        subst d
        simp only [List.mem_cons, List.mem_reverse, List.mem_map] at hii
        rcases hii with rfl | ⟨x, hx, rfl⟩
        · exact hi
        · exact h.2.1 x (List.mem_reverse.1 (List.dropWhile_subset _ hx))
      · exact hf.2.1
    | other => exact ⟨hf.1, by simp, hf.2.2⟩
    | nsOpen n => exact hf
    | secOpen => exact hf
    | close =>
      dsimp only
      cases hst : s.stack <;> cases hcr : s.cur <;>
        simpa only [Good, PState.flush, hst, hcr] using hf
    | opens os => exact hf
  | none =>
    dsimp only
    split
    · refine ⟨h.1, ?_, h.2.2⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hi
      · exact h.2.1 x hx
    · cases hcur : s.cur with
      | none => exact ⟨by simp [hcur], by simp, h.2.2⟩
      | some d =>
        refine ⟨?_, by simp, h.2.2⟩
        intro e he i hii
        simp only [Option.mem_def, Option.some.injEq] at he
        subst e
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hii
        rcases hii with rfl | ⟨x, hx, rfl⟩ | hii
        · exact hi
        · exact h.2.1 x hx
        · exact h.1 d (by simp [hcur]) i hii

 theorem fold {P : Nat → Prop} (path : List String) : ∀ (xs : List (Nat × Nat × Bytes)) (s : PState),
    Good P s → (∀ x ∈ xs, P x.2.1) → Good P (xs.foldl (PState.step path) s)
  | [], _, h, _ => h
  | x :: xs, s, h, hx => by
    simp only [List.foldl_cons]
    exact fold path xs _ (step h path x (hx x (by simp))) (fun y hy => hx y (by simp [hy]))

theorem fileDecls {P : Nat → Prop} (path : List String) (ls : List (Nat × Bytes))
    (h : ∀ x ∈ ls, P x.1) : ∀ d ∈ Search.fileDecls path ls, ∀ i ∈ d.ids, P i := by
  have hz : Good P ({} : PState) := by simp [Good]
  have hg := fold path ((List.range ls.length).zip ls |>.map fun (i, id, t) => (i + 1, id, t)) {} hz
    (fun x hx => by
      obtain ⟨⟨n, id, text⟩, hp, rfl⟩ := List.mem_map.1 hx
      exact h (id, text) ((List.of_mem_zip hp).2))
  intro d hd i hi
  exact (flush hg).2.2 d (List.mem_reverse.1 hd) i hi

#print axioms fileDecls
end Mochi.Search.DeclSupport
