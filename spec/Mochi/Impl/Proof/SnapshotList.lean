import Mochi.Impl.Repo

/-!
# List facts used by the snapshot proof
-/

namespace Mochi.Impl.SnapList

theorem nodup_map_inj {α β} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: l, h, x, y, hx, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with h1 | h1 <;> rcases List.mem_cons.1 hy with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (List.mem_map.2 ⟨y, h2, hxy.symm⟩) h.1
    · subst h2; exact absurd (List.mem_map.2 ⟨x, h1, hxy⟩) h.1
    · exact nodup_map_inj h.2 h1 h2 hxy

theorem nodup_map_of_inj {α β} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hi => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj h.2 fun x hx y hy => hi x (.tail _ hx) y (.tail _ hy)⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact h.1 (hi b (.tail _ hb) a (.head _) he ▸ hb)

theorem nodup_of_map {α β} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun hm => h.1 (List.mem_map_of_mem hm), nodup_of_map h.2⟩

theorem nodup_filter {α} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.2 ⟨fun hm => h.1 (List.mem_filter.1 hm).1, nodup_filter p h.2⟩
    · exact nodup_filter p h.2

theorem nodup_append' {α} {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.2 ⟨h₁, h₂, fun a ha _ hb hab => hd a ha (hab ▸ hb)⟩

theorem lookup_of_mem {α β} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ {k : α} {b : β},
    (k, b) ∈ l → l.lookup k = some b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (k', b') :: l, hn, k, b, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.lookup_cons]
    rcases List.mem_cons.1 h with he | h
    · cases he; simp
    · have : k ≠ k' := fun e => hn.1 (List.mem_map.2 ⟨(k, b), h, e⟩)
      rw [show (k == k') = false from beq_eq_false_iff_ne.2 this]
      exact lookup_of_mem hn.2 h

theorem mem_of_lookup {α β} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {k : α} {b : β}, l.lookup k = some b → (k, b) ∈ l
  | [], _, _, h => by simp at h
  | (k', b') :: l, k, b, h => by
    rw [List.lookup_cons] at h
    by_cases e : k = k'
    · subst e; simp at h; subst h; exact .head _
    · rw [show (k == k') = false from beq_eq_false_iff_ne.2 e] at h
      exact .tail _ (mem_of_lookup h)

theorem lookup_none {α β} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {k : α}, (∀ p ∈ l, p.1 ≠ k) → l.lookup k = none
  | [], _, _ => rfl
  | (k', b') :: l, k, h => by
    rw [List.lookup_cons]
    have : k ≠ k' := fun e => h _ (.head _) e.symm
    rw [show (k == k') = false from beq_eq_false_iff_ne.2 this]
    exact lookup_none fun p hp => h p (.tail _ hp)

theorem lookup_append_left {α β} [BEq α] {l₁ l₂ : List (α × β)} {k : α} {b : β} (h : l₁.lookup k = some b) :
    (l₁ ++ l₂).lookup k = some b := by
  rw [List.lookup_append, h]; rfl

theorem lookup_append_right {α β} [BEq α] [LawfulBEq α] {l₁ l₂ : List (α × β)} {k : α} (h : ∀ p ∈ l₁, p.1 ≠ k) :
    (l₁ ++ l₂).lookup k = l₂.lookup k := by
  rw [List.lookup_append, lookup_none h]; rfl

theorem mapM_some_mem {α β} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
    ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: l, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some ys' =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨y, ha⟩
        · exact mapM_some_mem hl x hx

theorem mapM_congr {α β} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (.head _), mapM_congr fun x hx => h x (.tail _ hx)]

theorem mapM_pair {α β} {g : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM g = some ys →
    ∃ zs, l.mapM (fun x => (g x).map (x, ·)) = some zs ∧ zs.map (·.2) = ys ∧ zs.map (·.1) = l
  | [], ys, h => by simp at h; subst h; exact ⟨[], rfl, rfl, rfl⟩
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => simp [ha] at h
    | some y =>
      cases hl : l.mapM g with
      | none => simp [ha, hl] at h
      | some ys' =>
        simp [ha, hl] at h
        obtain ⟨zs, hz, h2, h1⟩ := mapM_pair hl
        refine ⟨(a, y) :: zs, ?_, ?_, ?_⟩
        · rw [List.mapM_cons, ha, hz]; rfl
        · simp [h2, ← h]
        · simp [h1]

end Mochi.Impl.SnapList
