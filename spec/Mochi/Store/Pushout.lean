import Mochi.Store.LinesKind

/-!
# Level D, part 2: merge is a pushout of graggles (Mimram–Di Giusto)

The category: objects are graggles over named vertices and edges; a morphism
`G → H` is an inclusion of vertices, edges and delete records, so dead flags
are preserved monotonically (`Hom.dead`). Morphisms are proofs, so the
category is thin: every square commutes and a mediating morphism, when it
exists, is unique. The universal property therefore says: the union receives
both graggles, and maps into anything that receives both (`union_isPushout`),
and it is the only object that does (`isPushout_unique`).

For op sets, render turns union into pushout (`render_append`), and the
shared base `ops₁ ∩ ops₂` into the pullback (`render_inter`, ids unique). So
the graggle of two sub-histories merged is the pushout of their graggles over
the graggle of their common base (`graggle_merge_isPushout`). Downward
closure of the sub-histories is not needed for this; it is needed only for
the sub-histories to be histories themselves.

Brute-force evidence: `tools/store_check.py` (part 2).
-/

namespace Mochi.Store

open Mochi.Lines

/-- A morphism of graggles: inclusion of vertices, edges and delete records. -/
structure Hom (G H : Graggle) : Prop where
  vertex : ∀ x, G.vertex x → H.vertex x
  edge : ∀ e, G.edge e → H.edge e
  deleter : ∀ x q, G.deleter x q → H.deleter x q

theorem Hom.id (G : Graggle) : Hom G G :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩

theorem Hom.comp {G H K : Graggle} (f : Hom G H) (g : Hom H K) : Hom G K :=
  ⟨fun x h => g.vertex x (f.vertex x h), fun e h => g.edge e (f.edge e h),
    fun x q h => g.deleter x q (f.deleter x q h)⟩

/-- Morphisms preserve dead flags (monotonically: a dead edge stays dead). -/
theorem Hom.dead {G H : Graggle} (f : Hom G H) {e : Edge} (h : G.dead e) : H.dead e := by
  unfold Graggle.dead at h ⊢
  cases hd : e.dst with
  | atom x =>
    rw [hd] at h
    obtain ⟨q, hq, hp⟩ := h
    exact ⟨q, f.deleter x q hq, hp⟩
  | start => rw [hd] at h; exact h
  | stop => rw [hd] at h; exact h

theorem Graggle.ext {G H : Graggle} (hv : ∀ x, G.vertex x ↔ H.vertex x)
    (he : ∀ e, G.edge e ↔ H.edge e) (hd : ∀ x q, G.deleter x q ↔ H.deleter x q) : G = H := by
  cases G; cases H
  simp only [Graggle.mk.injEq]
  exact ⟨funext fun x => propext (hv x), funext fun e => propext (he e),
    funext fun x => funext fun q => propext (hd x q)⟩

/-- Thin and skeletal: isomorphic graggles are equal. -/
theorem Hom.antisymm {G H : Graggle} (f : Hom G H) (g : Hom H G) : G = H :=
  Graggle.ext (fun x => ⟨f.vertex x, g.vertex x⟩) (fun e => ⟨f.edge e, g.edge e⟩)
    (fun x q => ⟨f.deleter x q, g.deleter x q⟩)

def union (G H : Graggle) : Graggle where
  vertex x := G.vertex x ∨ H.vertex x
  edge e := G.edge e ∨ H.edge e
  deleter x q := G.deleter x q ∨ H.deleter x q

def inter (G H : Graggle) : Graggle where
  vertex x := G.vertex x ∧ H.vertex x
  edge e := G.edge e ∧ H.edge e
  deleter x q := G.deleter x q ∧ H.deleter x q

/-- `P` is a pushout of `G₁ ← G₀ → G₂`. -/
def IsPushout (G₀ G₁ G₂ P : Graggle) : Prop :=
  Hom G₀ G₁ ∧ Hom G₀ G₂ ∧ Hom G₁ P ∧ Hom G₂ P ∧
    ∀ K, Hom G₁ K → Hom G₂ K → Hom P K

/-- `P` is a pullback of `G₁ → G ← G₂`. -/
def IsPullback (G₁ G₂ G P : Graggle) : Prop :=
  Hom G₁ G ∧ Hom G₂ G ∧ Hom P G₁ ∧ Hom P G₂ ∧
    ∀ K, Hom K G₁ → Hom K G₂ → Hom K P

/-- Mimram–Di Giusto: the union is the pushout (merge is total). -/
theorem union_isPushout {G₀ G₁ G₂ : Graggle} (f₁ : Hom G₀ G₁) (f₂ : Hom G₀ G₂) :
    IsPushout G₀ G₁ G₂ (union G₁ G₂) := by
  refine ⟨f₁, f₂, ⟨fun _ => .inl, fun _ => .inl, fun _ _ => .inl⟩,
    ⟨fun _ => .inr, fun _ => .inr, fun _ _ => .inr⟩, fun K g₁ g₂ => ⟨?_, ?_, ?_⟩⟩
  · exact fun x h => h.elim (g₁.vertex x) (g₂.vertex x)
  · exact fun e h => h.elim (g₁.edge e) (g₂.edge e)
  · exact fun x q h => h.elim (g₁.deleter x q) (g₂.deleter x q)

/-- ... and the only one. -/
theorem isPushout_unique {G₀ G₁ G₂ P : Graggle} (h : IsPushout G₀ G₁ G₂ P) :
    P = union G₁ G₂ := by
  obtain ⟨f₁, f₂, g₁, g₂, hu⟩ := h
  obtain ⟨-, -, u₁, u₂, hu'⟩ := union_isPushout f₁ f₂
  exact Hom.antisymm (hu _ u₁ u₂) (hu' _ g₁ g₂)

theorem inter_isPullback {G₁ G₂ G : Graggle} (f₁ : Hom G₁ G) (f₂ : Hom G₂ G) :
    IsPullback G₁ G₂ G (inter G₁ G₂) :=
  ⟨f₁, f₂, ⟨fun _ h => h.1, fun _ h => h.1, fun _ _ h => h.1⟩,
    ⟨fun _ h => h.2, fun _ h => h.2, fun _ _ h => h.2⟩,
    fun _ k₁ k₂ => ⟨fun x h => ⟨k₁.vertex x h, k₂.vertex x h⟩, fun e h => ⟨k₁.edge e h, k₂.edge e h⟩,
      fun x q h => ⟨k₁.deleter x q h, k₂.deleter x q h⟩⟩⟩

theorem render_append (ops₁ ops₂ : List Op) :
    render (ops₁ ++ ops₂) = union (render ops₁) (render ops₂) := by
  apply Graggle.ext
  · intro x
    show x ∈ inserted (ops₁ ++ ops₂) ↔ x ∈ inserted ops₁ ∨ x ∈ inserted ops₂
    rw [inserted, List.filterMap_append, List.mem_append]; rfl
  · intro e
    show e ∈ edges (ops₁ ++ ops₂) ↔ e ∈ edges ops₁ ∨ e ∈ edges ops₂
    rw [edges, List.flatMap_append, List.mem_append]; rfl
  · intro x q
    show q ∈ ops₁ ++ ops₂ ∧ _ ↔ (q ∈ ops₁ ∧ _) ∨ (q ∈ ops₂ ∧ _)
    rw [List.mem_append, or_and_right]

theorem render_mono {ops₁ ops₂ : List Op} (h : ∀ o ∈ ops₁, o ∈ ops₂) :
    Hom (render ops₁) (render ops₂) := by
  refine ⟨fun x hx => ?_, fun e he => ?_, fun x q hq => ⟨h q hq.1, hq.2⟩⟩
  · obtain ⟨o, ho, hid, u, v, hr⟩ := Proof.mem_inserted.1 hx
    exact Proof.mem_inserted.2 ⟨o, h o ho, hid, u, v, hr⟩
  · obtain ⟨hc, he⟩ := mem_edges.1 he
    exact mem_edges.2 ⟨h _ hc, he⟩

/-- In a list with unique keys, the key determines the element. -/
theorem eq_of_key_eq {α β} {f : α → β} {ops : List α} (hnd : (ops.map f).Nodup) :
    ∀ {a b : α}, a ∈ ops → b ∈ ops → f a = f b → a = b := by
  induction ops with
  | nil => intro a _ ha; cases ha
  | cons o l ih =>
    intro a b ha hb hab
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · exact ha'.trans hb'.symm
    · have : f b ∈ l.map f := List.mem_map_of_mem hb'
      exact absurd (ha' ▸ hab ▸ this) hnd.1
    · have : f a ∈ l.map f := List.mem_map_of_mem ha'
      exact absurd (hb' ▸ hab ▸ this) hnd.1
    · exact ih hnd.2 ha' hb' hab

/-- With unique ids, the graggle of the common base is the meet. -/
theorem render_inter {ops ops₁ ops₂ : List Op} (hnd : (ops.map (·.id)).Nodup)
    (h₁ : ∀ o ∈ ops₁, o ∈ ops) (h₂ : ∀ o ∈ ops₂, o ∈ ops) :
    render (ops₁.filter (· ∈ ops₂)) = inter (render ops₁) (render ops₂) := by
  have hm : ∀ o, o ∈ ops₁.filter (· ∈ ops₂) ↔ o ∈ ops₁ ∧ o ∈ ops₂ := fun o => by
    rw [List.mem_filter, decide_eq_true_iff]
  apply Graggle.ext
  · intro x
    show x ∈ inserted _ ↔ x ∈ inserted ops₁ ∧ x ∈ inserted ops₂
    simp only [Proof.mem_inserted, hm]
    constructor
    · rintro ⟨o, ⟨h₁', h₂'⟩, hid, hr⟩; exact ⟨⟨o, h₁', hid, hr⟩, o, h₂', hid, hr⟩
    · rintro ⟨⟨o, ho₁, hid, hr⟩, o', ho₂, hid', -⟩
      have : o = o' := eq_of_key_eq hnd (h₁ o ho₁) (h₂ o' ho₂) (hid.trans hid'.symm)
      exact ⟨o, ⟨ho₁, this ▸ ho₂⟩, hid, hr⟩
  · intro e
    show e ∈ edges _ ↔ e ∈ edges ops₁ ∧ e ∈ edges ops₂
    simp only [mem_edges, hm]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c⟩, b, c⟩
    · rintro ⟨⟨a, c⟩, b, -⟩; exact ⟨⟨a, b⟩, c⟩
  · intro x q
    show q ∈ _ ∧ _ ↔ (q ∈ ops₁ ∧ _) ∧ (q ∈ ops₂ ∧ _)
    rw [hm]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c⟩, b, c⟩
    · rintro ⟨⟨a, c⟩, b, -⟩; exact ⟨⟨a, b⟩, c⟩

/-- The graggle of merged sub-histories is the pushout of their graggles over
the graggle of their common base, which is itself the pullback. -/
theorem graggle_merge_isPushout {ops ops₁ ops₂ : List Op} (h : Hist ops)
    (h₁ : ∀ o ∈ ops₁, o ∈ ops) (h₂ : ∀ o ∈ ops₂, o ∈ ops) :
    IsPushout (render (ops₁.filter (· ∈ ops₂))) (render ops₁) (render ops₂)
        (render (ops₁ ++ ops₂)) ∧
    IsPullback (render ops₁) (render ops₂) (render (ops₁ ++ ops₂))
        (render (ops₁.filter (· ∈ ops₂))) := by
  have hb₁ : ∀ o ∈ ops₁.filter (· ∈ ops₂), o ∈ ops₁ := fun o ho => (List.mem_filter.1 ho).1
  have hb₂ : ∀ o ∈ ops₁.filter (· ∈ ops₂), o ∈ ops₂ := fun o ho =>
    of_decide_eq_true (List.mem_filter.1 ho).2
  have hu₁ : ∀ o ∈ ops₁, o ∈ ops₁ ++ ops₂ := fun o ho => List.mem_append_left _ ho
  have hu₂ : ∀ o ∈ ops₂, o ∈ ops₁ ++ ops₂ := fun o ho => List.mem_append_right _ ho
  refine ⟨?_, ?_⟩
  · rw [render_append]
    exact union_isPushout (render_mono hb₁) (render_mono hb₂)
  · rw [render_inter (Proof.hist_basic h).1 h₁ h₂]
    exact inter_isPullback (render_mono hu₁) (render_mono hu₂)

end Mochi.Store
