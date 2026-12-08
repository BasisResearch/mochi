import Mochi.Fields.Main
import Mochi.Store.Snapshot

/-!
# Fields as a Mochi file kind, and its place in the store

`fieldsKind` is the Level A kind (`Mochi.Spec.Kind`) of `docs/design.md` §2b
for typed field documents: `lean-toolchain` and `lake-manifest.json`
(`Mochi/Fields/Lake.lean`). Its laws are the theorems of `Fields/Main.lean`:
`render_perm` (F1, order independence) and `conserve` (F2), with `Clean` "no
field conflicts" (`Fields.clean_iff_no_conflict`).

`fieldsMerge` is F8: the view of a concatenation is the union of the views. So
the kind drops into the Level D snapshot store exactly as lines do, and
`head_eq_content`, `snap_eq_past` and the landing flags come for free
(`fields_head`).

At the landing level (`Spec/Landing.lean`), `Conflicted` at a typed path is
then "some field conflicts", and `land_disjoint_clean` is the task's first
behaviour: two changes that touch different fields land clean in either order.

Brute-force evidence: `tools/fields_check.py`.
-/

namespace Mochi.Store

open Mochi.Fields

/-- Fields as a Level A kind. -/
def fieldsKind : Kind where
  Op := Fields.Op
  View := Fields.View
  render := Fields.render
  render_perm := Fields.render_perm
  Reflected := Fields.View.Reflected
  conserve := Fields.conserve
  Clean := Fields.View.Clean

/-- F8: views merge by union, so snapshots refine the content. -/
def fieldsMerge : Merge fieldsKind where
  join g₁ g₂ := fun o => g₁ o ∨ g₂ o
  empty := Fields.render []
  render_nil := rfl
  render_append _ _ := funext fun _ => propext List.mem_append

/-- A path holding a typed field document. -/
def fieldsRegistry : Registry := ⟨fun _ => fieldsKind⟩

/-- For fields: `main`'s snapshot is the content, and it denotes `d` exactly
when the serial specification of the landed ops does. -/
theorem fields_head {g : Gate fieldsRegistry} {s : SnapStore fieldsRegistry}
    (h : SRun (fun _ => fieldsMerge) g
      (init (R := fieldsRegistry) fun _ => fieldsMerge) s) (p : Path) :
    s.head p = s.repo.content p ∧
      (Fields.Hist (opsAt s.repo.landed p) →
        ∀ d, (s.head p).Denotes d ↔ Fields.SpecDenotes (opsAt s.repo.landed p) d) := by
  have he := head_eq_content _ h p
  refine ⟨he, fun hh d => ?_⟩
  rw [he]
  exact fields_iff_spec hh d

/-- A typed document is conflicted exactly when one of its fields is. -/
theorem clean_iff_conflict (ops : List Fields.Op) :
    ¬ fieldsKind.Clean (fieldsKind.render ops) ↔ ∃ k, (Fields.render ops).Conflict k := by
  show ¬ Fields.View.Clean (Fields.render ops) ↔ _
  rw [Fields.clean_iff_no_conflict]
  constructor
  · intro h
    exact Classical.byContradiction fun hk => h fun k hc => hk ⟨k, hc⟩
  · rintro ⟨k, hc⟩ h
    exact h k hc

/-- A typed path is conflicted exactly when one of its fields is. -/
theorem conflicted_iff {S : List (Change fieldsRegistry)} {p : Path} :
    ¬ (fieldsRegistry.kindOf p).Clean (view S p) ↔
      ∃ k, (Fields.render (opsAt S p)).Conflict k :=
  clean_iff_conflict (opsAt S p)

/-- **The first behaviour**: two changes that write different fields never
conflict with one another, in either landing order. Two agents bumping
different dependencies merge cleanly. -/
theorem land_disjoint_clean {c₁ c₂ : Change fieldsRegistry} {p : Path} {d₁ d₂ : Doc}
    (hk : ∀ o₁ ∈ c₁.opsAt p, ∀ o₂ ∈ c₂.opsAt p, o₁.key ≠ o₂.key)
    (h₁ : (view [c₁] p).Denotes d₁) (h₂ : (view [c₂] p).Denotes d₂) :
    (view [c₁, c₂] p).Denotes (fun k => (d₁ k).or (d₂ k)) ∧
      (view [c₂, c₁] p).Denotes (fun k => (d₁ k).or (d₂ k)) := by
  have e₁ : view [c₁] p = Fields.render (c₁.opsAt p) := view_single c₁ p
  have e₂ : view [c₂] p = Fields.render (c₂.opsAt p) := view_single c₂ p
  have o₁₂ : opsAt [c₁, c₂] p = c₁.opsAt p ++ c₂.opsAt p := by simp [opsAt]
  have o₂₁ : opsAt [c₂, c₁] p = c₂.opsAt p ++ c₁.opsAt p := by simp [opsAt]
  have e₁₂ : view [c₁, c₂] p = Fields.render (c₁.opsAt p ++ c₂.opsAt p) := by
    show Fields.render (opsAt [c₁, c₂] p) = _
    rw [o₁₂]
  have e₂₁ : view [c₂, c₁] p = Fields.render (c₂.opsAt p ++ c₁.opsAt p) := by
    show Fields.render (opsAt [c₂, c₁] p) = _
    rw [o₂₁]
  rw [e₁] at h₁
  rw [e₂] at h₂
  refine ⟨e₁₂ ▸ disjoint_clean hk h₁ h₂, e₂₁ ▸ ?_⟩
  have hswap : (fun k => (d₂ k).or (d₁ k)) = (fun k => (d₁ k).or (d₂ k)) := by
    funext k
    cases hd₁ : d₁ k with
    | none => simp
    | some v₁ =>
      cases hd₂ : d₂ k with
      | none => simp
      | some v₂ =>
        -- both sides have the key, so some op of each writes it
        obtain ⟨o₁, ⟨⟨ho₁, hk₁⟩, -⟩, -⟩ := (h₁.2 k v₁).1 hd₁
        obtain ⟨o₂, ⟨⟨ho₂, hk₂⟩, -⟩, -⟩ := (h₂.2 k v₂).1 hd₂
        exact absurd (hk₁.trans hk₂.symm) (hk o₁ ho₁ o₂ ho₂)
  rw [← hswap]
  exact disjoint_clean (fun o₂ h₂' o₁ h₁' => Ne.symm (hk o₁ h₁' o₂ h₂')) h₂ h₁

end Mochi.Store
