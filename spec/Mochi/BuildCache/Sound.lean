import Std

/-! A hit refines execution. The authority commits a manifest digest only after
a trusted build. Both byte layers may be missing, truncated or corrupt. -/
namespace Mochi.BuildCache.Sound

variable {K A D : Type}

structure State (K A D : Type) where
  index : K → Option D
  localBytes : D → Option A
  sharedBytes : D → Option A

def checked (digest : A → D) [DecidableEq D] (d : D) (bytes : Option A) : Option A :=
  bytes.filter fun a => decide (digest a = d)

def fetch (digest : A → D) [DecidableEq D] (s : State K A D) (k : K) : Option A := do
  let d ← s.index k
  checked digest d (s.localBytes d) <|> checked digest d (s.sharedBytes d)

/-- A commit may evict entries. Pin changes, failed transfers and local copies
only preserve or restrict the index. All byte changes are unconstrained. -/
inductive Step (produce : K → A → Prop) (digest : A → D) (s t : State K A D) : Prop
  | commit (key : K) (a : A) (built : produce key a)
      (write : ∀ k d, t.index k = some d →
        s.index k = some d ∨ (k = key ∧ d = digest a))
  | restrict (keep : ∀ k d, t.index k = some d → s.index k = some d)

inductive Reach (produce : K → A → Prop) (digest : A → D) : State K A D → Prop
  | empty {s} (h : ∀ k, s.index k = none) : Reach produce digest s
  | next {s t} : Reach produce digest s → Step produce digest s t → Reach produce digest t

theorem provenance {produce : K → A → Prop} {digest : A → D} {s : State K A D}
    (r : Reach produce digest s) :
    ∀ k d, s.index k = some d → ∃ a, produce k a ∧ d = digest a := by
  induction r with
  | empty h => intro k d e; simp [h] at e
  | next _ step ih =>
    intro k d e
    cases step with
    | restrict keep => exact ih k d (keep k d e)
    | commit key a built write =>
      rcases write k d e with old | ⟨rfl, rfl⟩
      · exact ih k d old
      · exact ⟨a, built, rfl⟩

private theorem verified [DecidableEq D] {digest : A → D} {bytes : Option A} {d : D} {a : A}
    (hit : checked digest d bytes = some a) : digest a = d := by
  simp [checked] at hit
  exact hit.2

theorem key_sound [DecidableEq D] {produce : K → A → Prop} {digest : A → D}
    (build : K → A) (trusted : ∀ k b, produce k b → b = build k)
    (integrity : ∀ a b, digest a = digest b → a = b)
    {s : State K A D} (r : Reach produce digest s) :
    ∀ k a, fetch digest s k = some a → a = build k := by
  intro k a hit
  unfold fetch at hit
  cases e : s.index k with
  | none => simp [e] at hit
  | some d =>
    obtain ⟨b, hb, hd⟩ := provenance r k d e
    suffices ha : digest a = d from (integrity a b (ha.trans hd)).trans (trusted k b hb)
    cases c : checked digest d (s.localBytes d) with
    | none =>
      simp [e, c] at hit
      exact verified hit
    | some x =>
      simp [e, c] at hit
      exact hit ▸ verified c
end Mochi.BuildCache.Sound
