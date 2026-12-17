import Std

/-! The refresh-only filesystem controller. The byte planner and its actions are
unchanged. Paths are components (not textual prefixes); an obstructing entry is
renamed, with its entire subtree and modes, to fresh recovery before replacement.
IO implements the observations/rename; these are its existing syscall contracts. -/
namespace Mochi.Impl.Agent.RefreshStructure

abbrev Path := List String

/-- Only ordinary paths strictly inside the refresh workspace. -/
def relative (root p : String) : Option Path :=
  let rs := root.splitOn "/"
  let ps := p.splitOn "/"
  let rel := ps.drop rs.length
  if rs.isPrefixOf ps && !rel.isEmpty &&
      rel.all (fun s => !s.isEmpty && s != "." && s != ".." && s != ".mochi") then
    some rel else none

theorem relative_safe (root p : String) (rel : Path) (h : relative root p = some rel) :
    (root.splitOn "/").IsPrefix (p.splitOn "/") ∧ rel ≠ [] ∧
      ∀ s ∈ rel, s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ s ≠ ".mochi" := by
  unfold relative at h
  dsimp only at h
  split at h
  next hs =>
    cases h
    simpa [and_assoc] using hs
  next => contradiction

inductive Kind where
  | directory | leaf
  deriving DecidableEq

def mustMove (wantDirectory : Bool) (kind : Option Kind) : Bool :=
  match kind with
  | none => false
  | some .directory => !wantDirectory
  | some .leaf => wantDirectory

theorem file_to_directory : mustMove true (some .leaf) = true := rfl
theorem directory_to_file : mustMove false (some .directory) = true := rfl
theorem compatible_directory : mustMove true (some .directory) = false := rfl
theorem compatible_file : mustMove false (some .leaf) = false := rfl
theorem absent (want : Bool) : mustMove want none = false := rfl

/-- A late removal must not erase an earlier new directory or written file.
The planner emits writes before obsolete removals; this is exactly the case
where its flat-file model needs a hierarchical filesystem interpretation. -/
def obsoleteRemoval (produced : List Path) (p : Path) : Bool :=
  produced.any fun q => p.isPrefixOf q

theorem obsoleteRemoval_iff (produced : List Path) (p : Path) :
    obsoleteRemoval produced p = true ↔ ∃ q ∈ produced, p.IsPrefix q := by
  simp [obsoleteRemoval]

theorem protect_produced (produced : List Path) (p q : Path)
    (hq : q ∈ produced) (hp : p.IsPrefix q) : obsoleteRemoval produced p = true :=
  (obsoleteRemoval_iff _ _).mpr ⟨q, hq, hp⟩

theorem ordinary_removal (produced : List Path) (p : Path)
    (h : ∀ q ∈ produced, ¬p.IsPrefix q) : obsoleteRemoval produced p = false := by
  cases he : obsoleteRemoval produced p with
  | false => rfl
  | true => obtain ⟨q,hq,hp⟩ := (obsoleteRemoval_iff _ _).mp he; exact (h q hq hp).elim

/-- Prefix membership is indexed once per produced path, avoiding a scan of
all writes for every obsolete removal. -/

def prefixes : Path → List Path
  | [] => [[]]
  | a :: q => [] :: (prefixes q).map (a :: ·)

theorem mem_prefixes (p q : Path) : p ∈ prefixes q ↔ p.IsPrefix q := by
  induction q generalizing p with
  | nil => simp [prefixes]
  | cons a q ih =>
    cases p with
    | nil => simp [prefixes]
    | cons b p =>
      simp [prefixes, List.mem_map, ih]
      constructor
      · rintro ⟨hp,he⟩; exact ⟨he.symm,hp⟩
      · rintro ⟨he,hp⟩; exact ⟨hp,he.symm⟩

def remember (index : Std.HashSet Path) (p : Path) : Std.HashSet Path :=
  index.insertMany (prefixes p)

theorem remember_eq (index : Std.HashSet Path) (produced : List Path)
    (h : ∀ p, index.contains p = obsoleteRemoval produced p) (q p : Path) :
    (remember index q).contains p = obsoleteRemoval (q :: produced) p := by
  simp only [remember, Std.HashSet.contains_insertMany_list, h, obsoleteRemoval, List.any_cons]
  have he : (prefixes q).contains p = p.isPrefixOf q := by
    apply Bool.eq_iff_iff.mpr
    simp [mem_prefixes]
  rw [he, Bool.or_comm]

theorem empty_index (p : Path) :
    ({} : Std.HashSet Path).contains p = obsoleteRemoval [] p := by
  simp [obsoleteRemoval]

/-- A filesystem entry includes its kind, bytes, link target and mode in `α`.
Directories can be entries too. Subtree relocation never decodes these values. -/
abbrev Disk (α : Type) := Path → Option α

structure Result (α : Type) where
  live : Disk α
  recovery : List (Disk α)

def subtree (d : Disk α) (p : Path) : Disk α :=
  fun q => if p.IsPrefix q then d q else none

def remove (d : Disk α) (p : Path) : Disk α :=
  fun q => if p.IsPrefix q then none else d q

/-- A fresh recovery root is required by the rename syscall contract: no
existing recovery can be overwritten. All prior recoveries remain present. -/
def displace (r : Result α) (p : Path) : Result α :=
  ⟨remove r.live p, subtree r.live p :: r.recovery⟩

def Present (r : Result α) (p : Path) (v : α) : Prop :=
  r.live p = some v ∨ ∃ copy ∈ r.recovery, copy p = some v

theorem displaced_subtree (r : Result α) (p q : Path) (v : α)
    (hp : p.IsPrefix q) (hv : r.live q = some v) :
    ∃ copy ∈ (displace r p).recovery, copy q = some v := by
  exact ⟨subtree r.live p, by simp [displace], by simp [subtree, hp, hv]⟩

theorem displace_preserves (r : Result α) (p q : Path) (v : α)
    (h : Present r q v) : Present (displace r p) q v := by
  rcases h with h | ⟨copy,hc,hv⟩
  · by_cases hp : p.IsPrefix q
    · exact Or.inr (displaced_subtree r p q v hp h)
    · exact Or.inl (by simp [displace, remove, hp, h])
  · exact Or.inr ⟨copy, by simp [displace, hc], hv⟩

/-- Creating the replacement at the moved root cannot change any recovered
entry, including ignored/untracked children, executable bits and symlink targets. -/
def put (r : Result α) (p : Path) (v : α) : Result α :=
  {r with live := fun q => if q = p then some v else r.live q}

theorem replacement_keeps_subtree (r : Result α) (p q : Path) (old new : α)
    (hp : p.IsPrefix q) (hv : r.live q = some old) :
    Present (put (displace r p) p new) q old := by
  exact Or.inr (displaced_subtree r p q old hp hv)

def erase (r : Result α) (produced : List Path) (p : Path) : Result α :=
  if obsoleteRemoval produced p then r else {r with live := remove r.live p}

theorem erase_keeps_produced (r : Result α) (produced : List Path) (p q : Path)
    (hq : q ∈ produced) : (erase r produced p).live q = r.live q := by
  by_cases hp : p.IsPrefix q
  · simp [erase, protect_produced produced p q hq hp]
  · unfold erase
    split <;> simp [remove, hp]

theorem erase_keeps_recovery (r : Result α) (produced : List Path) (p : Path) :
    (erase r produced p).recovery = r.recovery := by
  unfold erase; split <;> rfl

/-- On a structurally compatible action the adapter is exactly the old action;
the authorized new behavior occurs only at an obstruction. -/
def prepare (r : Result α) (p : Path) (want : Bool) (kind : Option Kind) : Result α :=
  if mustMove want kind then displace r p else r

theorem prepare_compatible (r : Result α) (p : Path) (want : Bool) (kind : Option Kind)
    (h : mustMove want kind = false) : prepare r p want kind = r := by
  simp [prepare, h]

theorem prepare_preserves (r : Result α) (p q : Path) (v : α)
    (want : Bool) (kind : Option Kind) (h : Present r q v) :
    Present (prepare r p want kind) q v := by
  unfold prepare; split
  · exact displace_preserves r p q v h
  · exact h

/-- Original structural.py: file `structure` becomes `structure/child`.
The old root is recovered, the new child survives the planner's late rmtree. -/
theorem fixture_file_directory (r : Result α) (old new : α)
    (h : r.live ["structure"] = some old) :
    let next := erase (put (displace r ["structure"]) ["structure", "child"] new)
      [["structure"], ["structure", "child"]] ["structure"]
    next.live ["structure", "child"] = some new ∧ Present next ["structure"] old := by
  simp only
  have he : obsoleteRemoval [["structure"], ["structure", "child"]] ["structure"] = true := by
    decide
  simp only [erase, he, ↓reduceIte]
  constructor
  · simp [put]
  · exact Or.inr (displaced_subtree r ["structure"] ["structure"] old (by simp) h)

/-- Reverse fixture: the whole `structure` subtree (including arbitrary own
children and modes) is recovered before replacing it with a file. -/
theorem fixture_directory_file (r : Result α) (tail : Path) (old new : α)
    (h : r.live ("structure" :: tail) = some old) :
    let next := erase (put (displace r ["structure"]) ["structure"] new)
      [["structure"]] ["structure", "child"]
    next.live ["structure"] = some new ∧ Present next ("structure" :: tail) old := by
  simp only
  constructor
  · rw [erase_keeps_produced _ _ _ _ (by simp)]
    simp [put]
  · exact Or.inr ⟨subtree r.live ["structure"],
      by simp [erase_keeps_recovery, put, displace], by simp [subtree, h]⟩

end Mochi.Impl.Agent.RefreshStructure
