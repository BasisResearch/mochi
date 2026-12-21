import Mochi.Impl.Agent.Cli

namespace Mochi.Impl.Agent.ModeBasis
open Mochi.Impl.Cli Mochi.Impl.Fast

private theorem raw_lookup (paths : List (Tree.Inode × List String))
    (kind : List String → Tree.Kind) (raw : List ModeOp) (op : ModeOp)
    (mem : op ∈ raw) :
    (raw.filterMap fun x => (paths.lookup x.1).map fun p =>
      (x.1, kind p)).lookup op.1 = (paths.lookup op.1).map kind := by
  induction raw with
  | nil => simp at mem
  | cons x xs ih =>
    rw [List.filterMap_cons]
    by_cases h : op.1 = x.1
    · rw [← h]
      cases hp : paths.lookup op.1 with
      | some p => simp
      | none =>
        clear ih mem
        induction xs with
        | nil => rfl
        | cons y ys hy =>
          by_cases e : op.1 = y.1
          · simp only [Option.map_none, List.filterMap_cons, ← e, hp] at hy ⊢; exact hy
          · cases hq : paths.lookup y.1 <;>
              simp only [Option.map_none, Option.map_some, List.filterMap_cons, hq,
                List.lookup_cons, beq_eq_false_iff_ne.mpr e] at hy ⊢ <;> exact hy
    · have hne : op ≠ x := fun he => h (congrArg Prod.fst he)
      have tail := ih ((List.mem_cons.mp mem).resolve_left hne)
      cases hp : paths.lookup x.1 <;>
        simp only [Option.map_none, Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.mpr h, tail]

/-- Both lookups use the first matching entry, even with duplicates. -/
theorem modePrior_lookup (tops : List Tree.Op) (ms : List (List String × Tree.Kind))
    (raw : List ModeOp) (op : ModeOp) (mem : op ∈ raw) (hdr : modeHeader ∈ ms) :
    (modePrior tops (some ms) raw).lookup op.1 =
      ((liveFiles tops (lenientTree tops)).lookup op.1).map
        (fun p => (ms.lookup (".mochi" :: "modes" :: p)).getD .file) := by
  have ne : raw ≠ [] := by rintro rfl; simp at mem
  simp only [modePrior, List.isEmpty_iff, ne, List.contains_iff_mem.mpr hdr,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, firstMap_get]
  exact raw_lookup _ _ raw op mem

theorem modePrior_path (tops : List Tree.Op) (ms : List (List String × Tree.Kind))
    (raw : List ModeOp) (op : ModeOp) (mem : op ∈ raw) (hdr : modeHeader ∈ ms)
    (p : List String) (path : (liveFiles tops (lenientTree tops)).lookup op.1 = some p) :
    (modePrior tops (some ms) raw).lookup op.1 =
      some ((ms.lookup (".mochi" :: "modes" :: p)).getD .file) := by
  rw [modePrior_lookup tops ms raw op mem hdr, path]
  rfl

theorem modePrior_none (tops : List Tree.Op) (raw : List ModeOp) :
    modePrior tops none raw = [] := by simp [modePrior]


theorem modePrior_legacy (tops : List Tree.Op) (raw : List ModeOp)
    (ms : List (List String × Tree.Kind)) (old : modeHeader ∉ ms) :
    modePrior tops (some ms) raw = [] := by
  simp [modePrior, old]

/-- The suffix appended to the walk. Its header also marks an empty baseline. -/
def metadata (prior : List (List String × Tree.Kind)) :=
  modeHeader :: prior.map fun x => (".mochi" :: "modes" :: x.1, x.2)

/-- Decode the checkout's sparse mode lines in the same reserved namespace
used by the lookup proof. Paths have already been split from the first token. -/
def fromLines (lines : List (String × String)) : List (List String × Tree.Kind) :=
  lines.filterMap fun (k,p) =>
    if k == "exe" then some (p.splitOn "/", Tree.Kind.exe)
    else if k == "link" then some (p.splitOn "/", Tree.Kind.link)
    else none

theorem metadata_lookup (prior : List (List String × Tree.Kind)) (p : List String)
    (ordinary : ".mochi" ∉ p) : (metadata prior).lookup p = none := by
  have ne (q : List String) : p ≠ ".mochi" :: q := by
    rintro rfl
    simp at ordinary
  unfold metadata modeHeader
  simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr (ne ["modes"])]
  induction prior with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.lookup_cons,
      beq_eq_false_iff_ne.mpr (ne ("modes" :: x.1)), ih]

theorem walk_lookup (walk prior : List (List String × Tree.Kind)) (p : List String)
    (ordinary : ".mochi" ∉ p) :
    (walk ++ metadata prior).lookup p = walk.lookup p := by
  rw [List.lookup_append, metadata_lookup prior p ordinary]
  cases walk.lookup p <;> rfl

/-- The reserved suffix cannot change a single raw proposal. -/
theorem modeOpsForInput_metadata (tops : List Tree.Op)
    (walk prior : List (List String × Tree.Kind)) :
    modeOpsForInput tops (some (walk ++ metadata prior)) =
    modeOpsForInput tops (some walk) := by
  simp only [modeOpsForInput, modeOpsFor]
  generalize liveFiles tops (lenientTree tops) = files
  induction files with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨f,p⟩
    by_cases h : ".mochi" ∈ p
    · simpa only [List.filter_cons, List.contains_iff_mem.mpr h, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] using ih
    · have no : p.contains ".mochi" = false := by simp [h]
      simp only [List.filter_cons, no, Bool.not_false, ↓reduceIte,
        List.filterMap_cons, walk_lookup walk prior p h, ih]

theorem landedModes_metadata (dir : String) (inp : Input)
    (walk prior : List (List String × Tree.Kind)) :
    landedModes dir {inp with modes := some (walk ++ metadata prior)} =
    landedModes dir {inp with modes := some walk} := by
  induction prior with
  | nil => simp [landedModes, metadata, modeHeader]
  | cons x xs ih =>
    simpa [landedModes, metadata, modeHeader] using ih

#print axioms raw_lookup
#print axioms modePrior_lookup
#print axioms modePrior_path
#print axioms modePrior_none
#print axioms modePrior_legacy
#print axioms metadata_lookup
#print axioms walk_lookup
#print axioms modeOpsForInput_metadata
#print axioms landedModes_metadata

/-- Only the empty path shares the header's key. -/
theorem metadata_prior (prior : List (List String × Tree.Kind))
    (p : List String) (nonempty : p ≠ []) :
    (metadata prior).lookup (".mochi" :: "modes" :: p) = prior.lookup p := by
  have ne : (".mochi" :: "modes" :: p) ≠ [".mochi", "modes"] := by simp [nonempty]
  unfold metadata modeHeader
  simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
  induction prior with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q,k⟩
    by_cases h : p = q
    · simp [h]
    · have ne' : (".mochi" :: "modes" :: p) ≠ ".mochi" :: "modes" :: q := by simp [h]
      simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr ne',
        beq_eq_false_iff_ne.mpr h, ih]

theorem modePrior_report (tops : List Tree.Op) (walk prior : List (List String × Tree.Kind))
    (raw : List ModeOp) (op : ModeOp) (mem : op ∈ raw)
    (p : List String) (path : (liveFiles tops (lenientTree tops)).lookup op.1 = some p)
    (nonempty : p ≠ []) (clean : walk.lookup (".mochi" :: "modes" :: p) = none) :
    (modePrior tops (some (walk ++ metadata prior)) raw).lookup op.1 =
      some ((prior.lookup p).getD .file) := by
  have hdr : modeHeader ∈ walk ++ metadata prior := by simp [metadata]
  rw [modePrior_path tops _ raw op mem hdr p path, List.lookup_append, clean,
      metadata_prior prior p nonempty]
  rfl

#print axioms metadata_prior
#print axioms modePrior_report

end Mochi.Impl.Agent.ModeBasis
