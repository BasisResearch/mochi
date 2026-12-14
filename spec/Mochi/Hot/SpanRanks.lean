import Mochi.Impl.Agent.Cli
import Mochi.Impl.Fast.SnapshotFast

/-! First-occurrence ranks for declaration span safety checks. -/
namespace Mochi.Impl.Agent.SpanRanks
open Mochi Mochi.Lines Mochi.Impl Mochi.Impl.Fast

private instance : Hashable Anchor where
  hash
    | .start => hash (0 : Nat)
    | .stop => hash (1 : Nat)
    | .atom n => hash (n + 2)

def positions (xs : List Anchor) : Std.HashMap Anchor Nat := firstMap xs.zipIdx

theorem numbered_lookup (xs : List Anchor) (a : Anchor) (n : Nat) :
    (xs.zipIdx n).lookup a = (xs.idxOf? a).map (n + ·) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.lookup_cons, List.idxOf?_cons]
    by_cases h : x = a
    · subst x; simp
    · simp only [show (x == a) = false by simp [h],
        show (a == x) = false by simp [Ne.symm h], Bool.false_eq_true, ↓reduceIte,
        ih, Option.map_map]
      congr 1
      funext k
      dsimp only [Function.comp_apply]
      omega

theorem positions_get (xs : List Anchor) (a : Anchor) :
    (positions xs)[a]? = xs.idxOf? a := by
  simp [positions, firstMap_get, numbered_lookup]

theorem idxOf?_eq (xs : List Anchor) (a : Anchor) :
    xs.idxOf? a = if xs.contains a then some (xs.idxOf a) else none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.idxOf?_cons, List.contains_cons, List.idxOf_cons]
    by_cases h : x = a
    · subst x; simp
    · simp only [show (x == a) = false by simp [h],
        show (a == x) = false by simp [Ne.symm h], Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, ih]
      split <;> simp_all

def forward (m : Std.HashMap Anchor Nat) (u v : Anchor) : Bool :=
  match m[u]?, m[v]? with
  | some i, some j => decide (i < j)
  | _, _ => false

theorem forward_eq (xs : List Anchor) (u v : Anchor) :
    forward (positions xs) u v =
      (xs.contains u && xs.contains v && decide (xs.idxOf u < xs.idxOf v)) := by
  simp only [forward, positions_get, idxOf?_eq]
  cases hu : xs.contains u <;> cases hv : xs.contains v <;> simp [hu, hv]

def fwd (ops : List Lines.Op) (st : List Nat) : Bool :=
  let full : List Anchor := .start :: (st.map .atom ++ [.stop])
  let ranks := positions full
  (Lines.edges ops).all fun e => forward ranks e.src e.dst

theorem fwd_eq (ops : List Lines.Op) (st : List Nat) : fwd ops st = fwdOK ops st := by
  simp only [fwd, fwdOK, forward_eq]

def prep (ops : List Lines.Op) : Option (List Nat) × List Nat :=
  match LinesS.placeRun ops [] with
  | some state =>
    let st := state.map (·.1)
    if fwd ops st then (some st, []) else (none, Lines.inserted ops)
  | none => (none, Lines.inserted ops)

theorem prep_eq (ops : List Lines.Op) : prep ops = spanPrep ops := by
  simp only [prep, spanPrep, fwd_eq]
  rfl

@[csimp] theorem spanPrep_eq_ranks : @spanPrep = @prep := by
  funext ops
  exact (prep_eq ops).symm

def inside (st ids : List Nat) : List Nat :=
  let s := Std.HashSet.ofList ids
  let pos := posFrom s.contains st 0
  match pos.head?, pos.getLast? with
  | some i, some j => Mochi.Impl.Fast.dedupH {} (ids ++ (st.drop i).take (j + 1 - i))
  | _, _ => ids

theorem inside_eq (st ids : List Nat) : inside st ids = spanIn st ids := by
  rw [spanIn_eq_spanInF]
  simp only [inside, spanInF, Mochi.Impl.Fast.dedupH_empty]
  rfl

def use (pr : Option (List Nat) × List Nat) (ids : List Nat) : List Nat :=
  match pr.1 with
  | some st => inside st ids
  | none => ids ++ pr.2

theorem use_eq (pr : Option (List Nat) × List Nat) (ids : List Nat) :
    use pr ids = spanUse pr ids := by
  simp only [use, spanUse, inside_eq]
  rfl

def withTable (tab : List (List String × Thunk (Option (List Nat) × List Nat)))
    (p : List String) (ids : List Nat) : List Nat :=
  match tab.find? (·.1 == p) with
  | none => ids
  | some (_, th) => use th.get ids

theorem withTable_eq (tab : List (List String × Thunk (Option (List Nat) × List Nat)))
    (p : List String) (ids : List Nat) : withTable tab p ids = spanWith tab p ids := by
  simp only [withTable, spanWith, use_eq]
  rfl

@[csimp] theorem spanWith_eq_ranks : @spanWith = @withTable := by
  funext tab p ids
  exact (withTable_eq tab p ids).symm

end Mochi.Impl.Agent.SpanRanks
