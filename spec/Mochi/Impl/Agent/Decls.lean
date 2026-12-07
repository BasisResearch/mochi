import Mochi.Impl.Agent.Replay
import Mochi.Impl.Agent.Queue

/-!
# C14 P5: declaration-level read sets, through the landing engine

`docs/proof-plan-c14.md`. A declaration is a set of line atoms (C9's
`Decl.ids`; the in-process elaborator, C17, will name the same atoms by
declaration id). Staleness at declaration granularity is staleness over
line atoms:

* `touched c`: the atoms change `c` writes: the lines it deletes, the lines it
  inserts, and the lines it anchors an insert on (up or down context).
* A landing reads the atoms `X` of the declarations it reads.
* `DeclStale S M c X`: a landed change that `c` did not see touched an atom
  of `X`. This is the spec of a declaration-level stale flag.

**Through the engine.** `fpChange X c` maps a change to a footprint change
over `fpReg`, a registry of one trivially clean kind keyed by atoms: same id
and dependencies, writes = its touched atoms, reads = `X`. The indexed
landing engine runs on footprint changes, unchanged (`Generic.landFlags`).
`declFlags_ok`: its flags are `FlagsOK` for the footprint repository, and
`fpStale_iff`: footprint-stale is exactly `DeclStale`.

Why staleness over atoms is staleness of declarations (`tools/decl_stale_check.py`,
brute force; the Lean proof is the next step, `DeclS1` below states it): if no
unseen change touches a declaration's atoms and `main` is clean, the
declaration is the same contiguous block of lines on `main` as in the
change's view.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Lines

/-! ## Atoms a change touches -/

def anchorAtoms : Anchor → List Nat
  | .atom x => [x]
  | _ => []

def opAtoms (o : Lines.Op) : List Nat :=
  match o.raw with
  | .ins u v => o.id :: (anchorAtoms u ++ anchorAtoms v)
  | .del x => [x]

/-- The line atoms a change writes. -/
def touched (c : Change R) : List Nat :=
  c.edits.flatMap fun e => match e with
    | ⟨_ :: _, o⟩ => opAtoms o
    | ⟨[], _⟩ => []

/-- A landed change `c` did not see touched an atom of `X`. -/
def DeclStale (S : List (Change R)) (M : List ChangeId) (c : Change R) (X : List Nat) : Prop :=
  ∃ c' ∈ (⟨S, M⟩ : Mochi.Repo R).landed, ¬ InPast S c.id c'.id ∧ c'.id ≠ c.id ∧ ∃ x ∈ X, x ∈ touched c'

/-! ## Footprints -/

/-- One kind, always clean: footprints carry no content. -/
def unitKind : Mochi.Kind where
  Op := Unit
  View := Unit
  render _ := ()
  render_perm _ := rfl
  Reflected _ _ := True
  conserve _ _ _ := trivial
  Clean _ := True

def fpReg : Registry := ⟨fun _ => unitKind⟩

instance (p : Path) (v : (fpReg.kindOf p).View) : Decidable ((fpReg.kindOf p).Clean v) := isTrue trivial

def fpB : Backend fpReg := Backend.spec fpReg

def atomKey (x : Nat) : Path := ["a", toString x]

/-- A change's footprint, reading the atoms `X`. -/
def fpChange (X : List Nat) (c : Change R) : Change fpReg :=
  ⟨c.id, c.deps, (touched c).map fun x => (⟨atomKey x, ()⟩ : Edit fpReg), X.map atomKey, c.info⟩

/-- The footprint store: every change writes its atoms; only `c` reads. -/
def fpStore (S : List (Change R)) (c : Change R) (X : List Nat) : List (Change fpReg) :=
  S.map fun d => fpChange (if d.id = c.id then X else []) d

/-- The declaration-level flags of landing `c` (in `S`) on `M`, from the engine. -/
def declFlags (S : List (Change R)) (M : List ChangeId) (c : Change R) (X : List Nat) : Except Err (List Flag) :=
  Generic.landFlags fpB (fpStore S c X) M (fpChange X c)

/-! ## Proofs -/

theorem atomKey_inj {x y : Nat} (h : atomKey x = atomKey y) : x = y := by
  have : toString x = toString y := by simpa [atomKey] using h
  exact Nat.repr_injective this

theorem fpChange_writes (X : List Nat) (c : Change R) : (fpChange X c).writes = (touched c).map atomKey := by
  simp [fpChange, Change.writes, List.map_map, Function.comp_def]

theorem inPast_fp {S : List (Change R)} {f : Change R → Change fpReg} (hid : ∀ d, (f d).id = d.id)
    (hdeps : ∀ d, (f d).deps = d.deps) {a b : ChangeId} : InPast (S.map f) a b ↔ InPast S a b := by
  constructor
  · intro h
    induction h with
    | @dep c d hc hd =>
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      rw [hid]; rw [hdeps] at hd; exact .dep hc₀ hd
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro h
    induction h with
    | @dep c d hc hd =>
      have := InPast.dep (S := S.map f) (List.mem_map_of_mem hc) (by rw [hdeps]; exact hd)
      rwa [hid] at this
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Footprint-stale is exactly `DeclStale`. -/
theorem fpStale_iff {S : List (Change R)} {M : List ChangeId} {c : Change R} {X : List Nat}
    (hids : (S.map (·.id)).Nodup) (hc : c ∈ S) :
    Stale (⟨fpStore S c X, M⟩ : Mochi.Repo fpReg) (fpChange X c) ↔ DeclStale S M c X := by
  have hid : ∀ d : Change R, (fpChange (if d.id = c.id then X else []) d).id = d.id := fun _ => rfl
  have hdp : ∀ d : Change R, (fpChange (if d.id = c.id then X else []) d).deps = d.deps := fun _ => rfl
  unfold Stale DeclStale fpStore
  constructor
  · rintro ⟨c', hc', hnp, hne, p, hp, hw⟩
    obtain ⟨hcs, hcm⟩ := Store.mem_landed.1 hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcs
    refine ⟨d, Store.mem_landed.2 ⟨hd, hcm⟩, fun h => hnp ((inPast_fp hid hdp).2 h), hne, ?_⟩
    simp only [fpChange, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [fpChange_writes, List.mem_map] at hw
    obtain ⟨y, hy, hyx⟩ := hw
    exact ⟨x, hx, atomKey_inj hyx ▸ hy⟩
  · rintro ⟨d, hd, hnp, hne, x, hx, ht⟩
    obtain ⟨hds, hdm⟩ := Store.mem_landed.1 hd
    refine ⟨_, Store.mem_landed.2 ⟨List.mem_map_of_mem hds, hdm⟩, fun h => hnp ((inPast_fp hid hdp).1 h),
      hne, atomKey x, by simp only [fpChange, List.mem_map]; exact ⟨x, hx, rfl⟩, ?_⟩
    rw [fpChange_writes]; exact List.mem_map_of_mem ht

/-- **Declaration-level flags are the spec's.** The flags the landing engine
records for the footprint of `c` are `FlagsOK` for the footprint repository;
in particular `stale` is among them iff `DeclStale`. -/
theorem declFlags_ok {S : List (Change R)} {M : List ChangeId} {c : Change R} {X : List Nat} {fs : List Flag}
    (hids : (S.map (·.id)).Nodup) (hc : c ∈ S) (h : declFlags S M c X = .ok fs) :
    FlagsOK (⟨fpStore S c X, M⟩ : Mochi.Repo fpReg) (fpChange X c) fs ∧ (Flag.stale ∈ fs ↔ DeclStale S M c X) := by
  have hcS : fpChange X c ∈ fpStore S c X := List.mem_map.2 ⟨c, hc, by simp⟩
  have ok := Generic.landFlags_ok hcS h
  exact ⟨ok, ok.stale.trans (fpStale_iff hids hc)⟩

/-! ## The read set of a landing

With C9's text provider: the declarations `c` writes (those with a line it
touched, in its own view) and the declarations they use (Lean's name
resolution, `Search.Resolves`). Of a used theorem only the statement lines
count (its proof is irrelevant); of anything else, every line. -/

def isThmKind (k : String) : Bool := k == "theorem" || k == "lemma"

/-- The lines of `d` up to and including the first line with `:=`. -/
def stmtIds (lines : List (Nat × Bytes)) (d : Search.Decl) : List Nat :=
  let rec hasColEq : Bytes → Bool
    | 58 :: 61 :: _ => true
    | _ :: r => hasColEq r
    | [] => false
  let hasDef (x : Nat) : Bool := hasColEq ((lines.lookup x).getD [])
  let pre := d.ids.takeWhile (!hasDef ·)
  pre ++ (d.ids.drop pre.length).take 1

/-- The read atoms of a change in the source of its own view, with the
declaration each atom belongs to. -/
def declReads (src : Search.Source) (c : Change R) : List (Nat × String) :=
  let t := touched c
  let all : List (Search.Decl × List (Nat × Bytes)) := src.files.flatMap fun f =>
    if Search.isLeanPath f.1 then (Search.fileDecls f.1 f.2).map (·, f.2) else []
  let written := all.filter fun (d, _) => d.ids.any (· ∈ t)
  let used := all.filter fun (e, _) => written.any fun (d, _) =>
    d.name != e.name && d.toks.any fun tk => decide (Search.Resolves d tk e.name)
  (written.flatMap fun (d, _) => d.ids.map (·, nameStr d.name)) ++
    used.flatMap fun (e, ls) => (if isThmKind e.kind then stmtIds ls e else e.ids).map (·, nameStr e.name)

/-- The landed changes `c` did not see that touched its read atoms, with the
declarations. -/
def declWitnesses (S : List (Change R)) (M : List ChangeId) (c : Change R) (rs : List (Nat × String)) :
    List (ChangeId × List String) :=
  (S.filter fun c' => decide (c'.id ∈ M) && c'.id != c.id && !reachB (depPairs S) c.id c'.id).filterMap fun c' =>
    let t := touched c'
    match (rs.filter fun (x, _) => x ∈ t).map (·.2) |>.eraseDups with
    | [] => none
    | ds => some (c'.id, ds)

/-! ## The statement still to prove: declaration-level S1 on graggles

Checked by brute force (`tools/decl_stale_check.py`, 0 counterexamples). With
it, `declFlags_ok` gives S1 at declaration granularity: a landing that is not
declaration-stale reads every declaration as it is on `main`. -/

/-- A contiguous block of `d`, `X`, survives into `d'` as the same block. -/
def SameBlock (d d' : Doc) (X : List OpId) : Prop :=
  ∃ i, X = (d.drop i).take X.length ∧ ∃ j, X = (d'.drop j).take X.length

/-- `DeclS1`: if `S` (a downward-closed part of the history `H`) denotes `d`,
`H` denotes `d'`, `X` is a contiguous block of `d`, and no op of `H` outside
`S` deletes or anchors an insert on a line of `X`, then `X` is a contiguous
block of `d'`. -/
def DeclS1 : Prop :=
  ∀ (H S : List Op) (d d' : Doc) (X : List OpId), Hist H → List.Sublist S H →
    (∀ o ∈ S, ∀ p ∈ H, p.id ∈ o.past → p ∈ S) →
    SpecDenotes S d → SpecDenotes H d' → X ≠ [] → (∃ i, X = (d.drop i).take X.length) →
    (∀ o ∈ H, o ∉ S → ∀ x ∈ X, x ∉ opAtoms o) → SameBlock d d' X

end Mochi.Impl.Agent
