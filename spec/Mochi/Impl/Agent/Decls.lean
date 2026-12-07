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

Why staleness over atoms is staleness of declarations: if no unseen change
touches a declaration's *span* (its lines and every line, live or deleted,
ordered between its first and last) and `main` is clean, the declaration is
the same contiguous block on `main` as in the change's view. Touching only its
live lines is not enough: unseen changes can enter through deleted lines
(`DeclS1` below is false, `tools/decl_stale_cex.py`); `DeclS1Span`
(`Agent/DeclS1.lean`) is the corrected statement, proved there (`declS1Span`).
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

/-- The span of the lines `ids` in a serial (tombstone) order `st`: every
line, live or deleted, from the first of them to the last. Unseen changes can
enter a declaration through its deleted lines (`tools/decl_stale_cex.py`), so
these count as read too. -/
def spanIn (st : List Nat) (ids : List Nat) : List Nat :=
  let pos := (List.range st.length).filter fun k => ids.contains (st.getD k 0)
  match pos.head?, pos.getLast? with
  | some i, some j => (ids ++ (st.drop i).take (j + 1 - i)).eraseDups
  | _, _ => ids

theorem subset_spanIn (st ids : List Nat) : ∀ x ∈ ids, x ∈ spanIn st ids := by
  intro x hx
  unfold spanIn
  dsimp only
  split
  · rw [List.mem_eraseDups]; exact List.mem_append_left _ hx
  · exact hx

/-- Every graggle edge of `ops` goes forward in the serial list `st` (checked,
so `spanSafe` needs no assumption on the order of `ops`). -/
def fwdOK (ops : List Lines.Op) (st : List Nat) : Bool :=
  let full : List Lines.Anchor := .start :: (st.map .atom ++ [.stop])
  (Lines.edges ops).all fun e =>
    full.contains e.src && full.contains e.dst && decide (full.idxOf e.src < full.idxOf e.dst)

/-- The span `land` reads: `spanIn` of `placeRun`'s serial order when every
edge goes forward in it, else every line the ops insert (a superset). It
depends only on which ops `ops` holds for its guarantee
(`Agent/DeclS1.lean`, `spanSafe_covers`), not on their order. -/
def spanSafe (ops : List Lines.Op) (ids : List Nat) : List Nat :=
  match LinesS.placeRun ops [] with
  | some state =>
    if fwdOK ops (state.map (·.1)) then spanIn (state.map (·.1)) ids else ids ++ Lines.inserted ops
  | none => ids ++ Lines.inserted ops

/-- The part of `spanSafe` that depends only on the ops (computed once per
file by `Cli.spanTab`): the serial order if every edge goes forward in it,
else the inserted lines. -/
def spanPrep (ops : List Lines.Op) : Option (List Nat) × List Nat :=
  match LinesS.placeRun ops [] with
  | some state =>
    if fwdOK ops (state.map (·.1)) then (some (state.map (·.1)), []) else (none, Lines.inserted ops)
  | none => (none, Lines.inserted ops)

def spanUse (pr : Option (List Nat) × List Nat) (ids : List Nat) : List Nat :=
  match pr.1 with
  | some st => spanIn st ids
  | none => ids ++ pr.2

theorem spanSafe_eq (ops : List Lines.Op) (ids : List Nat) : spanSafe ops ids = spanUse (spanPrep ops) ids := by
  unfold spanSafe spanUse spanPrep
  split
  · split <;> rfl
  · rfl

/-- The read atoms of a change in the source of its own view, with the
declaration each belongs to: the declarations it writes (a line it touched)
and those they use (C9's index, `Search.mem_uses`), each as its span
(`span path ids`); of a used theorem only its statement's span. -/
@[nospecialize] def declReads (src : Search.Source) (c : Change R) (span : List String → List Nat → List Nat) :
    List (Nat × String) :=
  let t := touched c
  let ix := Search.Index.build src
  let ds := src.decls
  let idx := List.range ds.length
  let written := idx.filter fun i => ((ds[i]?).map fun d => d.ids.any (· ∈ t)).getD false
  let used := (written.flatMap ix.uses).eraseDups.filter (· ∉ written)
  let linesOf (p : List String) : List (Nat × Bytes) := ((src.files.find? (·.1 == p)).map (·.2)).getD []
  (written.filterMap fun i => ds[i]?.map fun d => (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => ds[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmtIds (linesOf e.path) e else e.ids)).map (·, nameStr e.name)).flatten

/-- **The read set covers the span of every declaration the change writes.**
A declaration of the change's view that it touches has its whole span in
`declReads` (so `land_decl_same_block` applies to it). -/
theorem declReads_written {src : Search.Source} {c : Change R} {span : List String → List Nat → List Nat}
    {i : Nat} {d : Search.Decl} (hd : src.decls[i]? = some d) (ht : d.ids.any (· ∈ touched c) = true)
    {x : Nat} (hx : x ∈ span d.path d.ids) : (x, nameStr d.name) ∈ declReads src c span := by
  unfold declReads
  apply List.mem_append_left
  rw [List.mem_flatten]
  refine ⟨(span d.path d.ids).map (·, nameStr d.name), ?_, List.mem_map_of_mem hx⟩
  rw [List.mem_filterMap]
  refine ⟨i, ?_, by rw [hd]; rfl⟩
  rw [List.mem_filter]
  refine ⟨List.mem_range.2 (by
    have := List.getElem?_eq_some_iff.1 hd; exact this.1), ?_⟩
  rw [hd]; simpa using ht

/-- **The read set covers the span of every non-theorem the written
declarations use** (of a used theorem it reads the statement only: Prop is
proof-irrelevant). -/
theorem declReads_used {src : Search.Source} {c : Change R} {span : List String → List Nat → List Nat}
    {i j : Nat} {d e : Search.Decl} (hd : src.decls[i]? = some d) (ht : d.ids.any (· ∈ touched c) = true)
    (he : src.decls[j]? = some e) (hu : Search.Uses src i j) (hk : isThmKind e.kind = false)
    {x : Nat} (hx : x ∈ span e.path e.ids) : (x, nameStr e.name) ∈ declReads src c span := by
  have hiw : i ∈ (List.range src.decls.length).filter fun i =>
      ((src.decls[i]?).map fun d => d.ids.any (· ∈ touched c)).getD false := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 hd).1, ?_⟩
    rw [hd]; simpa using ht
  by_cases hjw : j ∈ (List.range src.decls.length).filter fun i =>
      ((src.decls[i]?).map fun d => d.ids.any (· ∈ touched c)).getD false
  · have ht' : e.ids.any (· ∈ touched c) = true := by
      have := (List.mem_filter.1 hjw).2; rw [he] at this; simpa using this
    exact declReads_written he ht' hx
  · unfold declReads
    apply List.mem_append_right
    rw [List.mem_flatten]
    refine ⟨(span e.path e.ids).map (·, nameStr e.name), ?_, List.mem_map_of_mem hx⟩
    rw [List.mem_filterMap]
    refine ⟨j, ?_, by rw [he]; simp [hk]⟩
    rw [List.mem_filter, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨⟨i, hiw, (Search.mem_uses src i j).2 hu⟩, ?_⟩
    simp only [List.mem_filter, List.mem_range, not_and] at hjw
    have hj := (List.getElem?_eq_some_iff.1 he).1
    simpa [hjw hj] using hjw hj

/-! ## Fast implementations

`land` computes the read set of a change with thousands of edits over
hundreds of declarations, so the list-quadratic steps above are replaced, in
compiled code only, by implementations proved equal (`@[csimp]`): the span's
positions in one pass with a hash set of the ids (`spanInF`), and the
written declarations by hash-set membership in the touched atoms
(`declReadsF`). -/

/-- The positions (from `k`) of the elements of a list that satisfy `p`. -/
def posFrom (p : Nat → Bool) : List Nat → Nat → List Nat
  | [], _ => []
  | x :: l, k => if p x then k :: posFrom p l (k + 1) else posFrom p l (k + 1)

theorem posFrom_eq (p : Nat → Bool) : ∀ (l : List Nat) (k : Nat),
    posFrom p l k = ((List.range l.length).filter fun i => p (l.getD i 0)).map (· + k)
  | [], _ => rfl
  | x :: l, k => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, posFrom, posFrom_eq p l (k + 1),
      List.filter_map]
    simp only [List.getD_cons_zero, Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_succ,
      List.map_map]
    have : ((· + (k + 1)) : Nat → Nat) = (fun i => i + 1 + k) := by funext i; omega
    split <;> simp [this]

def spanInF (st : List Nat) (ids : List Nat) : List Nat :=
  let s := Std.HashSet.ofList ids
  let pos := posFrom s.contains st 0
  match pos.head?, pos.getLast? with
  | some i, some j => (ids ++ (st.drop i).take (j + 1 - i)).eraseDups
  | _, _ => ids

@[csimp] theorem spanIn_eq_spanInF : @spanIn = @spanInF := by
  funext st ids
  have hp : posFrom (Std.HashSet.ofList ids).contains st 0 =
      (List.range st.length).filter fun k => ids.contains (st.getD k 0) := by
    rw [posFrom_eq]; simp [Std.HashSet.contains_ofList]
  unfold spanIn spanInF
  simp only [hp]

/-- Not specialized: the caller's `span` closes over a table built once per
landing (`Cli.spanTab`); a specialization would inline its construction
into every call. -/
@[nospecialize] def declReadsF (src : Search.Source) (c : Change R) (span : List String → List Nat → List Nat) :
    List (Nat × String) :=
  let t := touched c
  let tset := Std.HashSet.ofList t
  let ix := Search.Index.build src
  let ds := src.decls
  let idx := List.range ds.length
  let written := idx.filter fun i => ((ds[i]?).map fun d => d.ids.any tset.contains).getD false
  let used := (written.flatMap ix.uses).eraseDups.filter (· ∉ written)
  let linesOf (p : List String) : List (Nat × Bytes) := ((src.files.find? (·.1 == p)).map (·.2)).getD []
  (written.filterMap fun i => ds[i]?.map fun d => (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => ds[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmtIds (linesOf e.path) e else e.ids)).map (·, nameStr e.name)).flatten

@[csimp] theorem declReads_eq_declReadsF : @declReads = @declReadsF := by
  funext src c span
  have ht : ∀ x, (Std.HashSet.ofList (touched c)).contains x = decide (x ∈ touched c) := by
    intro x; rw [Std.HashSet.contains_ofList]; simp
  have ht' : (Std.HashSet.ofList (touched c)).contains = fun x => decide (x ∈ touched c) := funext ht
  unfold declReads declReadsF
  simp only [ht']

/-- The landed changes `c` did not see that touched its read atoms, with the
declarations. -/
def declWitnesses (S : List (Change R)) (M : List ChangeId) (c : Change R) (rs : List (Nat × String)) :
    List (ChangeId × List String) :=
  (S.filter fun c' => decide (c'.id ∈ M) && c'.id != c.id && !reachB (depPairs S) c.id c'.id).filterMap fun c' =>
    let t := touched c'
    match (rs.filter fun (x, _) => x ∈ t).map (·.2) |>.eraseDups with
    | [] => none
    | ds => some (c'.id, ds)

/-! ## The first statement of declaration-level S1, which is false

Kept for the record: `tools/decl_stale_cex.py` is a well-formed history where
no unseen op touches a declaration's live lines, yet a line enters it on
`main` (through two lines the change's past deleted). The random histories of
`tools/decl_stale_check.py` were too small to produce it. The corrected
statement is `DeclS1Span` (`Agent/DeclS1.lean`): the read set is the
declaration's span. -/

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
