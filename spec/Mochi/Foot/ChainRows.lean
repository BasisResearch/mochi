import Mochi.Foot.PrefixMemo

/-! A mode companion can advance main twice before the writer publishes.
Reuse positive line IDs across a validated linear suffix. The saved prefix
must be canonical, as in FlatBootReuse.advance_eq. The reader still obtains
paths at the new tip, including renamed, removed and newly created files. -/
namespace Mochi.Foot.ChainRows
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open FlatBootReuse

/-- A positive hit is reusable only outside the entire suffix's write set.
Missing and negative entries both require a read at the destination. -/
def entry (D : Rd) (tab : TabI) (fr : Retreat) (c f : Nat) : Option (List Nat) :=
  match tab.m[f]? with
  | some ids => retreatEntry D fr.writes c f ids
  | none => flatFileRd D c f

variable {R : Rd} {st : FState} {ob lb : ByteArray}
  (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
  (cache : KeyCache) (hc : cache.Valid R)

include hl I hR hc in
theorem entry_eq (tab : TabI) (ht : tab.OK st) (fr : Retreat)
    (hf : retreat cache R tab.c = some fr) (c : Nat) (last : fr.last = c) (f : Nat) :
    entry R tab fr c f = flatFileRd R c f := by
  unfold entry
  cases hm : tab.m[f]? with
  | none => rfl
  | some ids =>
    change retreatEntry R fr.writes c f ids = _
    unfold retreatEntry
    cases hw : fr.writes.contains (fileKey f) with
    | true => rfl
    | false =>
      have he := retreat_sound hl I hR cache hc tab.c fr hf (fileKey f) hw
      rw [last] at he
      rw [flatFileRd_eq I hR, flatOf_of_snap_eq he, ht f ids hm]
      rfl

/-- Compute paths as in PrefixQuery.build. Share one table and one reader
across the output rows, retaining their order and negative answers. -/
def build (cache : KeyCache) (R : Rd) (old : SavedRows) (fr : Retreat) (c : Nat) :
    SavedRows :=
  let fp := saved old
  let files := flatPathsIncremental cache (TreeQueryFast.reader cache R) (some fp) c
  let D := SnapshotJoinMemo.reader cache R
  let tab := fp.tab
  (c, files.map fun x => (x.1, x.2, entry D tab fr c x.1))

include hl I hR hc in
theorem build_eq (old : SavedRows) (ho : old.2 = canonical R old.1)
    (fr : Retreat) (hf : retreat cache R old.1 = some fr) (c : Nat) (last : fr.last = c) :
    build cache R old fr c = (c, canonical R c) := by
  have ht : (saved old).tab.OK st := by
    rcases old with ⟨n, rows⟩
    dsimp only at ho
    rw [ho]
    exact saved_ok I hR n
  have hp : ∀ fp, some (saved old) = some fp → fp.files = flatPathsRd R fp.c := by
    intro fp he
    cases he
    rcases old with ⟨n, rows⟩
    dsimp only at ho
    rw [ho]
    exact saved_files R n
  have he := entry_eq hl I hR cache hc (saved old).tab ht fr hf c last
  simp only [build, TreeQueryFast.reader_eq, PrefixQuery.incremental_eq hl I hR cache hc,
    flatPathsIncremental_eq hl I hR cache hc _ hp, SnapshotJoinMemo.reader_eq cache hl I hR hc,
    he, canonical, flatRowsAt, flatPathsRd_saved]

#print axioms entry_eq
#print axioms build_eq

/-- The one-step producer remains the fallback for short or non-linear tails. -/
private def advanceMany (cache : KeyCache) (R : Rd) (old : Option SavedRows) : Option SavedRows :=
  match old, R.main.back? with
  | some r, some c =>
    if r.1 == c then some r else
    match retreat cache R r.1 with
    | some fr =>
      if fr.last == c && decide (2 ≤ fr.chain.length) then some (build cache R r fr c)
      else PrefixMemo.advance cache R old
    | none => PrefixMemo.advance cache R old
  | _, _ => PrefixMemo.advance cache R old

include hl I hR hc in
private theorem advanceMany_eq (old : Option SavedRows)
    (ho : ∀ r, old = some r → r.2 = canonical R r.1) :
    advanceMany cache R old = PrefixMemo.advance cache R old := by
  cases old with
  | none => rfl
  | some r =>
    have hr := ho r rfl
    have hp := (PrefixMemo.advance_eq hl I hR cache hc (some r)).trans
      (FlatBootReuse.advance_eq hl I hR cache hc (some r) ho)
    unfold advanceMany
    cases hm : R.main.back? with
    | none => rfl
    | some c =>
      rw [hm, Option.map_some] at hp
      dsimp only
      split
      · next same =>
        have e : r.1 = c := eq_of_beq same
        rw [hp, ← e, ← hr]
      · cases hf : retreat cache R r.1 with
        | none => rfl
        | some fr =>
          dsimp only
          split
          · next ok =>
            simp only [Bool.and_eq_true, beq_iff_eq] at ok
            have last : fr.last = c := ok.1
            rw [build_eq hl I hR cache hc r hr fr hf c last, hp]
          · rfl

/-- Avoid a history walk on the ordinary single-append path. -/
def advance (cache : KeyCache) (R : Rd) (old : Option SavedRows) : Option SavedRows :=
  if old.map Prod.fst == R.main[R.main.size - 2]? then PrefixMemo.advance cache R old
  else advanceMany cache R old

include hl I hR hc in
theorem advance_eq (old : Option SavedRows)
    (ho : ∀ r, old = some r → r.2 = canonical R r.1) :
    advance cache R old = PrefixMemo.advance cache R old := by
  unfold advance
  rw [advanceMany_eq hl I hR cache hc old ho, ite_self]

#print axioms advanceMany_eq

@[noinline] def produce (cache : KeyCache) (R : Rd) (old : Option SavedRows)
    (_ : Unit) : ByteArray :=
  FlatPacketRefs.encode old (advance cache R old)

include hl I hR hc in
theorem produce_eq (old : Option SavedRows)
    (ho : ∀ r, old = some r → r.2 = canonical R r.1) (u : Unit) :
    produce cache R old u = PrefixMemo.produce cache R old u := by
  rw [produce, PrefixMemo.produce, advance_eq hl I hR cache hc old ho]

#print axioms advance_eq
#print axioms produce_eq

end Mochi.Foot.ChainRows
