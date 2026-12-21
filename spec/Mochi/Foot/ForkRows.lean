import Mochi.Foot.ChainRows

/-! A content change from an older base can fork the history. Its mode
companion joins the two tips. For a file untouched on *both* branches, all
the joined line snapshots are identical. Check the dependency closure once,
then use the writer index to exclude touched paths. -/
namespace Mochi.Foot.ForkRows
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open SnapshotJoinMemo FlatBootReuse

theorem merge_same (R : Rd) (get : Nat → G) (v : G) :
    ∀ ds : List Nat, ds ≠ [] → (∀ i ∈ ds, get i = v) → merge R get ds = v
  | [], ne, _ => False.elim (ne rfl)
  | [i], _, h => h i (by simp)
  | i :: j :: js, _, h => by
    rw [merge, h i (by simp), merge_same R get v (j::js) (by simp)
      (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    have e : (join R.op R.anc v v).value = v.value := by
      rw [join_eq, apply_seen _ _ _ _ (fun i hi => (v.ok i).2 hi), ite_self]
    exact (show ∀ a b : G, a.value = b.value → a = b from by
      rintro ⟨x, _⟩ ⟨y, _⟩ rfl; rfl) _ _ e

/-- The accepted suffix grows from one snapshot. An empty list of parents
or a dependency outside the part already checked prevents reuse. -/
def closed (cache : KeyCache) (R : Rd) (a b : Nat) (seen : Std.HashSet Nat) :
    List Nat → Bool
  | [] => seen.contains a && seen.contains b
  | i :: is =>
    let ds := cachedDeps cache R i
    !ds.isEmpty && ds.all seen.contains && closed cache R a b (seen.insert i) is

theorem fold_same (cache : KeyCache) (R : Rd) (a b : Nat) (p : Path)
    (writers : Std.HashSet Nat) (v : G) (tail : List Nat)
    (m : Std.HashMap Nat G) (seen : Std.HashSet Nat)
    (ok : closed cache R a b seen tail = true)
    (clean : ∀ i ∈ tail, writers.contains i = false)
    (same : ∀ i, seen.contains i = true → m.getD i empty = v) :
    let t := tail.foldl (step cache R p writers) m
    t.getD a empty = t.getD b empty := by
  induction tail generalizing m seen with
  | nil =>
    simp only [closed,Bool.and_eq_true] at ok
    exact (same a ok.1).trans (same b ok.2).symm
  | cons i is ih =>
    simp only [closed,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at ok
    refine ih _ (seen.insert i) ok.2 (fun j hj => clean j (List.mem_cons_of_mem _ hj)) ?_
    intro j hj
    rw [step, Std.HashMap.getD_insert]
    split
    · simp only [clean i List.mem_cons_self, Bool.false_eq_true, ite_false]
      apply merge_same
      · intro he
        have hn := ok.1.1
        rw [he] at hn
        cases hn
      · exact fun k hk => same k (ok.1.2 k hk)
    · next h =>
      apply same
      simpa [Std.HashSet.contains_insert, h, show j ≠ i from Ne.symm (by simpa using h)] using hj

def check (cache : KeyCache) (R : Rd) (a b n : Nat) : Option (Std.HashSet Nat) :=
  let tail := (R.main.toList.dropWhile (· != n)).drop 1
  if R.main.contains a && R.main.contains b && closed cache R a b {n} tail then
    some (Std.HashSet.ofList tail)
  else none

variable {R : Rd} {st : FState} {ob lb : ByteArray}
  (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
  (cache : KeyCache) (hc : cache.Valid R)

include hl I hR hc in
theorem check_eq (a b n : Nat) (changed : Std.HashSet Nat)
    (h : check cache R a b n = some changed) (f : Nat)
    (hw : (R.writers (fileKey f)).any changed.contains = false) :
    flatOf st a f = flatOf st b f := by
  unfold check at h
  let tail := (R.main.toList.dropWhile (· != n)).drop 1
  change (if R.main.contains a && R.main.contains b && closed cache R a b {n} tail then
    some (Std.HashSet.ofList tail) else none) = some changed at h
  split at h
  · next ok =>
    cases h
    simp only [Bool.and_eq_true] at ok
    let p := fileKey f
    let w := Std.HashSet.ofList (R.writers p)
    have clean : ∀ i ∈ tail, w.contains i = false := by
      intro i hi
      apply Bool.eq_false_iff.mpr
      intro hm
      have mem : i ∈ R.writers p := by simpa [w,Std.HashSet.contains_ofList] using hm
      have ht : (R.writers p).any (Std.HashSet.ofList tail).contains = true :=
        List.any_eq_true.mpr ⟨i,mem,by simpa [Std.HashSet.contains_ofList] using hi⟩
      exact (by rw [hw] at ht; cases ht)
    let xs := R.main.toList
    let pre := xs.takeWhile (· != n) ++ (xs.dropWhile (· != n)).take 1
    have splitMain : R.main.toList = pre ++ tail := by
      simp only [pre,tail,xs,List.append_assoc,List.take_append_drop,List.takeWhile_append_dropWhile]
    have eq : (table cache R p).getD a empty = (table cache R p).getD b empty := by
      unfold table
      rw [splitMain,List.foldl_append]
      let m := pre.foldl (step cache R p w) {}
      apply fold_same cache R a b p w (m.getD n empty) tail m {n} ok.2 clean
      intro i hi
      have e : n = i := by simpa using hi
      rw [← e]
    apply flatOf_of_snap_eq
    rw [← readSnap_eq hR I, ← readSnap_eq hR I, ← reader_eq cache hl I hR hc]
    simp only [readSnap,reader,ok.1.1,ok.1.2,ite_true,fileKey,tableAt_get]
    exact congrArg (fun x : G => FRC.lines x.value) eq
  · cases h

#print axioms check_eq

def entry (R D : Rd) (tab : TabI) (changed : Std.HashSet Nat) (c f : Nat) : Option (List Nat) :=
  match tab.m[f]? with
  | some ids =>
    if (R.writers (fileKey f)).any changed.contains then flatFileRd D c f else some ids
  | none => flatFileRd D c f

include hl I hR hc in
theorem entry_eq (tab : TabI) (ht : tab.OK st) (changed : Std.HashSet Nat)
    (c n : Nat) (h : check cache R tab.c c n = some changed) (f : Nat) :
    entry R R tab changed c f = flatFileRd R c f := by
  unfold entry
  cases hm : tab.m[f]? with
  | none => rfl
  | some ids =>
    dsimp only
    split
    · rfl
    · next hw =>
      rw [flatFileRd_eq I hR, ← check_eq hl I hR cache hc tab.c c n changed h f
        (Bool.eq_false_iff.mpr hw), ht f ids hm]

def build (cache : KeyCache) (R : Rd) (old : SavedRows) (changed : Std.HashSet Nat) (c : Nat) :
    SavedRows :=
  let fp := saved old
  let files := flatPathsIncremental cache (TreeQueryFast.reader cache R) (some fp) c
  let D := SnapshotJoinMemo.reader cache R
  let tab := fp.tab
  (c, files.map fun x => (x.1, x.2, entry R D tab changed c x.1))

include hl I hR hc in
theorem build_eq (old : SavedRows) (ho : old.2 = canonical R old.1)
    (changed : Std.HashSet Nat) (c n : Nat) (h : check cache R old.1 c n = some changed) :
    build cache R old changed c = (c, canonical R c) := by
  have ht : (saved old).tab.OK st := by
    rcases old with ⟨j, rows⟩
    dsimp only at ho
    rw [ho]
    exact saved_ok I hR j
  have hp : ∀ fp, some (saved old) = some fp → fp.files = flatPathsRd R fp.c := by
    intro fp he
    cases he
    rcases old with ⟨j, rows⟩
    dsimp only at ho
    rw [ho]
    exact saved_files R j
  have he := entry_eq hl I hR cache hc (saved old).tab ht changed c n h
  simp only [build, TreeQueryFast.reader_eq, PrefixQuery.incremental_eq hl I hR cache hc,
    flatPathsIncremental_eq hl I hR cache hc _ hp, SnapshotJoinMemo.reader_eq cache hl I hR hc,
    he, canonical, flatRowsAt, flatPathsRd_saved]

/-- A penultimate change with one parent suggests a base for the fork.
Only the checked suffix authorizes reuse. Preserve the existing one-step
and linear fast paths, including the fallback for an unrecognized history. -/
def candidate (cache : KeyCache) (R : Rd) (prev : Nat) : Option Nat := do
  let i ← R.main[R.main.size - 2]?
  guard (i != prev)
  let [n] := cachedDeps cache R i | none
  guard (n != prev)
  return n

def advance (cache : KeyCache) (R : Rd) (old : Option SavedRows) : Option SavedRows :=
  match old, R.main.back? with
  | some r, some c =>
    match candidate cache R r.1 with
    | some n =>
      match check cache R r.1 c n with
      | some changed => some (build cache R r changed c)
      | none => ChainRows.advance cache R old
    | none => ChainRows.advance cache R old
  | _, _ => ChainRows.advance cache R old

include hl I hR hc in
theorem advance_eq (old : Option SavedRows)
    (ho : ∀ r, old = some r → r.2 = canonical R r.1) :
    advance cache R old = ChainRows.advance cache R old := by
  cases old with
  | none => rfl
  | some r =>
    unfold advance
    cases hm : R.main.back? with
    | none => rfl
    | some c =>
      dsimp only
      cases hn : candidate cache R r.1 with
      | none => rfl
      | some n =>
        dsimp only
        cases hf : check cache R r.1 c n with
        | none => rfl
        | some changed =>
          have hp := (ChainRows.advance_eq hl I hR cache hc (some r) ho).trans
            ((PrefixMemo.advance_eq hl I hR cache hc (some r)).trans
              (FlatBootReuse.advance_eq hl I hR cache hc (some r) ho))
          simp only [build_eq hl I hR cache hc r (ho r rfl) changed c n hf, hp, hm, Option.map_some]

@[noinline] def produce (cache : KeyCache) (R : Rd) (old : Option SavedRows)
    (_ : Unit) : ByteArray :=
  FlatPacketRefs.encode old (advance cache R old)

include hl I hR hc in
theorem produce_eq (old : Option SavedRows)
    (ho : ∀ r, old = some r → r.2 = canonical R r.1) (u : Unit) :
    produce cache R old u = ChainRows.produce cache R old u := by
  rw [produce, ChainRows.produce, advance_eq hl I hR cache hc old ho]

#print axioms advance_eq
#print axioms produce_eq
end Mochi.Foot.ForkRows

