import Mochi.Foot.PublicationIndex
import Mochi.Foot.ForkRows
import Mochi.Foot.RefreshLabels

/-! Advance the mapped publisher across a non-linear suffix. The destination
tree supplies the order and paths. Only a matching history label authorizes
reuse of the old flattening, including a recorded failure to flatten. -/
namespace Mochi.Foot.PublicationRows
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent
open FlatBootReuse FlatPacketRefs

abbrev Files := List (Nat × List String)

private theorem dictionary_ok (R : Rd) (c : Nat) (f : Nat) (v : Payload)
    (h : (dictionary (canonical R c))[f]? = some v) : flatFileRd R c f = v.2 := by
  let ok (m : Dict) := ∀ i x, m[i]? = some x → flatFileRd R c i = x.2
  have aux (rows : Rows) (m : Dict) (hm : ok m)
      (hr : ∀ r ∈ rows, flatFileRd R c r.1 = r.2.2) :
      ok (rows.foldl (fun d r => d.insert r.1 r.2) m) := by
    induction rows generalizing m with
    | nil => exact hm
    | cons r rs ih =>
      refine ih _ ?_ (fun x hx => hr x (List.mem_cons_of_mem _ hx))
      intro i x hx
      rw [Std.HashMap.getElem?_insert] at hx
      split at hx
      · next he =>
        cases hx
        rw [← eq_of_beq he]
        exact hr r List.mem_cons_self
      · exact hm i x hx
  exact aux (canonical R c) {} (by simp [ok]) (flatRowsAt_ids R c _) f v h

/-- Outer none means a miss. Inner none records a conflict. -/
def hit (cache : KeyCache) (R : Rd) (d : Dict) (n c f : Nat) : Option (Option (List Nat)) :=
  match d[f]? with
  | none => none
  | some v =>
    let m := RefreshLabels.labels cache R (fileKey f)
    if m[c]? == m[n]? then some v.2 else none

def entry (cache : KeyCache) (R D : Rd) (d : Dict) (n c f : Nat) : Option (List Nat) :=
  match hit cache R d n c f with
  | some x => x
  | none => flatFileRd D c f

variable {R : Rd} {st : FState} {ob lb : ByteArray}
  (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
  (cache : KeyCache) (hc : cache.Valid R)

include hl I hR hc in
theorem entry_eq (n c : Nat) (hn : R.main.contains n) (hc' : R.main.contains c) (f : Nat) :
    entry cache R R (dictionary (canonical R n)) n c f = flatFileRd R c f := by
  unfold entry hit
  cases hd : (dictionary (canonical R n))[f]? with
  | none => rfl
  | some v =>
    dsimp only
    by_cases h : (RefreshLabels.labels cache R (fileKey f))[c]? == (RefreshLabels.labels cache R (fileKey f))[n]?
    · rw [ite_eq_left h]
      dsimp only
      have hs := RefreshLabels.same_graph cache R (fileKey f)
        (hR.main.symm ▸ I.mainNodup) c n (eq_of_beq h)
      have he : readSnap R c (fileKey f) = readSnap R n (fileKey f) := by
        rw [← SnapshotJoinMemo.reader_eq cache hl I hR hc]
        simp only [readSnap,SnapshotJoinMemo.reader,hc',hn,ite_true,fileKey,
          SnapshotJoinMemo.tableAt_get]
        exact congrArg (fun x : SnapshotJoinMemo.G => FRC.lines x.value) hs
      rw [← dictionary_ok R n f v hd,flatFileRd,flatFileRd,he]
    · rw [ite_eq_right h]

def rows (cache : KeyCache) (R : Rd) (old : SavedRows) (c : Nat) (fs : Files) : Rows :=
  let d := dictionary old.2
  let D := SnapshotJoinMemo.reader cache R
  fs.map fun x => (x.1,x.2,entry cache R D d old.1 c x.1)

def build (cache : KeyCache) (R : Rd) (old : SavedRows) (c : Nat) : SavedRows :=
  (c,rows cache R old c (flatPathsRd (TreeQueryFast.reader cache R) c))

include hl I hR hc in
theorem build_eq (old : SavedRows) (ho : old.2 = canonical R old.1)
    (c : Nat) (hn : R.main.contains old.1) (hc' : R.main.contains c) :
    build cache R old c = (c,canonical R c) := by
  simp only [build,rows,ho,TreeQueryFast.reader_eq,PrefixQuery.paths_eq hl I hR cache hc,
    SnapshotJoinMemo.reader_eq cache hl I hR hc,entry_eq hl I hR cache hc _ _ hn hc',
    flatPathsRd_saved]
  rfl

/-- Only the label fallback completes the metadata and indexes all writers.
Keep this call behind the failed fork and chain checks. -/
@[noinline] def indexed (cache : KeyCache) (R : Rd) (old : SavedRows) (c : Nat) : SavedRows :=
  let k := PublicationIndex.complete cache R
  build k (PublicationIndex.prepare k R) old c

/-- Use the existing chain proof before considering per-file graph labels. -/
def linearOrLabels (cache : KeyCache) (R : Rd) (old : SavedRows) (c : Nat) : SavedRows :=
  match retreat cache R old.1 with
  | some fr =>
    if fr.last == c then ChainRows.build cache R old fr c else indexed cache R old c
  | none => indexed cache R old c

def select (cache : KeyCache) (R : Rd) (old : SavedRows) (c : Nat) : SavedRows :=
  match ForkRows.candidate cache R old.1 with
  | some n =>
    match ForkRows.check cache R old.1 c n with
    | some changed => ForkRows.build cache R old changed c
    | none => linearOrLabels cache R old c
  | none => linearOrLabels cache R old c

include hl I hR hc in
theorem select_eq (old : SavedRows) (ho : old.2 = canonical R old.1)
    (c : Nat) (hn : R.main.contains old.1) (hc' : R.main.contains c) :
    select cache R old c = (c,canonical R c) := by
  have fallback : indexed cache R old c = (c,canonical R c) := by
    have hk := PublicationIndex.valid cache R hc
    unfold indexed
    dsimp only
    rw [PublicationIndex.prepare_eq hR _ hk]
    exact build_eq hl I hR _ hk old ho c hn hc'
  have lin : linearOrLabels cache R old c = (c,canonical R c) := by
    unfold linearOrLabels
    split
    · next fr hf =>
      split
      · next he => exact ChainRows.build_eq hl I hR cache hc old ho fr hf c (eq_of_beq he)
      · exact fallback
    · exact fallback
  unfold select
  split
  · next n _ =>
    split
    · next changed h => exact ForkRows.build_eq hl I hR cache hc old ho changed c n h
    · exact lin
  · exact lin

/-- Direct deltas, checked forks and linear suffixes use the original reader. -/
def advance (cache : KeyCache) (R : Rd) (old : Option SavedRows) : Option SavedRows :=
  match old, R.main.back? with
  | some r, some c =>
    if r.1 == c then some r
    else if R.main[R.main.size - 2]? == some r.1 && cachedDeps cache R c == [r.1] then
      PrefixMemo.advance cache R old
    else if R.main.contains r.1 && R.main.contains c then
      some (select cache R r c)
    else ForkRows.advance cache R old
  | _, _ => ForkRows.advance cache R old

include hl I hR hc in
theorem advance_eq (old : Option SavedRows) (ho : ∀ r, old = some r → r.2 = canonical R r.1) :
    advance cache R old = ForkRows.advance cache R old := by
  have ref := (ForkRows.advance_eq hl I hR cache hc old ho).trans
    ((ChainRows.advance_eq hl I hR cache hc old ho).trans
      ((PrefixMemo.advance_eq hl I hR cache hc old).trans
        (FlatBootReuse.advance_eq hl I hR cache hc old ho)))
  cases old with
  | none => rfl
  | some r =>
    unfold advance
    cases hm : R.main.back? with
    | none => rfl
    | some c =>
      rw [hm,Option.map_some] at ref
      dsimp only
      split
      · next he =>
        rw [ref,← eq_of_beq he,← ho r rfl]
      · split
        · rw [ForkRows.advance_eq hl I hR cache hc _ ho, ChainRows.advance_eq hl I hR cache hc _ ho]
        · split
          · next ok =>
            simp only [Bool.and_eq_true] at ok
            obtain ⟨hn,hlast⟩ := ok
            rw [select_eq hl I hR cache hc r (ho r rfl) c hn hlast,ref]
          · rfl

@[noinline] def produce (cache : KeyCache) (R : Rd) (old : Option SavedRows)
    (_ : Unit) : ByteArray :=
  FlatPacketRefs.encode old (advance cache R old)

include hl I hR hc in
theorem produce_eq (old : Option SavedRows) (ho : ∀ r, old = some r → r.2 = canonical R r.1)
    (u : Unit) : produce cache R old u = ForkRows.produce cache R old u := by
  rw [produce,ForkRows.produce,advance_eq hl I hR cache hc old ho]

#print axioms entry_eq
#print axioms build_eq
#print axioms select_eq
#print axioms advance_eq
#print axioms produce_eq

/-! Count label steps and full flatFileRd requests separately. The latter
include absent inodes and label mismatches. These counts exclude the tree,
the work inside a step or a read, transport and persistence. -/
namespace Work

def labels (cache : KeyCache) (R : Rd) (p : Path) : RefreshLabels.Labels × Nat :=
  let w := Std.HashSet.ofList (R.writers p)
  R.main.toList.foldl (fun z i => (RefreshLabels.push cache R w z.1 i,z.2 + 1)) ({},0)

theorem labels_eq (cache R p) :
    labels cache R p = (RefreshLabels.labels cache R p,R.main.size) := by
  let push := RefreshLabels.push cache R (Std.HashSet.ofList (R.writers p))
  have aux (xs : List Nat) (m : RefreshLabels.Labels) (a : Nat) :
      xs.foldl (fun (z : RefreshLabels.Labels × Nat) i => (push z.1 i,z.2 + 1)) (m,a) =
        (xs.foldl push m,a + xs.length) := by
    induction xs generalizing m a with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons,List.length_cons,ih,Prod.mk.injEq,true_and]
      omega
  simpa only [labels,RefreshLabels.labels,push,Nat.zero_add,Array.length_toList] using aux R.main.toList {} 0

def one (cache : KeyCache) (R D : Rd) (d : Dict) (n c f : Nat) :
    Option (List Nat) × Nat × Nat :=
  match d[f]? with
  | none => (flatFileRd D c f,0,1)
  | some v =>
    let z := labels cache R (fileKey f)
    if z.1[c]? == z.1[n]? then (v.2,z.2,0) else (flatFileRd D c f,z.2,1)

theorem one_eq (cache R D d n c f) :
    one cache R D d n c f = (entry cache R D d n c f,
      if d[f]?.isSome then R.main.size else 0,
      if (hit cache R d n c f).isNone then 1 else 0) := by
  unfold one entry hit
  cases d[f]? with
  | none => rfl
  | some v =>
    simp only [labels_eq]
    by_cases h : (RefreshLabels.labels cache R (fileKey f))[c]? == (RefreshLabels.labels cache R (fileKey f))[n]? <;> simp [h]

def measure (cache : KeyCache) (R D : Rd) (d : Dict) (n c : Nat) :
    Files → Rows × Nat × Nat
  | [] => ([],0,0)
  | x :: xs =>
    let z := one cache R D d n c x.1
    let t := measure cache R D d n c xs
    ((x.1,x.2,z.1)::t.1, t.2.1 + z.2.1, t.2.2 + z.2.2)

theorem rows_work (cache : KeyCache) (R : Rd) (old : SavedRows) (c : Nat) (fs : Files) :
    let d := dictionary old.2
    measure cache R (SnapshotJoinMemo.reader cache R) d old.1 c fs =
      (rows cache R old c fs,
       (fs.filter fun x => d[x.1]?.isSome).length * R.main.size,
       (fs.filter fun x => (hit cache R d old.1 c x.1).isNone).length) := by
  dsimp only [rows]
  induction fs with
  | nil => simp [measure]
  | cons x xs ih =>
    rw [measure,one_eq,ih,List.map_cons,List.filter_cons,List.filter_cons]
    cases (dictionary old.2)[x.1]?.isSome <;>
      cases (hit cache R (dictionary old.2) old.1 c x.1).isNone <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,List.length_cons,Nat.add_zero,Nat.succ_mul]

theorem all_hit (cache : KeyCache) (R : Rd) (old : SavedRows) (c : Nat) (fs : Files)
    (h : ∀ x ∈ fs, (hit cache R (dictionary old.2) old.1 c x.1).isSome) :
    (measure cache R (SnapshotJoinMemo.reader cache R) (dictionary old.2) old.1 c fs).2.2 = 0 := by
  rw [rows_work]
  simp only [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro x hx
  specialize h x hx
  cases he : hit cache R (dictionary old.2) old.1 c x.1 <;> simp [he] at h ⊢

#print axioms labels_eq
#print axioms one_eq
#print axioms rows_work
#print axioms all_hit
end Work
end Mochi.Foot.PublicationRows
