import Mochi.Foot.ColdWriterCache
import Mochi.Foot.FlatBootWarm

/-! Publication-local index. The mapped reader may decode an unindexed object
on every writer lookup. Use the boot metadata plus its missing objects once,
then index one key per nonempty write run, preserving store order. -/
namespace Mochi.Foot.PublicationIndex
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

abbrev Writers := Std.HashMap Path (List ChangeId)

def keys (rs : List (Path × Nat)) : List Path :=
  rs.filterMap fun (p,n) => if n = 0 then none else some p

private theorem skip (p : Path) (n : Nat) (xs : List Path) (s : Std.TreeSet Path compare)
    (h : s.contains p) :
    FState.dedupT (List.replicate n p ++ xs) s = FState.dedupT xs s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,FState.dedupT,h,ite_true,ih]

theorem keys_eq (rs : List (Path × Nat)) (s : Std.TreeSet Path compare) :
    FState.dedupT (keys rs) s = FState.dedupT (expandWriteRuns rs) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨p,n⟩ := r
    cases n with
    | zero => exact ih s
    | succ n =>
      change FState.dedupT (p :: keys rs) s =
        FState.dedupT (List.replicate (n+1) p ++ expandWriteRuns rs) s
      rw [List.replicate_succ,List.cons_append,FState.dedupT,FState.dedupT]
      split
      · next h => rw [skip _ _ _ _ h, ih]
      · rw [skip _ _ _ _ (by simp), ih]

def step (cache : KeyCache) (R : Rd) (i : ChangeId) (m : Writers) : Writers :=
  match readKeysCache R.obj cache i with
  | none => m
  | some k => (FState.dedupT (keys k.writes) ∅).foldl
      (fun m p => m.insert p (i :: m.getD p [])) m

@[noinline] def prepare (cache : KeyCache) (R : Rd) : Rd :=
  let w := R.storeOrder.toList.foldr (step cache R) {}
  {R with writers := fun p => w.getD p []}

theorem prepare_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : prepare cache R = R := by
  have he : step cache R = ColdWriterCache.step cache R := by
    funext i m
    simp only [step,ColdWriterCache.step,keys_eq]
    rfl
  rw [prepare,he]
  exact ColdWriterCache.prepare_eq hR cache hc

def complete (cache : KeyCache) (R : Rd) : KeyCache :=
  FlatBootWarm.fill R.obj R.storeOrder.toList cache

theorem valid (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    (complete cache R).Valid R := by
  intro i k hk
  have e := congrFun ((FlatBootWarm.fill_reads R.obj R.storeOrder.toList cache).trans
    (KeyCache.read_eq cache R hc)) i
  change readKeysCache R.obj (complete cache R) i = _ at e
  simp only [readKeysCache,hk,Option.some_or] at e
  exact Option.map_eq_some_iff.mp e.symm

/-- Count the keys supplied to the deduplicator, including duplicates
between runs. A million consecutive writes of one path supply one key. -/
theorem keys_bound (rs : List (Path × Nat)) :
    (keys rs).length ≤ rs.length ∧ (keys rs).length ≤ (expandWriteRuns rs).length := by
  induction rs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons r rs ih =>
    obtain ⟨p,n⟩ := r
    unfold keys expandWriteRuns at *
    dsimp only at ih
    cases n <;> simp only [List.filterMap_cons,List.flatMap_cons,List.length_append,
      List.length_replicate,List.length_cons,Nat.succ_ne_zero,ite_false,ite_true] <;> omega

def metered (get : Nat → Option CObj) (cache : KeyCache) : List Nat → KeyCache × Nat
  | [] => (cache,0)
  | i :: is =>
    let charge := if cache.entries[i]?.isSome then 0 else 1
    let z := metered get (FlatBootWarm.fillOne get cache i) is
    (z.1,charge + z.2)

theorem metered_eq (get : Nat → Option CObj) (cache : KeyCache) (xs : List Nat)
    (hn : xs.Nodup) :
    metered get cache xs = (FlatBootWarm.fill get xs cache,
      (xs.filter fun i => cache.entries[i]?.isNone).length) := by
  induction xs generalizing cache with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hn
    have same : (is.filter fun j => (FlatBootWarm.fillOne get cache i).entries[j]?.isNone) =
        (is.filter fun j => cache.entries[j]?.isNone) := by
      apply List.filter_congr
      intro j hj
      have ne : i ≠ j := fun e => hi (e ▸ hj)
      unfold FlatBootWarm.fillOne
      cases cache.entries[i]? <;> cases get i <;> simp [Std.HashMap.getElem?_insert,ne]
    rw [metered,ih _ hd]
    dsimp only
    rw [same,List.filter_cons]
    cases cache.entries[i]? <;> simp [FlatBootWarm.fill,Nat.add_comm]

theorem complete_work {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) :
    metered R.obj cache R.storeOrder.toList = (complete cache R,
      (R.storeOrder.toList.filter fun i => cache.entries[i]?.isNone).length) :=
  metered_eq _ _ _ (hR.storeOrder.symm ▸ I.ordNodup)


/-- Every submitted object has a key entry after completion. Consequently
the writer fold and the main history label scans need no object fallback. -/
theorem covered {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (i : Nat) (hi : i ∈ R.storeOrder.toList) :
    (complete cache R).entries[i]?.isSome := by
  obtain ⟨o,ho⟩ := FState.get_of_contains ((I.ordMem i).mp (hR.storeOrder ▸ hi))
  have hi' := (hR.obj i).trans ho
  have aux (xs : List Nat) (k : KeyCache) (h : i ∈ xs ∨ k.entries[i]?.isSome) :
      (FlatBootWarm.fill R.obj xs k).entries[i]?.isSome := by
    induction xs generalizing k with
    | nil => exact h.resolve_left (by simp)
    | cons j xs ih =>
      apply ih
      by_cases e : i = j
      · subst j
        right
        unfold FlatBootWarm.fillOne
        cases hm : k.entries[i]? <;> simp [hi',hm]
      · simp only [List.mem_cons,e,false_or] at h
        refine h.imp_right ?_
        intro present
        unfold FlatBootWarm.fillOne
        cases k.entries[j]? <;> cases R.obj j <;>
          simp [Std.HashMap.getElem?_insert,Ne.symm e,present]
  exact aux _ cache (.inl hi)

#print axioms covered

#print axioms complete_work
#print axioms keys_eq
#print axioms prepare_eq
#print axioms valid
#print axioms keys_bound
#print axioms metered_eq
end Mochi.Foot.PublicationIndex
