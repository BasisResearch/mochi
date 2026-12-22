import Mochi.Foot.RefreshLabels

/-! Cost semantics for the file history folds in RefreshFrontier.pair.
A row is one SnapshotJoinMemo.step, a join one SnapshotJoinMemo.join.
The weights let us count either separately. These are call counts only.
The cost within a join, tree and line flattening, misses in later views,
admission and fallback are outside this bound. -/
namespace Mochi.Foot.RefreshFrontier.Work
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent
open SnapshotJoinMemo

private def countedFold {α : Type} (step : α → Nat → α × Nat) (xs : List Nat) (a : α) :
    α × Nat :=
  xs.foldl (fun s i => let z := step s.1 i; (z.1, s.2 + z.2)) (a, 0)

private theorem countedFold_eq {α : Type} (step : α → Nat → α × Nat)
    (plain : α → Nat → α) (cost : Nat → Nat)
    (he : ∀ a i, step a i = (plain a i, cost i)) (xs : List Nat) (a : α) :
    countedFold step xs a = (xs.foldl plain a, (xs.map cost).sum) := by
  suffices ∀ b : Nat, xs.foldl (fun (s : α × Nat) i => let z := step s.1 i; (z.1, s.2 + z.2))
      (a, b) = (xs.foldl plain a, b + (xs.map cost).sum) by
    simpa only [countedFold,Nat.zero_add] using this 0
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih =>
    intro b
    simp only [List.foldl_cons,he,List.map_cons,List.sum_cons]
    simp only [he] at ih
    rw [ih,Nat.add_assoc]

private def parents (j : Nat) (R : Rd) (get : Nat → G) : List Nat → G × Nat
  | [] => (empty,0)
  | [d] => (get d,0)
  | d::e::ds =>
    let rest := parents j R get (e::ds)
    (join R.op R.anc (get d) rest.1, rest.2 + j)

private theorem parents_eq (j : Nat) (R : Rd) (get : Nat → G) : ∀ ds,
    parents j R get ds = (merge R get ds, (ds.length - 1) * j)
  | [] => by simp [parents,merge]
  | [_] => by simp [parents,merge]
  | d::e::ds => by
    rw [parents,parents_eq j R get (e::ds),merge]
    simp only [List.length_cons,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]

def charge (r j : Nat) (cache : KeyCache) (R : Rd) (i : Nat) : Nat :=
  r + ((cachedDeps cache R i).length - 1) * j

def budget (r j : Nat) (cache : KeyCache) (R : Rd) : Nat :=
  (R.main.toList.map (charge r j cache R)).sum

private def history (r j : Nat) (cache : KeyCache) (R : Rd) (p : Path) :
    Std.HashMap Nat G × Nat :=
  let writers := Std.HashSet.ofList (R.writers p)
  countedFold (fun m i =>
    let x := parents j R (fun d => m.getD d empty) (cachedDeps cache R i)
    (m.insert i (if writers.contains i then own cache R i p x.1 else x.1), r + x.2))
    R.main.toList {}

private theorem history_eq (r j cache R p) :
    history r j cache R p = (table cache R p, budget r j cache R) := by
  unfold history table budget
  apply countedFold_eq
  intro a i
  simp only [parents_eq,step,charge]

private def documents (r j : Nat) (cache : KeyCache) (R N : Rd) (n h f : Nat) :
    LocalRefreshPair.PairIds × Nat :=
  let p := fileKey f
  let t := history r j cache R p
  let flat := fun i => readFlat N (if R.main.contains i then
    FRC.lines (t.1.getD i empty).value else FRC.empty p).asLines
  let x := flat n
  ((x,if n = h then x else flat h),t.2)

private theorem documents_eq (r j cache R N n h f) :
    documents r j cache R N n h f =
      (LocalRefreshPair.materialShared cache R N n h f, budget r j cache R) := by
  simp only [documents,history_eq,LocalRefreshPair.materialShared]
  by_cases hn : n = h <;> simp only [hn,ite_true,ite_false] <;> rfl

def measured (r j : Nat) (cache : KeyCache) (R N : Rd) (n h : Nat) : (TabI × TabI) × Nat :=
  let fs := files N n
  let gs := files N h
  let t := countedFold (fun (m : Std.HashMap Nat LocalRefreshPair.PairIds) f =>
    let d := documents r j cache R N n h f
    (m.insert f d.1,d.2)) (dedupH (fs ++ gs)) {}
  let left := KeyEnv.buildMap (fun f => t.1[f]?.bind (fun x => x.1)) fs
  let right := KeyEnv.buildMap (fun f => t.1[f]?.bind (fun x => x.2)) gs
  ((⟨n,left⟩,⟨h,right⟩),t.2)

/-- Each inode in either view pays for one pass over main, including all
of its parent joins. The two output maps only project the shared results. -/
theorem measured_eq (r j cache R N n h) :
    measured r j cache R N n h =
      (pair cache R N n h, (files N n ++ files N h).eraseDups.length * budget r j cache R) := by
  have he (xs : List Nat) : countedFold (fun (m : Std.HashMap Nat LocalRefreshPair.PairIds) f =>
      let d := documents r j cache R N n h f
      (m.insert f d.1,d.2)) xs {} =
      (KeyEnv.buildMap (fun f => some (LocalRefreshPair.materialShared cache R N n h f)) xs,
        xs.length * budget r j cache R) := by
    have hc : xs.length * budget r j cache R = (xs.map fun _ => budget r j cache R).sum := by
      induction xs with
      | nil => simp
      | cons i xs ih => simp only [List.length_cons,Nat.add_mul,Nat.one_mul,ih,
          List.map_cons,List.sum_cons,Nat.add_comm]
    rw [hc]
    unfold KeyEnv.buildMap
    apply countedFold_eq
    intro m f
    simp only [documents_eq]
  simp only [measured,he,pair,LocalRefreshPair.build,Agent.dedupH_eq]

theorem rows (cache R N n h) :
    (measured 1 0 cache R N n h).2 =
      (files N n ++ files N h).eraseDups.length * R.main.size := by
  have hc : charge 1 0 cache R = fun _ => 1 := by funext i; simp [charge]
  have length (xs : List Nat) : (xs.map fun _ => 1).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih,Nat.add_comm]
  simp only [measured_eq,budget,hc,length,Array.length_toList]


/-- A fresh preview adds exactly one row and d-1 joins per inode for d
parents. No dependency chain condition is needed. -/
theorem budget_add (r j : Nat) (cache : KeyCache) (R : Rd) (o : CObj)
    (hf : o.id ∉ R.main.toList) :
    budget r j (cache.add o) (PreviewRd.result R o) =
      budget r j cache R + (r + (o.deps.length - 1) * j) := by
  let A := PreviewRd.result R o
  have hm : A.main = R.main.push o.id := rfl
  have hd : cachedDeps (cache.add o) A o.id = o.deps := by
    simp only [cachedDeps,KeyCache.add,Std.HashMap.getElem?_insert,beq_self_eq_true,ite_true]
    rfl
  have old : R.main.toList.map (charge r j (cache.add o) A) =
      R.main.toList.map (charge r j cache R) := by
    apply List.map_congr_left
    intro i hi
    have h : (o.id == i) = false := beq_eq_false_iff_ne.mpr (fun e => hf (e.symm ▸ hi))
    have ho : A.obj i = R.obj i := by
      simp only [A,PreviewRd.result,LandState.afterLand,LandState.objAfter,h,
        Bool.false_eq_true,ite_false]
    simp only [charge,cachedDeps,KeyCache.add,Std.HashMap.getElem?_insert,h,Bool.false_eq_true,
      ite_false,readDeps,ho]
  unfold budget
  rw [hm, Array.toList_push,List.map_append,old,List.sum_append,List.map_singleton,
    List.sum_singleton,charge,hd]

theorem three_heads (cache : KeyCache) (R N : Rd) (o : CObj)
    (hf : o.id ∉ R.main.toList) (hd : o.deps.length = 3) (n : Nat) :
    measured 0 1 (cache.add o) (PreviewRd.result R o) N n o.id =
      (pair (cache.add o) (PreviewRd.result R o) N n o.id,
       (files N n ++ files N o.id).eraseDups.length * (budget 0 1 cache R + 2)) := by
  rw [measured_eq,budget_add _ _ _ _ _ hf,hd]

#print axioms measured_eq
#print axioms rows
#print axioms three_heads

/-- Count full flatFileRd requests in the no-chain table build. The metadata
label scan is separate from these requests. -/
def meteredBuild (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat) : TabI × Nat :=
  let fs := LocalRefreshPair.inodes N i
  let z := countedFold (fun (m : Std.HashMap Nat (List Nat)) f =>
    match RefreshLabels.hit cache R t i f with
    | some ids => (m.insert f ids,0)
    | none =>
      match flatFileRd N i f with
      | some ids => (m.insert f ids,1)
      | none => (m,1)) fs {}
  (⟨i,z.1⟩,z.2)

theorem build_misses (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat)
    (hi : R.main.contains i) (ht : R.main.contains t.c) :
    meteredBuild cache R N t i =
      (RefreshLabels.build cache R N t i,
        ((LocalRefreshPair.inodes N i).filter fun f =>
          (RefreshLabels.hit cache R t i f).isNone).length) := by
  let cost := fun f => if (RefreshLabels.hit cache R t i f).isNone then 1 else 0
  have count (xs : List Nat) : (xs.map cost).sum =
      (xs.filter fun f => (RefreshLabels.hit cache R t i f).isNone).length := by
    induction xs with
    | nil => rfl
    | cons f xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      cases hh : RefreshLabels.hit cache R t i f <;> simp [cost,hh,Nat.add_comm]
  have each (m : Std.HashMap Nat (List Nat)) (f : Nat) :
      (match RefreshLabels.hit cache R t i f with
      | some ids => (m.insert f ids,0)
      | none =>
        match flatFileRd N i f with
        | some ids => (m.insert f ids,1)
        | none => (m,1)) =
      ((match RefreshLabels.lookup cache R N t i f with
        | some ids => m.insert f ids
        | none => m),cost f) := by
    unfold RefreshLabels.lookup cost
    cases RefreshLabels.hit cache R t i f <;> cases flatFileRd N i f <;> rfl
  simp only [meteredBuild,RefreshLabels.build,hi,ht,Bool.and_self,ite_true,KeyEnv.buildMap]
  have h := countedFold_eq _ _ cost each (LocalRefreshPair.inodes N i) {}
  rw [count] at h
  rw [h]
  dsimp only
  congr 3
  funext m f
  cases RefreshLabels.lookup cache R N t i f <;> rfl

#print axioms build_misses
#print axioms RefreshLabels.same_graph
#print axioms RefreshLabels.build_eq

/-! Count only calls to RefreshLabels.push in the no-chain build. The unit
is one main entry visited, regardless of parent count. This excludes work
inside push, writer lookup, tree flattening, flat reads and later fallbacks. -/

private def meteredLabels (cache : KeyCache) (R : Rd) (p : Path) : RefreshLabels.Labels × Nat :=
  let w := Std.HashSet.ofList (R.writers p)
  countedFold (fun m i => (RefreshLabels.push cache R w m i, 1)) R.main.toList {}

private theorem meteredLabels_eq (cache R p) :
    meteredLabels cache R p = (RefreshLabels.labels cache R p, R.main.size) := by
  have ones (xs : List Nat) : (xs.map fun _ => 1).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih,Nat.add_comm]
  unfold meteredLabels RefreshLabels.labels
  rw [← Array.length_toList (xs := R.main), ← ones]
  apply countedFold_eq
  intros
  rfl

def meteredHit (cache : KeyCache) (R : Rd) (t : TabI) (i f : Nat) : Option (List Nat) × Nat :=
  match t.m[f]? with
  | none => (none,0)
  | some ids =>
    let z := meteredLabels cache R (fileKey f)
    (if z.1[i]? == z.1[t.c]? then some ids else none, z.2)

/-- A published row costs one scan even if the labels disagree. -/
theorem meteredHit_eq (cache R t i f) :
    meteredHit cache R t i f = (RefreshLabels.hit cache R t i f,
      if t.m[f]?.isSome then R.main.size else 0) := by
  unfold meteredHit RefreshLabels.hit
  cases t.m[f]? <;> simp only [meteredLabels_eq] <;> rfl

/-- The candidate list is traversed as given, including repeated inodes. -/
def labelCandidates (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat) (fs : List Nat) :
    Std.HashMap Nat (List Nat) × Nat :=
  countedFold (fun m f =>
    let z := meteredHit cache R t i f
    let doc := match z.1 with
      | some ids => some ids
      | none => flatFileRd N i f
    ((match doc with | some ids => m.insert f ids | none => m), z.2)) fs {}

theorem labelCandidates_eq (cache R N t i fs) :
    labelCandidates cache R N t i fs =
      (KeyEnv.buildMap (RefreshLabels.lookup cache R N t i) fs,
        (fs.filter fun f => t.m[f]?.isSome).length * R.main.size) := by
  let cost := fun f : Nat => if t.m[f]?.isSome then R.main.size else 0
  have count (xs : List Nat) : (xs.map cost).sum =
      (xs.filter fun f => t.m[f]?.isSome).length * R.main.size := by
    induction xs with
    | nil => simp
    | cons f xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      unfold cost
      cases t.m[f]? <;> simp [Nat.add_mul,Nat.add_comm]
  rw [← count fs]
  unfold labelCandidates KeyEnv.buildMap
  apply countedFold_eq
  intro m f
  rw [meteredHit_eq]
  unfold RefreshLabels.lookup cost
  cases RefreshLabels.hit cache R t i f <;> cases flatFileRd N i f <;> rfl

theorem labelCandidates_bound (cache R N t i fs) :
    (labelCandidates cache R N t i fs).2 ≤ fs.length * R.main.size := by
  rw [labelCandidates_eq]
  exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)

def labelBuild (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat) : TabI × Nat :=
  if R.main.contains i && R.main.contains t.c then
    let z := labelCandidates cache R N t i (LocalRefreshPair.inodes N i)
    (⟨i,z.1⟩,z.2)
  else (buildFlatTab N i,0)

theorem labelBuild_eq (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat)
    (hi : R.main.contains i) (ht : R.main.contains t.c) :
    labelBuild cache R N t i =
      (RefreshLabels.build cache R N t i,
        ((LocalRefreshPair.inodes N i).filter fun f => t.m[f]?.isSome).length * R.main.size) := by
  simp only [labelBuild,RefreshLabels.build,hi,ht,Bool.and_self,ite_true,labelCandidates_eq]

/-- Zero flat requests forces a published hit for every candidate. Hence
the label scan count attains the full candidate-count times main-size bound. -/
theorem labelBuild_zero_misses (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat)
    (hi : R.main.contains i) (ht : R.main.contains t.c)
    (hz : (meteredBuild cache R N t i).2 = 0) :
    (labelBuild cache R N t i).2 = (LocalRefreshPair.inodes N i).length * R.main.size := by
  rw [build_misses cache R N t i hi ht] at hz
  have noMiss : ((LocalRefreshPair.inodes N i).filter fun f =>
      (RefreshLabels.hit cache R t i f).isNone) = [] := List.length_eq_zero_iff.mp hz
  have allRows : ((LocalRefreshPair.inodes N i).filter fun f => t.m[f]?.isSome) =
      LocalRefreshPair.inodes N i := by
    apply List.filter_eq_self.2
    intro f hf
    cases he : t.m[f]? with
    | some _ => rfl
    | none =>
      have bad : f ∈ (LocalRefreshPair.inodes N i).filter (fun x =>
          (RefreshLabels.hit cache R t i x).isNone) :=
        List.mem_filter.mpr ⟨hf, by simp [RefreshLabels.hit,he]⟩
      rw [noMiss] at bad
      cases bad
  rw [labelBuild_eq cache R N t i hi ht,allRows]

/-- Failure of strict tree flattening produces no candidates. This says
nothing about subsequent lenient scans or reads through an empty table. -/
theorem labelBuild_strict_failure (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat)
    (hi : R.main.contains i) (ht : R.main.contains t.c)
    (hf : TreeK.flatten ⟨(readSnap N i treePath).treeOps.toList⟩ = none) :
    labelBuild cache R N t i = (⟨i,{}⟩,0) ∧ meteredBuild cache R N t i = (⟨i,{}⟩,0) := by
  have he : LocalRefreshPair.inodes N i = [] := by simp [LocalRefreshPair.inodes,hf]
  simp only [labelBuild,meteredBuild,hi,ht,Bool.and_self,ite_true,he]
  exact ⟨rfl,rfl⟩

/-- A failed membership guard goes straight to buildFlatTab. Its file
reads are outside the label counter and the guarded build_misses theorem. -/
theorem labelBuild_fallback (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat)
    (hg : (R.main.contains i && R.main.contains t.c) = false) :
    labelBuild cache R N t i = (buildFlatTab N i,0) ∧
      RefreshLabels.build cache R N t i = buildFlatTab N i := by
  simp only [labelBuild,RefreshLabels.build,hg,Bool.false_eq_true,ite_false,and_self]

#print axioms meteredHit_eq
#print axioms labelCandidates_eq
#print axioms labelCandidates_bound
#print axioms labelBuild_eq
#print axioms labelBuild_zero_misses
#print axioms labelBuild_strict_failure
#print axioms labelBuild_fallback
end Mochi.Foot.RefreshFrontier.Work
