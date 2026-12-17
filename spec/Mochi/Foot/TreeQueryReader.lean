import Mochi.Foot.TreePastIndex
import Mochi.Foot.TreePastGroupsUse
import Mochi.Foot.ColdRowsShared
import Mochi.Foot.LandTreeMemo

/-! Shared directory-query preparation for local commands. The compact reader
is observational: it preserves the queries proved in TreeReadMap, rather than
claiming that its shortened predecessor lists are an Rd.Agrees reader. -/
namespace Mochi.Foot.TreeQueryReader
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

/-- Rd promises snapshots only on main. Give the unused domain an explicit
empty value so the observational certificate has no hidden premise there. -/
def known (R : Rd) : Rd :=
  {R with snap := fun i p => if R.main.contains i then R.snap i p else FRC.empty p}

theorem known_agrees {R : Rd} {st : FState} (hR : R.Agrees st) : (known R).Agrees st := by
  refine {hR with snap := ?_}
  intro i hi p
  have hm : R.main.contains i = true := by simpa [hR.main] using hi
  simpa only [known,hm,ite_true] using hR.snap i hi p

theorem known_keys (cache : KeyCache) {R : Rd} (hc : cache.Valid R) : cache.Valid (known R) := hc

theorem known_safe {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    TreePastSafe.ReadsSafe (TreePastIndex.index R) st.nextId (known R) := by
  refine ⟨TreePastIndex.head_safe I hR,?_⟩
  intro i
  by_cases hi : R.main.contains i = true
  · simpa only [known,hi,ite_true,treePath] using TreePastIndex.snap_safe I hR (by simpa [hR.main] using hi)
  · simp only [known,hi,ite_false]
    intro x hx
    cases hx

def tops (Q : Rd) (index : Std.HashMap Nat Tree.Inode)
    (ids : Std.HashMap Nat (List Nat)) (i : Nat) : Array Tree.Op :=
  match Q.obj i with
  | some o =>
    match atKey o.edits [] with
    | [] => #[]
    | e::es =>
      (TreePastSafe.expand index
        (sortIds (((Q.anc i).getD {}).toList.flatMap (cachedTreeIds Q ids)))
        (e::es)).toArray
  | none => #[]

theorem tops_eq (Q : Rd) (index : Std.HashMap Nat Tree.Inode)
    (ids : Std.HashMap Nat (List Nat)) (i : Nat) :
    tops Q index ids i = (cachedTops Q ids i).map (TreePastSafe.retain index) := by
  unfold tops cachedTops
  cases ho : Q.obj i with
  | none => simp only [ho,Array.map_empty]
  | some o =>
    simp only [ho]
    cases he : atKey o.edits [] with
    | nil =>
      simp only [he]
      split <;> simp only [treeExp,Array.map_empty]
    | cons e es =>
      simp only [he]
      split
      · simp only [TreePastSafe.expand_eq,List.map_toArray]
      · next hb =>
        have hn := atKey_nil_of_noTree (Bool.eq_false_iff.mpr hb)
        rw [he] at hn
        cases hn

@[noinline] def ops (Q : Rd) : Thunk (Std.HashMap Nat (Thunk (Array Tree.Op))) := Thunk.mk fun _ =>
  let index := TreePastIndex.index Q
  let ids := treeIdsCache Q
  KeyEnv.buildMap (fun i => some (Thunk.mk fun _ => tops Q index ids i)) Q.main.toList

def lookup (Q : Rd) (memo : Thunk (Std.HashMap Nat (Thunk (Array Tree.Op)))) (i : Nat) : Array Tree.Op :=
  match memo.get[i]? with
  | some t => t.get
  | none => tops Q (TreePastIndex.index Q) (treeIdsCache Q) i

theorem lookup_eq (Q : Rd) : lookup Q (ops Q) =
    fun i => (topsOf Q i).map (TreePastSafe.retain (TreePastIndex.index Q)) := by
  funext i
  let get := fun i => some (Thunk.mk fun _ => tops Q (TreePastIndex.index Q) (treeIdsCache Q) i)
  let memo := KeyEnv.buildMap get Q.main.toList
  have h := KeyEnv.buildMap_inv get Q.main.toList {} (fun _ => .inl (by simp)) i
  change memo[i]? = none ∨ memo[i]? = get i at h
  change (match memo[i]? with
    | some t => t.get
    | none => tops Q (TreePastIndex.index Q) (treeIdsCache Q) i) = _
  rcases h with h | h
  · rw [h,tops_eq,cachedTops_eq]
  · rw [h]
    exact (tops_eq Q _ _ i).trans (congrArg (fun x : Array Tree.Op => x.map _) (congrFun (cachedTops_eq Q) i))

theorem head_map (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (Q : Rd) (get : Nat → Array Tree.Op) :
    LandTreeMemo.head Q (fun i => (get i).map g) = TreePastCut.frc g (LandTreeMemo.head Q get) := by
  unfold LandTreeMemo.head
  rw [← Array.foldl_toList,← Array.foldl_toList]
  have aux (xs : List Nat) (x : FRC) :
      xs.foldl (fun h i => if (Std.HashSet.ofList (Q.writers [])).contains i then
        FRC.applyTree ((get i).map g) h else h) (TreePastCut.frc g x) =
      TreePastCut.frc g (xs.foldl (fun h i => if (Std.HashSet.ofList (Q.writers [])).contains i then
        FRC.applyTree (get i) h else h) x) := by
    induction xs generalizing x with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons]
      split
      · rw [← TreePastCut.frc_applyTree g hid]
        exact ih _
      · exact ih _
  simpa only [TreePastCut.frc_empty] using aux Q.main.toList (FRC.empty [])

theorem merge_map (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (R : Rd) (p : Path) (get : Nat → FRC) (ds : List Nat) :
    snapshotMerge R p (fun i => TreeReadMap.mapKey g p (get i)) ds =
      TreeReadMap.mapKey g p (snapshotMerge R p get ds) := by
  induction ds with
  | nil => cases p <;> simp [snapshotMerge,TreeReadMap.mapKey,TreePastCut.frc_empty]
  | cons i ds ih =>
    cases ds with
    | nil => rfl
    | cons j ds =>
      simp only [snapshotMerge,ih]
      cases p with
      | nil => simp only [TreeReadMap.mapKey,snapshotJoin,TreePastCut.frc_treeOps,TreePastCut.frc_applyTree g hid]
      | cons k ks => rfl

theorem own_map (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (i : Nat) (p : Path) (x : FRC) :
    LandTreeMemo.own cache R (fun i => (get i).map g) i p (TreeReadMap.mapKey g p x) =
      TreeReadMap.mapKey g p (LandTreeMemo.own cache R get i p x) := by
  cases p with
  | nil => exact (TreePastCut.frc_applyTree g hid (get i) x).symm
  | cons k ks => rfl

theorem table_get (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (p : Path) (i : Nat) :
    (LandTreeMemo.table cache R (fun i => (get i).map g) p).getD i (FRC.empty p) =
      TreeReadMap.mapKey g p ((LandTreeMemo.table cache R get p).getD i (FRC.empty p)) := by
  have aux (xs : List Nat) (a b : Std.HashMap Nat FRC)
      (H : ∀ j, a.getD j (FRC.empty p) = TreeReadMap.mapKey g p (b.getD j (FRC.empty p))) :
      ∀ j, (xs.foldl (LandTreeMemo.step cache R (fun i => (get i).map g) p (Std.HashSet.ofList (R.writers p))) a).getD j (FRC.empty p) =
        TreeReadMap.mapKey g p ((xs.foldl (LandTreeMemo.step cache R get p (Std.HashSet.ofList (R.writers p))) b).getD j (FRC.empty p)) := by
    induction xs generalizing a b with
    | nil => exact H
    | cons c xs ih =>
      simp only [List.foldl_cons]
      apply ih
      intro j
      unfold LandTreeMemo.step
      rw [funext H,merge_map g hid]
      simp only [Std.HashMap.getD_insert]
      split
      · split
        · exact own_map g hid cache R get c p _
        · rfl
      · exact H j
  apply aux R.main.toList {} {}
  intro j
  cases p <;> simp [TreeReadMap.mapKey,TreePastCut.frc_empty]

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := snapshotTreeReader cache R
  let memo := ops Q
  let get := lookup Q memo
  let root := Thunk.mk fun _ => LandTreeMemo.head Q get
  {R with
    head := fun p => if p = treePath then root.get else R.head p
    snap := fun i p => if R.main.contains i then
      (LandTreeMemo.table cache R get p).getD i (FRC.empty p) else FRC.empty p}

theorem reader_eq (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) :
    reader cache R = TreeReadMap.reader (TreePastSafe.retain (TreePastIndex.index R)) (known R) := by
  let g := TreePastSafe.retain (TreePastIndex.index R)
  have he : lookup (snapshotTreeReader cache R) (ops (snapshotTreeReader cache R)) =
      fun i => (topsOf (snapshotTreeReader cache R) i).map g := by
    rw [lookup_eq,snapshotTreeReader_eq cache R hc,TreePastIndex.index_treeObjects]
  have hh : LandTreeMemo.head (snapshotTreeReader cache R) (topsOf (snapshotTreeReader cache R)) = R.head [] := by
    rw [LandTreeMemo.head_eq _ _ rfl,snapshotTreeReader_eq cache R hc,head_treeObjects]
    exact (headSelected_eq hl I hR.main hR.obj hR.op hR.anc hR.writers []).trans (hR.head []).symm
  have ht (p : Path) (i : Nat) (hi : R.main.contains i = true) :
      (LandTreeMemo.table cache R (topsOf (snapshotTreeReader cache R)) p).getD i (FRC.empty p) = R.snap i p := by
    rw [LandTreeMemo.table_eq cache R _ rfl,snapshotMapKeys_eq hl I hR cache hc,
      frozen_load hl I p i]
    exact (hR.snap i (by simpa [hR.main] using hi) p).symm
  have hhead : (fun p => if p = treePath then
      LandTreeMemo.head (snapshotTreeReader cache R) (fun i => (topsOf (snapshotTreeReader cache R) i).map g) else R.head p) =
      TreeReadMap.get g R.head := by
    funext p
    cases p with
    | nil => simp only [treePath,ite_true,head_map g (TreePastSafe.retain_id _),hh,TreeReadMap.get]
    | cons k ks => rfl
  have hs : (fun i p => if R.main.contains i then
      (LandTreeMemo.table cache R (fun i => (topsOf (snapshotTreeReader cache R) i).map g) p).getD i (FRC.empty p) else FRC.empty p) =
      fun i => TreeReadMap.get g ((known R).snap i) := by
    funext i p
    rw [TreeReadMap.get_at]
    by_cases hi : R.main.contains i = true
    · simp only [hi,ite_true,known,table_get g (TreePastSafe.retain_id _),ht p i hi]
    · simp only [hi,ite_false,known]
      cases p <;> simp [TreeReadMap.mapKey,TreePastCut.frc_empty]
  unfold reader
  simp only [he,Thunk.get,hhead,hs,TreeReadMap.reader,known]
  rfl

#print axioms reader_eq
end Mochi.Foot.TreeQueryReader
