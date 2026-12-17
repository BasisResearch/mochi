import Mochi.Foot.SnapshotPrefix

/-! Persistent tree histories carry the seen-ID invariant from construction.
Equal ID sequences need no repeated tree join; prefix lookups retain exactly
the original ordered operations and hash set, including malformed inputs. -/
set_option maxHeartbeats 2000000
namespace Mochi.Foot.TreeJoinMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

structure G where
  rev : List Tree.Op
  has : Std.HashSet Nat
  ok : ∀ o ∈ rev, has.contains o.id = true

def empty : G := ⟨[],{},by simp⟩

def pair (s : G) : Array Tree.Op × Std.HashSet Nat := (s.rev.reverse.toArray,s.has)
def value (s : G) : FRC := .tree (pair s).1 (pair s).2

def put (s : G) (o : Tree.Op) : G :=
  if s.has.contains o.id then s else
    ⟨o::s.rev,s.has.insert o.id,by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · simp [s.ok x hx]⟩

def rawStep (s : Array Tree.Op × Std.HashSet Nat) (o : Tree.Op) :
    Array Tree.Op × Std.HashSet Nat :=
  if s.2.contains o.id then s else (s.1.push o,s.2.insert o.id)

theorem pair_put (s : G) (o : Tree.Op) : pair (put s o) = rawStep (pair s) o := by
  by_cases h : s.has.contains o.id = true <;> simp [put,pair,rawStep,h,List.reverse_cons]

theorem fold_pair (xs : List Tree.Op) (s : G) :
    pair (xs.foldl put s) = xs.foldl rawStep (pair s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons o xs ih =>
    simp only [List.foldl_cons]
    rw [ih,pair_put]

def apply (xs : Array Tree.Op) (s : G) : G := xs.toList.foldl put s

theorem apply_value (xs : Array Tree.Op) (s : G) :
    value (apply xs s) = FRC.applyTree xs (value s) := by
  unfold apply value
  rw [fold_pair]
  simp only [FRC.applyTree,value,← Array.foldl_toList]
  rfl

theorem list_value (xs : List Tree.Op) (s : G) :
    value (xs.foldl put s) = FRC.applyTree xs.toArray (value s) := by
  simpa [apply] using apply_value xs.toArray s

theorem apply_seen (xs : List Tree.Op) (s : G)
    (h : ∀ o ∈ xs, s.has.contains o.id = true) : xs.foldl put s = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons o xs ih =>
    rw [List.foldl_cons]
    have hp : put s o = s := by simp [put,h o List.mem_cons_self]
    rw [hp]
    exact ih s (fun x hx => h x (List.mem_cons_of_mem o hx))

def sameIds : List Tree.Op → List Tree.Op → Bool
  | [],[] => true
  | a::as,b::bs => a.id == b.id && sameIds as bs
  | _,_ => false

theorem sameIds_eq (as bs : List Tree.Op) :
    sameIds as bs = (as.map (·.id) == bs.map (·.id)) := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih => cases bs <;> simp [sameIds,ih]

def same (a b : G) : Bool :=
  withPtrEq a.rev b.rev (fun _ => sameIds a.rev b.rev)
    (fun h => by rw [h,sameIds_eq]; exact beq_self_eq_true _)

theorem same_eq (a b : G) : same a b = (a.rev.map (·.id) == b.rev.map (·.id)) :=
  sameIds_eq a.rev b.rev

def join (a b : G) : G := if same a b then a else b.rev.reverse.foldl put a

theorem join_eq (a b : G) : value (join a b) = FRC.applyTree (value b).treeOps (value a) := by
  change value (join a b) = FRC.applyTree b.rev.reverse.toArray (value a)
  have hv := list_value b.rev.reverse a
  unfold join
  split
  · next hs =>
    rw [same_eq] at hs
    have he : a.rev.map (·.id) = b.rev.map (·.id) := eq_of_beq hs
    have ha : b.rev.reverse.foldl put a = a := apply_seen _ _ (by
      intro op hop
      have hm : op.id ∈ a.rev.map (·.id) := by
        rw [he]
        exact List.mem_map.mpr ⟨op,List.mem_reverse.mp hop,rfl⟩
      obtain ⟨old,hm,hi⟩ := List.mem_map.mp hm
      rw [← hi]
      exact a.ok old hm)
    rw [← hv,ha]
  · exact hv

def merge (get : Nat → G) : List Nat → G
  | [] => empty
  | [d] => get d
  | d::e::ds => join (get d) (merge get (e::ds))

theorem merge_eq (R : Rd) (get : Nat → G) : ∀ ds,
    value (merge get ds) = snapshotMerge R [] (fun d => value (get d)) ds
  | [] => rfl
  | [_] => rfl
  | d::e::ds => by
    rw [merge,snapshotMerge,← merge_eq R get (e::ds)]
    simp only [snapshotJoin,join_eq]

def step (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (writers : Std.HashSet Nat)
    (m : Std.HashMap Nat G) (i : Nat) : Std.HashMap Nat G :=
  let x := merge (fun d => m.getD d empty) (cachedDeps cache R i)
  m.insert i (if writers.contains i then apply (get i) x else x)

theorem step_rel (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op)
    (writers : Std.HashSet Nat) (m : Std.HashMap Nat G) (old : Std.HashMap Nat FRC)
    (h : ∀ j, value (m.getD j empty) = old.getD j (FRC.empty [])) (i : Nat) :
    ∀ j, value ((step cache R get writers m i).getD j empty) =
      (LandTreeMemo.step cache R get [] writers old i).getD j (FRC.empty []) := by
  intro j
  unfold step LandTreeMemo.step
  simp only [Std.HashMap.getD_insert]
  by_cases hij : i = j
  · subst j
    simp only [beq_self_eq_true,ite_true]
    have hx := merge_eq R (fun d => m.getD d empty) (cachedDeps cache R i)
    have he : (fun d => value (m.getD d empty)) = fun d => old.getD d (FRC.empty []) := funext h
    rw [he] at hx
    cases hw : writers.contains i <;> simp only [hw,Bool.false_eq_true,ite_false,ite_true,
      apply_value,LandTreeMemo.own,hx]
  · simp only [beq_eq_false_iff_ne.mpr hij,Bool.false_eq_true,ite_false,h j]

theorem fold_rel (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op)
    (writers : Std.HashSet Nat) (xs : List Nat) (m : Std.HashMap Nat G) (old : Std.HashMap Nat FRC)
    (h : ∀ j, value (m.getD j empty) = old.getD j (FRC.empty [])) :
    ∀ j, value ((xs.foldl (step cache R get writers) m).getD j empty) =
      (xs.foldl (LandTreeMemo.step cache R get [] writers) old).getD j (FRC.empty []) := by
  induction xs generalizing m old with
  | nil => exact h
  | cons i xs ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (step_rel cache R get writers m old h i)

def table (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (i : Nat) : Std.HashMap Nat G :=
  (SnapshotPrefix.through R.main.toList i).foldl
    (step cache R get (Std.HashSet.ofList (R.writers []))) {}

theorem table_get (cache : KeyCache) (R : Rd) (get : Nat → Array Tree.Op) (i : Nat) :
    value ((table cache R get i).getD i empty) =
      (SnapshotPrefix.table cache R get [] i).getD i (FRC.empty []) := by
  exact fold_rel cache R get (Std.HashSet.ofList (R.writers []))
    (SnapshotPrefix.through R.main.toList i) {} {} (fun j => by simp [empty,value,pair,FRC.empty]) i

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := snapshotTreeReader cache R
  let memo := LandTreeMemo.ops Q
  let get := LandTreeMemo.lookup Q memo
  let root := Thunk.mk fun _ => LandTreeMemo.head Q get
  {R with
    head := fun p => if p = treePath then root.get else R.head p
    snap := fun i p => if R.main.contains i then
      match p with
      | [] => value ((table cache R get i).getD i empty)
      | _::_ => (SnapshotPrefix.table cache R get p i).getD i (FRC.empty p)
    else R.snap i p}

theorem reader_eq (cache : KeyCache) (R : Rd) : reader cache R = SnapshotPrefix.reader cache R := by
  unfold reader SnapshotPrefix.reader
  simp only [table_get]
  congr 1
  funext i p
  cases p <;> rfl

theorem reader_sound (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) :
    reader cache R = R := by
  rw [reader_eq]
  exact SnapshotPrefix.reader_eq cache hl I hR hc

#print axioms pair_put
#print axioms fold_pair
#print axioms apply_value
#print axioms list_value
#print axioms apply_seen
#print axioms sameIds_eq
#print axioms same_eq
#print axioms join_eq
#print axioms merge_eq
#print axioms step_rel
#print axioms fold_rel
#print axioms table_get
#print axioms reader_eq
#print axioms reader_sound
end Mochi.Foot.TreeJoinMemo
