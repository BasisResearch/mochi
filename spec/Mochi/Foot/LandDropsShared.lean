import Mochi.Foot.ReplyKeys

/-! One compact history scan for a native landing's dropped-file checks.
Only one ancestor query is retained across files; other queries are local
lazy values, so sharing does not retain every historical ancestor set. -/
namespace Mochi.Foot.LandDrops
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

abbrev Query := Nat × Option (Std.HashSet Nat)

structure Row where
  id : Nat
  onMain : Bool
  written : Std.HashSet Path
  removed : Std.HashSet Nat
  resolved : Std.HashSet String

def rowOf (main : Std.HashSet Nat) (c : Change Mochi.Impl.R) : Row :=
  ⟨c.id,main.contains c.id,Std.HashSet.ofList c.writes,
    Std.HashSet.ofList (rmInodes c),Std.HashSet.ofList (resolvedIds c)⟩

def wanted (r : Row) (f : Nat) : Bool :=
  r.onMain && (r.removed.contains f || r.resolved.contains s!"F{f}")

theorem wanted_eq (main : Std.HashSet Nat) (c : Change Mochi.Impl.R) (f : Nat) :
    wanted (rowOf main c) f =
      (main.contains c.id && (removesB c f || (resolvedIds c).contains s!"F{f}")) := by
  simp only [wanted,rowOf,removesB_eq_rm,Std.HashSet.contains_ofList,List.contains_eq_mem]

@[noinline] def pastThunk (adj : Std.HashMap Nat (List Nat)) (fuel id : Nat) : Thunk Query :=
  Thunk.mk fun _ => sidePast adj fuel id

structure Data where
  edges : List (Nat × Nat)
  adj : Std.HashMap Nat (List Nat)
  fuel : Nat
  tag : Nat
  cached : Thunk Query
  rows : List Row

@[noinline] def rowsFor (main : Std.HashSet Nat) (R : Rd) : List Row :=
  ReplyRd.scan R fun c => some (rowOf main c)

@[noinline] def prepare (R : Rd) : Data :=
  let es := ReplyRd.edges R
  let adj := adjOf es
  let fuel := R.storeOrder.size+1
  let tag := R.main.back?.getD 0
  let main := Std.HashSet.ofList R.main.toList
  ⟨es,adj,fuel,tag,pastThunk adj fuel tag,rowsFor main R⟩

theorem edges_spec (R : Rd) : (prepare R).edges = ReplyRd.edges R := rfl

theorem rows_spec (R : Rd) :
    (prepare R).rows = (ReplyRd.store R).map (rowOf (Std.HashSet.ofList R.main.toList)) := by
  change (ReplyRd.scan R fun c => some (rowOf (Std.HashSet.ofList R.main.toList) c)) = _
  rw [ReplyRd.scan_eq]
  generalize ReplyRd.store R = xs
  induction xs with
  | nil => rfl
  | cons c cs ih => simp only [List.filterMap_cons,List.map_cons,ih]

def query (D : Data) (id : Nat) : Thunk Query :=
  if D.tag == id then D.cached else pastThunk D.adj D.fuel id

theorem query_get (R : Rd) (id : Nat) :
    (query (prepare R) id).get =
      sidePast (adjOf (ReplyRd.edges R)) (R.storeOrder.size+1) id := by
  by_cases h : R.main.back?.getD 0 = id
  · simp [query,prepare,pastThunk,h]
    rfl
  · simp [query,prepare,pastThunk,h]
    rfl

def queries (D : Data) (f : Nat) : List (Thunk Query) :=
  D.rows.filterMap fun r => if wanted r f then some (query D r.id) else none

theorem queries_values (R : Rd) (f : Nat) :
    ((queries (prepare R) f).map fun q => q.get) = ReplyRd.droppedQueries R f := by
  unfold queries
  rw [rows_spec,List.filterMap_map,List.map_filterMap]
  unfold ReplyRd.droppedQueries
  dsimp only
  rw [ReplyRd.scan_eq,List.map_filterMap]
  congr 1
  funext c
  simp only [Function.comp_def,wanted_eq]
  split <;> simp only [Option.map_some,Option.map_none,query_get,rowOf]

theorem queries_any (R : Rd) (f id : Nat) :
    ((queries (prepare R) f).reverse.any fun q => sideHas (ReplyRd.edges R) q.get id) =
      ((ReplyRd.droppedQueries R f).any fun q => sideHas (ReplyRd.edges R) q id) := by
  rw [←queries_values]
  simp only [List.any_reverse,List.any_map,Function.comp_def]

@[noinline] def byData (D : Data) (f : Nat) : List ChangeId :=
  let qs := (queries D f).reverse
  let key := fileKey f
  D.rows.filterMap fun r =>
    if r.onMain && r.written.contains key && !(qs.any fun q => sideHas D.edges q.get r.id)
    then some r.id else none

theorem byData_eq (R : Rd) (f : Nat) : byData (prepare R) f = ReplyRd.droppedBy R f := by
  rw [←ReplyRd.droppedByCached_eq]
  unfold byData
  rw [edges_spec]
  simp only [queries_any]
  rw [rows_spec,List.filterMap_map]
  unfold ReplyRd.droppedByCached
  rw [ReplyRd.scan_eq]
  congr 1
  funext c
  simp only [Function.comp_def,rowOf,Std.HashSet.contains_ofList,List.contains_eq_mem]

@[noinline] def onTargets (R : Rd) : List Nat → List (Nat × List ChangeId)
  | [] => []
  | f :: fs =>
    let D := prepare R
    (f :: fs).filterMap fun f => match byData D f with
      | [] => none
      | cs => some (f,cs)

theorem onTargets_eq (R : Rd) (fs : List Nat) :
    onTargets R fs = fs.filterMap (fun f => match ReplyRd.droppedBy R f with
      | [] => none | cs => some (f,cs)) := by
  cases fs with
  | nil => rfl
  | cons f fs => simp only [onTargets,byData_eq]

@[noinline] def targetFilter (tree : List Tree.Op) (fs : List Nat) : List Nat :=
  fs.filter fun f => Mochi.Impl.TreeK.placeOf tree f == some none

theorem targetFilter_eq (s : Mochi.Forge.Repo.Src) (fs : List Nat) :
    targetFilter s.tree fs = fs.filter (gone s) := rfl

@[noinline] def targets (R : Rd) : List Nat → List Nat
  | [] => []
  | fs@(_ :: _) => targetFilter (R.head treePath).treeOps.toList fs

theorem targets_eq (R : Rd) (fs : List Nat) :
    targets R fs = fs.filter (fun f => gone (ReplyRd.src R []) f) := by
  cases fs <;> rfl

def on (cache : KeyCache) (R : Rd) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  onTargets R (targets R (ReplyRd.writtenKeys cache R q))

theorem on_eq (cache : KeyCache) (R : Rd) (q : Nat → Bool) :
    on cache R q = ReplyRd.droppedOnKeys cache R q := by
  rw [on,targets_eq,onTargets_eq,List.filterMap_filter]
  rfl

def own (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) : List (Nat × List ChangeId) :=
  let written := Std.HashSet.ofList c.writes
  let removed := Std.HashSet.ofList (rmInodes c)
  on cache R fun f => written.contains (fileKey f) || removed.contains f

theorem own_eq (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) :
    own cache R c = ReplyRd.droppedOwnKeys cache R c := by
  unfold own ReplyRd.droppedOwnKeys
  rw [on_eq]

end Mochi.Foot.LandDrops
