import Mochi.Foot.ConflictsMeta
import Mochi.Foot.ConflictsCold
import Mochi.Foot.IndexedPlan

/-! The mapped counter is the old inode maximum. Conflict replies retain only
compact metadata and use the same loaded-state invariant as the old plan. -/
set_option autoImplicit false

namespace Mochi.Foot.ConflictsBound
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def usedIds (e : CEdit) : List Nat :=
  match e with
  | .tree i r => [i] ++ (match r with
    | .mk p _ _ => match p with | .inode d => [d] | .root => []
    | .mv f p _ => f :: (match p with | .inode d => [d] | .root => [])
    | .rm f => [f]
    | .chmod f p _ _ => f :: (match p with | .inode d => [d] | .root => []))
  | .line _ _ i _ => [i]

theorem editMax_ids (e : CEdit) (m : Nat) :
    BlameF.editMax m e = (usedIds e).foldl max m := by
  cases e with
  | tree i r =>
    cases r with
    | mk p n k => cases p <;>
        simp [BlameF.editMax, BuiltBase.editIds, Thin.thinEdit, usedIds,
          Tree.Op.inode, Tree.Op.effect, Nat.max_assoc]
    | mv f p n => cases p <;>
        simp [BlameF.editMax, BuiltBase.editIds, Thin.thinEdit, usedIds,
          Tree.Op.inode, Tree.Op.effect, Nat.max_assoc]
    | chmod f p n k => cases p <;>
        simp [BlameF.editMax, BuiltBase.editIds, Thin.thinEdit, usedIds,
          Tree.Op.inode, Tree.Op.effect, Nat.max_assoc]
    | rm f =>
        simp [BlameF.editMax, BuiltBase.editIds, Thin.thinEdit, usedIds,
          Tree.Op.inode, Tree.Op.effect]
  | line k ks i r =>
    simp [BlameF.editMax, BuiltBase.editIds, Thin.thinEdit, usedIds]

theorem changeMax_ids (o : CObj) (m : Nat) :
    o.edits.foldl BlameF.editMax m = (FState.idsOf o).foldl max m := by
  change o.edits.foldl BlameF.editMax m = (o.edits.flatMap usedIds).foldl max m
  rw [List.foldl_flatMap]
  apply congrArg (fun step => o.edits.foldl step m)
  funext acc e
  exact editMax_ids e acc

theorem nextId_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) :
    R.nextId = BuiltBase.nidOf (ReplyRd.store R) := by
  rw [show ReplyRd.store R = readStore R from rfl, ← RefreshRd.nidRead_eq,
    h.nextId, I.nextId]
  unfold RefreshRd.nidRead FState.allUsed
  rw [h.storeOrder]
  simp only [List.foldl_flatMap]
  congr 2
  funext m i
  rw [h.obj i]
  cases st.changes[i]? with
  | none => rfl
  | some o => exact (changeMax_ids o m).symm

def conflicts (R : Rd) : List Nat :=
  let src := ReplyRd.src R []
  match Repo.files src with
  | some fs => (LiveConflicts.listed R.nextId (fs.map (·.1))).filter
      (fun f => (src.doc f).isNone)
  | none => BlameF.rangeFilter (fun f => (src.doc f).isNone) R.nextId []

theorem conflicts_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) :
    conflicts R = Repo.conflicts (ReplyRd.src R (ReplyRd.store R)) := by
  rw [← ConflictsRd.conflictsFrom_eq]
  unfold conflicts ConflictsRd.conflictsFrom
  have hn : R.nextId = ConflictsRd.inodeBound (ReplyRd.store R) :=
    (nextId_eq h I).trans (ConflictsRd.inodeBound_eq _).symm
  rw [hn]
  change (match Repo.files (ReplyRd.src R []) with
    | some fs => _
    | none => _) = _
  cases hf : Repo.files (ReplyRd.src R []) with
  | none =>
    change BlameF.rangeFilter _ _ [] = (match Repo.files (ReplyRd.src R []) with
      | some fs => _ | none => _)
    rw [hf]
    rfl
  | some fs =>
    change (LiveConflicts.listed _ _).filter _ = (match Repo.files (ReplyRd.src R []) with
      | some fs => _ | none => _)
    rw [hf]
    simp only [LiveConflicts.listed_eq, List.filter_filter,
      BlameF.rangeFilter_eq, List.append_nil, LogF.contains_ofList_iff,
      List.contains_eq_mem, ReplyRd.src, Bool.and_comm]

def conflictFiles (R : Rd) : List (Nat × List String) :=
  let src := ReplyRd.src R []
  let fo := Repo.files src
  let cs := conflicts R
  conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs

theorem conflictFiles_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) :
    conflictFiles R = RefreshRd.conflictFilesRead R ++ RefreshRd.conflictFilesLenientRead R := by
  rw [RefreshRd.conflictFilesRead_eq, RefreshRd.conflictFilesLenientRead_eq]
  unfold conflictFiles
  rw [conflicts_eq h I]
  change conflictFilesV (Repo.files (ReplyRd.src R (ReplyRd.store R))) _ ++
    conflictFilesLenientV (Repo.files (ReplyRd.src R (ReplyRd.store R)))
      (ReplyRd.src R (ReplyRd.store R)).tree _ = _
  rw [conflictFilesV_eq, conflictFilesLenientV_eq]
  simp only [ConflictsStream.source_eq]
  rfl

def dropped (R : Rd) : List (Nat × List ChangeId) :=
  match ConflictsMeta.written R (fun _ => true) with
  | [] => []
  | fs@(_::_) => LandDrops.onTargets R
      (ConflictsMeta.targetFilter (R.head treePath).treeOps.toList fs)

theorem dropped_eq (R : Rd) : dropped R = ConflictsStream.dropped R := by
  unfold dropped ConflictsStream.dropped
  rw [ConflictsMeta.written_eq]
  cases hs : ReplyRd.written R (fun _ => true) with
  | nil => rfl
  | cons f fs =>
    dsimp only
    rw [ConflictsMeta.targetFilter_eq]
    rfl

def items (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labels R
  let fo := Repo.files src
  let cf := conflictFiles R
  let dr := dropped R
  let tc := treeConflicts src.tree
  let common := cf.map (fun (f,p) => fileItem f p) ++ tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f,cs) => ConflictsStream.droppedItem R L src f cs)
  match rows with
  | [] => .ok common
  | _ :: _ =>
    let es := ConflictsMeta.edges R
    let adj := adjOf es
    let n := L.length+1
    let SW := ConflictsMeta.writes R
    let SR := ConflictsMeta.reads R src fo
    .ok (common ++ rows.filterMap fun (i,fs) => ConflictsMeta.landing R L SW SR src fo cf dr tc es adj n R.main.toList i fs)

theorem items_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (rows : List (ChangeId × List Flag)) : items R rows = ConflictsStream.items R rows := by
  unfold items ConflictsStream.items
  simp only [conflictFiles_eq h I,dropped_eq,ConflictsMeta.labels_eq,
    ConflictsMeta.writes_eq,ConflictsMeta.reads_eq,ConflictsMeta.edges_eq]
  simp only [ConflictsMeta.landing_eq h I]
  rfl

def plan (R : Rd) (rows : List (ChangeId × List Flag)) (json : Bool) : Mochi.Remote.Plan :=
  ConflictsRd.finish json (itemsActs json (items R rows))

theorem plan_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (rows : List (ChangeId × List Flag)) (json : Bool) :
    plan R rows json = ConflictsRd.plan R rows json := by
  unfold plan
  rw [items_eq h I]
  exact ConflictsStream.plan_eq h I rows json

def coldPlan (cache : KeyCache) (R : Rd) (json : Bool) : Option Mochi.Remote.Plan :=
  (ConflictsCold.cold cache R).map fun rows => plan R rows json

theorem coldPlan_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (h : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (json : Bool) (p : Mochi.Remote.Plan)
    (hp : coldPlan cache R json = some p) (base : Bytes) (files : WorkspaceB) :
    p = Mochi.Remote.ResolveSides.add (.conflicts json) base files
      (Thunk.pure (.ok st)) {batch := none, server := [], reply := .acts (conflictsActs json st)} := by
  unfold coldPlan at hp
  rw [ConflictsCold.cold_eq] at hp
  cases hr : ColdRows.cold cache R with
  | none => simp [hr] at hp
  | some rows =>
    simp only [hr,Option.map_some,Option.some.injEq] at hp
    rw [← hp,plan_eq h I]
    exact ConflictsRd.plan_eq h I (ColdRows.cold_sound hl I h cache hc rows hr) json base files

@[noinline] def prepared (D : Mochi.Disk.RdTables) (textIndex : Option Mochi.Disk.Mmap) : PreparedCompact :=
  let get := Mochi.Disk.changeAtMS D.objects D.index
  let tabs := fuseTabs get D.small.storeOrder.toList D.small.nextId
  let deps := depIndex get tabs.op.order
  preparedRunDataWith D textIndex tabs.op tabs.anc deps tabs.keyCache tabs.cols

theorem prepared_eq (D : Mochi.Disk.RdTables) (textIndex : Option Mochi.Disk.Mmap) :
    prepared D textIndex = preparedRunData D textIndex := by
  unfold prepared
  exact preparedRunDataWith_eq D textIndex
    (fuseTabs_op _ _ D.small.nextId) (fuseTabs_anc _ _ D.small.nextId) rfl
    (fuseTabs_keys _ _ D.small.nextId) (fuseTabs_cols _ _ D.small.nextId)

theorem prepared_keys (D : Mochi.Disk.RdTables) (textIndex : Option Mochi.Disk.Mmap) :
    (prepared D textIndex).keys.Valid (prepared D textIndex).store.reads := by
  rw [prepared_eq,preparedRunData_eq]
  exact Mochi.Remote.RdMachine.preparedCompact_keys_valid D textIndex

#print axioms plan_eq
#print axioms coldPlan_sound
#print axioms prepared_eq
#print axioms prepared_keys
#print axioms conflicts_eq
#print axioms conflictFiles_eq
#print axioms items_eq
#print axioms editMax_ids
#print axioms changeMax_ids
#print axioms nextId_eq
end Mochi.Foot.ConflictsBound

namespace Mochi.Foot.ConflictsBound
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def droppedKeys (cache : KeyCache) (R : Rd) : List (Nat × List ChangeId) :=
  match ReplyRd.writtenKeys cache R (fun _ => true) with
  | [] => []
  | fs@(_::_) => LandDrops.onTargets R
      (ConflictsMeta.targetFilter (R.head treePath).treeOps.toList fs)

theorem droppedKeys_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    droppedKeys cache R = dropped R := by
  unfold droppedKeys dropped
  rw [ReplyRd.writtenKeys_eq cache R hc,ConflictsMeta.written_eq]

def itemsKeys (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labelsKeys cache R
  let fo := Repo.files src
  let cf := conflictFiles R
  let dr := droppedKeys cache R
  let tc := treeConflicts src.tree
  let common := cf.map (fun (f,p) => fileItem f p) ++ tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f,cs) => ConflictsStream.droppedItem R L src f cs)
  match rows with
  | [] => .ok common
  | _ :: _ =>
    let es := ConflictsMeta.edgesKeys cache R
    let adj := adjOf es
    let n := L.length+1
    let SW := ConflictsMeta.writesKeys cache R
    let SR := ConflictsMeta.reads R src fo
    .ok (common ++ rows.filterMap fun (i,fs) => ConflictsMeta.landing R L SW SR src fo cf dr tc es adj n R.main.toList i fs)

theorem itemsKeys_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R)
    (rows : List (ChangeId × List Flag)) : itemsKeys cache R rows = items R rows := by
  simp only [itemsKeys,items,ConflictsMeta.labelsKeys_eq cache R hc,
    ConflictsMeta.edgesKeys_eq cache R hc,ConflictsMeta.writesKeys_eq cache R hc,
    droppedKeys_eq cache R hc]

def planKeys (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (json : Bool) : Mochi.Remote.Plan :=
  ConflictsRd.finish json (itemsActs json (itemsKeys cache R rows))

theorem planKeys_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R)
    (rows : List (ChangeId × List Flag)) (json : Bool) :
    planKeys cache R rows json = plan R rows json := by
  rw [planKeys,itemsKeys_eq cache R hc]
  rfl

theorem preparedPlan_eq (D : Mochi.Disk.RdTables) (textIndex : Option Mochi.Disk.Mmap)
    {st : FState} (h : (prepared D textIndex).store.reads.Agrees st) (I : st.Inv)
    (rows : List (ChangeId × List Flag)) (json : Bool) :
    planKeys (prepared D textIndex).keys (prepared D textIndex).store.reads rows json =
      ConflictsRd.plan (prepared D textIndex).store.reads rows json := by
  rw [planKeys_eq _ _ (prepared_keys D textIndex),plan_eq h I]

#print axioms droppedKeys_eq
#print axioms itemsKeys_eq
#print axioms planKeys_eq
#print axioms preparedPlan_eq
end Mochi.Foot.ConflictsBound
