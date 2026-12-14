import Mochi.Hot.ResolveNamed
import Mochi.Impl.Fast.TreeFast
import Mochi.Hot.LiveConflicts

/-! Resolve's selected items share the live-file listing and conflict scan.
This preserves the complete item list, including ordering and malformed inputs. -/
namespace Mochi.Impl.Agent.ResolveContext
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json
open ResolveItems

def conflicts (src : Repo.Src) (fo : Option (List (Nat × List String))) : List Nat :=
  match fo with
  | some fs => (Repo.conflictedInodes src).filter fun f => fs.any (·.1 == f)
  | none => Repo.conflictedInodes src

theorem conflicts_eq (src : Repo.Src) : conflicts src (Repo.files src) = Repo.conflicts src := rfl

@[csimp] theorem conflicts_eq_live : @conflicts = @LiveConflicts.fromFiles := by
  funext src fo
  rw [LiveConflicts.from_eq]
  cases fo with
  | none => rfl
  | some fs =>
    unfold conflicts
    apply List.filter_congr
    intro f _
    apply List.any_congr rfl
    intro x
    apply Bool.eq_iff_iff.2
    simp only [beq_iff_eq]

/-- Group tree operations once for the gone-inode tests. -/
def dropped (src : Repo.Src) : List (Nat × List ChangeId) :=
  let L := landedF src
  let W := ResolveDrops.writers L
  let es := depPairs src.store
  let adj := adjOf es
  let n := src.store.length + 1
  let G := TreeK.groups src.tree
  let rs : List (ChangeId × Std.HashSet Nat × List String) :=
    L.map fun r => (r.id, Std.HashSet.ofList (rmInodes r), resolvedIds r)
  (writtenInodesH src).filterMap fun f =>
    if TreeK.placeOfF G f == some none then
      let ss := ((rs.filter (settlesOwn f)).map (·.1)).map fun a => (a, pastF adj n a)
      match ((W.getD (fileKey f) []).filter fun c =>
          !ss.any fun (a, p) => reachOf es a p c.id).map (·.id) with
      | [] => none
      | cs => some (f, cs)
    else none

theorem dropped_eq (src : Repo.Src) : dropped src = ResolveDrops.dropped src := by
  simp only [dropped, ResolveDrops.dropped, TreeK.placeOfF_eq, gone]
  rfl

def withStore (ids : List String) (rows : List (ChangeId × List Flag))
    (st : FState) (S : List (Change R)) : Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let cs := conflicts src fo
  let H := cacheChanges S
  let tc := treeConflicts src.tree
  let cf := conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs
  let dr := dropped src
  .ok (ResolveNamed.selected ids (fun x : Nat × List String => s!"F{x.1}") (fun (f, p) => fileItem f p) cf ++
    ResolveNamed.selected ids (fun f => s!"F{f}") (treeItem src) tc.eraseDups ++
    ResolveNamed.selected ids (fun x : Nat × List ChangeId => s!"F{x.1}") (fun (f, cs) => droppedItem src f cs) dr ++
    (rows.filter fun (i, _) => ids.contains s!"L{i}").filterMap fun (i, fs) =>
      landingPrepared src fo cf dr S M H tc i fs)

theorem withStore_eq (ids : List String) (rows : List (ChangeId × List Flag))
    (st : FState) (S : List (Change R)) :
    withStore ids rows st S = ResolveNamed.withStore ids rows st S := by
  simp only [withStore, ResolveNamed.withStore, conflicts_eq,
    dropped_eq, conflictFilesV_eq, conflictFilesLenientV_eq]

def items (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  withStore ids rows st (Forge.Thin.storeOfT st)

theorem items_eq (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) :
    items ids rows st = ResolveNamed.items ids rows st := withStore_eq ..

/-- Validation observes only whether each named id occurs, in request order. -/
def validate {α : Type} (ids : List String) (its : Except String (List Item))
    (fail : String → α) (next : Unit → α) : α :=
  match its with
  | .error e => fail e
  | .ok its =>
    match ids.find? fun id => !its.any (·.id == id) with
    | some id => fail s!"unknown conflict {id} (see mochi conflicts)"
    | none => next ()

theorem find_unknown_filter (ids : List String) (its : List Item) :
    (ids.find? fun id => !(its.filter fun it => ids.contains it.id).any (·.id == id)) =
      ids.find? (fun id => !its.any (·.id == id)) := by
  rw [← List.head?_filter, ← List.head?_filter]
  congr 1
  apply List.filter_congr
  intro id hid
  congr 1
  rw [List.any_filter]
  apply List.any_congr rfl
  intro it
  by_cases he : it.id = id
  · simp [he, hid]
  · simp [he]

theorem validate_eq {α : Type} (ids : List String) (rows : List (ChangeId × List Flag))
    (st : FState) (fail : String → α) (next : Unit → α) :
    validate ids (items ids rows st) fail next =
      validate ids (ResolveItems.items rows st) fail next := by
  rw [items_eq, ResolveNamed.items_eq]
  cases ResolveItems.items rows st with
  | error e => rfl
  | ok its => simp only [Except.map, validate, find_unknown_filter]

def select (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  if staleOnlyL ids rows then itemsL ids rows st else items ids rows st

theorem select_eq (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) :
    select ids rows st = ResolveNamed.select ids rows st := by
  simp only [select, ResolveNamed.select, items_eq]

def extra (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) : Extra :=
  fun st _ c _ => resolveExtraOf now ws ids (select ids (Agent.ResolveThin.extendRows st m rows) st) c

theorem extra_eq (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    extra rows m now ws ids = ResolveNamed.extra rows m now ws ids := by
  funext st S c r
  simp only [extra, ResolveNamed.extra, select_eq]

def callback (inp : Input) (files : WorkspaceB) (json : Bool) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    Mochi.Foot.ResolveReply.Extra0 :=
  fun st c r => (withBuildReads json gr (withFieldsB inp files json fc un mg
    (extra rows m now ws ids))) st [] c r

theorem callback_eq (inp : Input) (files : WorkspaceB) (json : Bool) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    callback inp files json gr fc un mg rows m now ws ids =
      ResolveNamed.callback inp files json gr fc un mg rows m now ws ids := by
  unfold callback ResolveNamed.callback
  rw [extra_eq]

#print axioms withStore_eq
#print axioms callback_eq
#print axioms validate_eq
end Mochi.Impl.Agent.ResolveContext
