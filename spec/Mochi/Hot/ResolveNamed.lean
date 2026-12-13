import Mochi.Remote.ResolveC

/-! Enumerate only the items consumed by a resolve callback. In particular, do
not recompute every historical landing's status to answer one named landing. -/
namespace Mochi.Impl.Agent.ResolveNamed
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json
open ResolveItems

theorem landing_id (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change R)) (M : List ChangeId) (H : List CachedChange) (tc : List Nat)
    (i : ChangeId) (fs : List Flag) (it : Item)
    (h : landingPrepared src fo cf dr S M H tc i fs = some it) : it.id = s!"L{i}" := by
  unfold landingPrepared at h
  cases hc : S.find? (·.id == i) with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    rw [← h]

def selected {α : Type} (ids : List String) (name : α → String)
    (make : α → Item) (xs : List α) : List Item :=
  (xs.filter fun x => ids.contains (name x)).map make

theorem selected_eq {α : Type} (ids : List String) (name : α → String)
    (make : α → Item) (h : ∀ x, (make x).id = name x) (xs : List α) :
    selected ids name make xs = (xs.map make).filter (fun it => ids.contains it.id) := by
  simp only [selected, List.filter_map, Function.comp_def, h]

/-- The same contexts as the old items function; only the requested constructors
run. Contexts kept in lets remain shared by those constructors. -/
def withStore (ids : List String) (rows : List (ChangeId × List Flag))
    (st : FState) (S : List (Change R)) : Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let H := cacheChanges S
  let tc := treeConflicts src.tree
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  let dr := ResolveDrops.dropped src
  .ok (selected ids (fun x : Nat × List String => s!"F{x.1}") (fun (f, p) => fileItem f p) cf ++
    selected ids (fun f => s!"F{f}") (treeItem src) tc.eraseDups ++
    selected ids (fun x : Nat × List ChangeId => s!"F{x.1}") (fun (f, cs) => droppedItem src f cs) dr ++
    (rows.filter fun (i, _) => ids.contains s!"L{i}").filterMap fun (i, fs) =>
      landingPrepared src fo cf dr S M H tc i fs)

theorem named_landing_rows (ids : List String) (rows : List (ChangeId × List Flag))
    (make : ChangeId → List Flag → Option Item)
    (hm : ∀ i fs it, make i fs = some it → it.id = s!"L{i}") :
    ((rows.filter fun (i, _) => ids.contains s!"L{i}").filterMap fun (i, fs) => make i fs) =
      (rows.filterMap fun (i, fs) => make i fs).filter (fun it => ids.contains it.id) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i, fs⟩ := x
    rw [List.filter_cons]
    cases he : make i fs with
    | none =>
      simp only [List.filterMap_cons, he]
      split
      · simp only [List.filterMap_cons, he]; exact ih
      · exact ih
    | some it =>
      simp only [List.filterMap_cons, he, List.filter_cons, hm i fs it he]
      split
      · simp only [List.filterMap_cons, he, ih]
      · exact ih

theorem withStore_eq (ids : List String) (rows : List (ChangeId × List Flag))
    (st : FState) (S : List (Change R)) :
    withStore ids rows st S = (ResolveItems.withStore rows st S).map
      (fun its => its.filter (fun it => ids.contains it.id)) := by
  unfold withStore ResolveItems.withStore
  simp only [Except.map, List.filter_append]
  rw [selected_eq ids (fun x : Nat × List String => s!"F{x.1}")
    (fun x => fileItem x.1 x.2) (fun _ => rfl)]
  rw [selected_eq ids (fun f : Nat => s!"F{f}") (treeItem (srcWith st S)) (fun _ => rfl)]
  rw [selected_eq ids (fun x : Nat × List ChangeId => s!"F{x.1}")
    (fun x => droppedItem (srcWith st S) x.1 x.2) (fun _ => rfl)]
  rw [named_landing_rows ids _ _ (fun i fs it hi => landing_id _ _ _ _ _ _ _ _ i fs it hi)]

def items (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  withStore ids rows st (Forge.Thin.storeOfT st)

theorem items_eq (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) :
    items ids rows st = (ResolveItems.items rows st).map
      (fun its => its.filter (fun it => ids.contains it.id)) := withStore_eq ..

def select (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  if staleOnlyL ids rows then itemsL ids rows st else items ids rows st

theorem extraOf_eq (now : Nat) (ws : String) (ids : List String)
    (rows : List (ChangeId × List Flag)) (st : FState) (c : Change R) :
    resolveExtraOf now ws ids (select ids rows st) c =
      resolveExtraOf now ws ids (ResolveSelect.items ids rows st) c := by
  unfold select ResolveSelect.items
  split
  · rfl
  · rw [items_eq]
    cases ResolveItems.items rows st with
    | error e => rfl
    | ok its => exact resolveExtraOf_filter now ws ids its c

def extra (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) : Extra :=
  fun st _ c _ => resolveExtraOf now ws ids (select ids (Agent.ResolveThin.extendRows st m rows) st) c

theorem extra_eq (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    extra rows m now ws ids = ResolveSelect.extra rows m now ws ids := by
  funext st S c r
  exact extraOf_eq now ws ids _ st c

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
      ResolveSelect.callback inp files json gr fc un mg rows m now ws ids := by
  unfold callback ResolveSelect.callback
  rw [extra_eq]

#print axioms callback_eq
end Mochi.Impl.Agent.ResolveNamed
