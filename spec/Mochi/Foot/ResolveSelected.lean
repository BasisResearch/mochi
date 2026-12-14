import Mochi.Foot.ResolveRead
import Mochi.Hot.ResolveContext

/-! Mapped resolve observes only its named items. Keep the original item and
request order, including duplicates, unknown-id errors and complete replies. -/
namespace Mochi.Foot.ResolveSelected
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

theorem landing_id (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change Mochi.Impl.R)) (M : List ChangeId) (reach : ChangeId → ChangeId → Bool)
    (i : ChangeId) (fs : List Flag) (it : Item)
    (h : landingItemOnQ src fo cf dr S M reach i fs = some it) : it.id = s!"L{i}" := by
  unfold landingItemOnQ at h
  cases hc : S.find? (·.id == i) with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    rw [← h]

/-- Reuse the loaded resolve's cached write sets and ancestor searches. -/
theorem prepared_eq_Q (src : Repo.Src) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change Mochi.Impl.R))
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    ResolveItems.landingPrepared src (Repo.files src) cf dr S M (ResolveItems.cacheChanges S)
      (treeConflicts src.tree) i fs =
    landingItemOnQ src (Repo.files src) cf dr S M
      (reachA (adjOf (depPairs S)) (S.length + 1) (depPairs S)) i fs := by
  have hr : reachA (adjOf (depPairs S)) (S.length + 1) (depPairs S) = reachB (depPairs S) := by
    funext a
    exact Mochi.Impl.Agent.reachA_eq (es := depPairs S) (S.length + 1) a
  rw [ResolveItems.landingPrepared_eq, ResolveItems.landingCached_eq, ResolveItems.landing_eq,
    hr, landingItemOnQ_eq]

def items (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let S := readStore R
  let src := readSource R S
  let M := R.main.toList
  let fo := Repo.files src
  let H := ResolveItems.cacheChanges S
  let cf := RefreshRd.conflictFilesFast src ++ RefreshRd.conflictFilesLenientFast src
  let dr := readDropped src
  .ok (ResolveNamed.selected ids (fun x : Nat × List String => s!"F{x.1}") (fun (f,p) => fileItem f p) cf ++
    ResolveNamed.selected ids (fun f => s!"F{f}") (treeItem src) (treeConflicts src.tree).eraseDups ++
    ResolveNamed.selected ids (fun x : Nat × List ChangeId => s!"F{x.1}") (fun (f,cs) => droppedItem src f cs) dr ++
    (rows.filter fun (i,_) => ids.contains s!"L{i}").filterMap fun (i,fs) =>
      ResolveItems.landingPrepared src fo cf dr S M H (treeConflicts src.tree) i fs)

theorem items_eq (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) :
    items ids R rows = (readItems R rows).map (fun its => its.filter (fun it => ids.contains it.id)) := by
  rw [← RefreshRd.readItemsFast_eq]
  unfold items RefreshRd.readItemsFast
  simp only [prepared_eq_Q, Except.map, List.filter_append]
  rw [ResolveNamed.selected_eq ids (fun x : Nat × List String => s!"F{x.1}")
    (fun x => fileItem x.1 x.2) (fun _ => rfl)]
  rw [ResolveNamed.selected_eq ids (fun f : Nat => s!"F{f}") (treeItem _) (fun _ => rfl)]
  rw [ResolveNamed.selected_eq ids (fun x : Nat × List ChangeId => s!"F{x.1}")
    (fun x => droppedItem _ x.1 x.2) (fun _ => rfl)]
  rw [ResolveNamed.named_landing_rows ids _ _ (fun i fs it hi => landing_id _ _ _ _ _ _ _ i fs it hi)]

theorem validate_filter {α : Type} (ids : List String) (its : Except String (List Item))
    (fail : String → α) (next : Unit → α) :
    ResolveContext.validate ids (its.map (fun xs => xs.filter (fun it => ids.contains it.id))) fail next =
      ResolveContext.validate ids its fail next := by
  cases its with
  | error e => rfl
  | ok xs => simp only [Except.map, ResolveContext.validate, ResolveContext.find_unknown_filter]

def extra (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String)
    (ids : List String) (c : Change Mochi.Impl.R) (_r : Report) :
    List Action × List (String × Json.J) × Nat :=
  resolveExtraOf now ws ids (items ids R rows) c

theorem extra_eq (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String)
    (ids : List String) (c : Change Mochi.Impl.R) (r : Report) :
    extra R rows now ws ids c r = ResolveRd.extra R rows now ws ids c r := by
  unfold extra ResolveRd.extra
  rw [items_eq]
  cases readItems R rows with
  | error e => rfl
  | ok its => exact resolveExtraOf_filter now ws ids its c

def callback (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) : Rd → PreviewRd.ReadExtra :=
  fun A c r =>
    let inner := extra A (rows ++ rowOf R.nextChange r.flags) inp.now ws ids
    let fields := ResolveRd.fieldsRead A inp files json fc un mg inner
    withBuildReads json gr (PreviewRd.extraOf fields) default [] c r

theorem callback_eq (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) :
    callback R rows inp files json ws ids gr fc un mg =
      ResolveRd.callback R rows inp files json ws ids gr fc un mg := by
  unfold callback ResolveRd.callback
  simp only [show extra = ResolveRd.extra by funext R rows now ws ids c r; exact extra_eq R rows now ws ids c r]

def acts (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := ResolveRd.intent it ids
    match RetryRd.find R (wsId ws) rit b files with
    | some none =>
      ResolveContext.validate ids (items ids R rows) (fun e => some (failA json e)) fun _ =>
        if !(baseOnRd R b).2 then
          some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
        else
          let rd := rd ++ parseReads inp.reads
          let on := (baseOnRd R b).1
          let gr := buildReadsRd R inp files on rd
          let fs := fieldStatusRd R on files
          let us := undecidedRd R on ids
          if !us.isEmpty then some (failA json (undecidedMsg us)) else
          PreviewRd.checked R inp json (wsId ws) dir files b on (wsId ws) rit (rd ++ gr)
            (callback R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
    | _ => none

@[csimp] theorem acts_eq : @ResolveRd.acts = @acts := by
  funext R rows inp files ids ws it rd json
  unfold acts ResolveRd.acts
  simp only [callback_eq, items_eq, validate_filter]
  rfl

end Mochi.Foot.ResolveSelected
