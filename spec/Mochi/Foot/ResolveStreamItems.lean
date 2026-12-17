import Mochi.Foot.IdLookup
import Mochi.Foot.ConflictsBound
import Mochi.Foot.ResolveSelected

/-! Resolve's named items keep compact metadata and one ordered ID index.
No complete thin store, edit bodies or text byte lists are retained. -/
namespace Mochi.Foot.ResolveStreamItems
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge Mochi.Forge.Json

def landing (R : Rd) (memo : Thunk (Std.HashMap Nat Nat)) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : List (ChangeId × RS)) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← IdLookup.lookup R memo i
  let W := Std.HashSet.ofList c.writes
  let wit := ConflictsStream.stale SW (Std.HashSet.ofList (M.takeWhile (· != i))) c
    (reachAt es (descendingEdges es) c.id (ancOf adj n c.id))
  let res := if Flag.stale ∈ fs then ConflictsStream.resolved SR (Std.HashSet.ofList M) c.id
    (witInfo src fo wit) (checkedReach es adj n (descendingEdges es)) else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f,_) => W.contains (fileKey f)) ||
    dr.any (fun (f,cs) => W.contains (fileKey f) && cs.contains c.id) ||
    (W.contains treePath && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := ResolveItems.openCached fs staleOpen cf dr tc c W
  pure ⟨s!"L{i}",isOpen,
    .obj [("id",.str s!"L{i}"),("kind",.str "landing"),("change",.num i),
      ("workspace",.str c.info.agent),("flags",.arr (fs.map fun f => .str (flagName f))),
      ("stale",ConflictsStream.staleJson src fo L wit),("open",.bool isOpen),
      ("resolved_by",match res with | some r => .num r | none => .null),
      ("open_by",.arr (ob.map .str))],
    [s!"L{i} flagged: {ConflictsStream.label L i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j,qs) => s!"  stale: {ConflictsStream.label L j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landing_eq (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : List (ChangeId × RS)) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landing R (IdLookup.make R) L SW SR src fo cf dr tc es adj n M i fs =
      ConflictsStream.landing R L SW SR src fo cf dr tc es adj n M i fs := by
  simp only [landing,ConflictsStream.landing,IdLookup.lookup_eq]
  rfl

def whole (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let memo := IdLookup.make R
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labels R
  let fo := Repo.files src
  let cf := RefreshRd.conflictFilesRead R ++ RefreshRd.conflictFilesLenientRead R
  let dr := ConflictsBound.dropped R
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
    .ok (common ++ rows.filterMap fun (i,fs) => landing R memo L SW SR src fo cf dr tc es adj n R.main.toList i fs)

theorem whole_eq (R : Rd) (rows : List (ChangeId × List Flag)) :
    whole R rows = ConflictsStream.items R rows := by
  unfold whole ConflictsStream.items
  simp only [ConflictsMeta.labels_eq,ConflictsMeta.writes_eq,ConflictsMeta.reads_eq,
    ConflictsMeta.edges_eq,ConflictsBound.dropped_eq,landing_eq]
  rfl

def items (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  (whole R rows).map fun its => its.filter (fun it => ids.contains it.id)

theorem items_eq (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) :
    items ids R rows = ResolveSelected.items ids R rows := by
  rw [items,whole_eq,ConflictsStream.items_eq,ResolveSelected.items_eq]

theorem landing_id (R : Rd) (memo : Thunk (Std.HashMap Nat Nat)) L SW SR src fo cf dr tc es adj n M i fs it
    (h : landing R memo L SW SR src fo cf dr tc es adj n M i fs = some it) : it.id = s!"L{i}" := by
  unfold landing at h
  cases hc : IdLookup.lookup R memo i with
  | none => simp [hc] at h
  | some c =>
    simp only [hc,bind,Option.bind,Option.pure_def,Option.some.injEq] at h
    rw [← h]

def all (R : Rd) (rows : List (ChangeId × List Flag)) : List Item :=
  let memo := IdLookup.make R
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labels R
  let fo := Repo.files src
  let cf := RefreshRd.conflictFilesRead R ++ RefreshRd.conflictFilesLenientRead R
  let dr := ConflictsBound.dropped R
  let tc := treeConflicts src.tree
  let es := ConflictsMeta.edges R
  let adj := adjOf es
  let SW := ConflictsMeta.writes R
  let SR := ConflictsMeta.reads R src fo
  cf.map (fun (f,p) => fileItem f p) ++ tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f,cs) => ConflictsStream.droppedItem R L src f cs) ++
    rows.filterMap fun (i,fs) => landing R memo L SW SR src fo cf dr tc es adj (L.length+1) R.main.toList i fs

theorem all_eq (R : Rd) (rows : List (ChangeId × List Flag)) : .ok (all R rows) = whole R rows := by
  cases rows <;> simp only [all,whole,List.filterMap_nil,List.append_nil,List.append_assoc]

def selected (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  .ok ((all R (rows.filter fun (i,_) => ids.contains s!"L{i}")).filter fun it => ids.contains it.id)

theorem selected_eq (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) :
    selected ids R rows = items ids R rows := by
  rw [items,← all_eq]
  simp only [selected,all,Except.map,List.filter_append]
  have he := ResolveNamed.named_landing_rows ids rows
    (landing R (IdLookup.make R) (ConflictsMeta.labels R) (ConflictsMeta.writes R)
      (ConflictsMeta.reads R (ReplyRd.src R []) (Repo.files (ReplyRd.src R [])))
      (ReplyRd.src R []) (Repo.files (ReplyRd.src R []))
      (RefreshRd.conflictFilesRead R ++ RefreshRd.conflictFilesLenientRead R)
      (ConflictsBound.dropped R) (treeConflicts (ReplyRd.src R []).tree)
      (ConflictsMeta.edges R) (adjOf (ConflictsMeta.edges R))
      ((ConflictsMeta.labels R).length+1) R.main.toList)
    (fun i fs it hi => landing_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi)
  rw [he]
  simp only [List.filter_filter,Bool.and_self]

def extra (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String)
    (ids : List String) (c : Change Mochi.Impl.R) (_r : Report) :
    List Action × List (String × Json.J) × Nat :=
  resolveExtraOf now ws ids (selected ids R rows) c

theorem extra_eq : @extra = @ResolveSelected.extra := by
  funext R rows now ws ids c r
  simp only [extra,ResolveSelected.extra,selected_eq,items_eq]

def callback (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) : Rd → PreviewRd.ReadExtra :=
  fun A c r =>
    let inner := extra A (rows ++ rowOf R.nextChange r.flags) inp.now ws ids
    let fields := ResolveRd.fieldsRead A inp files json fc un mg inner
    withBuildReads json gr (PreviewRd.extraOf fields) default [] c r

theorem callback_eq : @callback = @ResolveSelected.callback := by
  funext R rows inp files json ws ids gr fc un mg A c r
  simp only [callback,ResolveSelected.callback,extra_eq]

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
      ResolveContext.validate ids (selected ids R rows) (fun e => some (failA json e)) fun _ =>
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

theorem acts_eq : @acts = @ResolveSelected.acts := by
  funext R rows inp files ids ws it rd json
  simp only [acts,ResolveSelected.acts,selected_eq,items_eq,callback_eq]
  rfl

#print axioms landing_eq
#print axioms whole_eq
#print axioms items_eq
#print axioms landing_id
#print axioms all_eq
#print axioms selected_eq
#print axioms extra_eq
#print axioms callback_eq
#print axioms acts_eq
end Mochi.Foot.ResolveStreamItems
