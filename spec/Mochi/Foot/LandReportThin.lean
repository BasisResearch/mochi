import Mochi.Foot.UntouchedNative
import Mochi.Foot.ResolveThin
import Mochi.Foot.LandDropsShared
import Mochi.Foot.LandSpanShared
import Mochi.Foot.LandAppendCert

/-! Keep operation pasts compact while reporting a native landing. The callback
used by this route does not observe pasts; complete actions stay equal. -/
set_option maxHeartbeats 2000000

namespace Mochi.Foot.NativeThin
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

/-- Thinning after expansion equals never constructing any operation past. -/
theorem change_thin (cache : KeyCache) (R : Rd) (cid : ChangeId) :
    (ReportRd.changeKeysRead cache R cid).map Thin.thin = (R.obj cid).map Thin.expandT := by
  simp only [ReportRd.changeKeysRead,Option.map_map]
  congr 1
  funext o
  simp only [Function.comp_def,Thin.thin,Thin.expandT,Thin.expandEditsF_thin]

theorem stale_thin (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) :
    ReportRd.staleKeys cache R (Thin.thin c) = ReportRd.staleKeys cache R c := by
  simp only [ReportRd.staleKeys,thin_deps,thin_id,Agent.ResolveThin.thin_twice]
  rfl

def report (cache : KeyCache) (R : Rd) (cid : ChangeId) : Except String (Change Mochi.Impl.R × Report) :=
  if R.main.toList.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match (R.obj cid).map Thin.expandT with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := ReportRd.staleKeys cache R c
    let cf := (keys c).filter fun p => !ReportRd.clean R p
    .ok (c,⟨flagList (!sb.isEmpty) (!cf.isEmpty),sb,cf⟩)

theorem report_eq (cache : KeyCache) (R : Rd) (cid : ChangeId) :
    report cache R cid = (ReportRd.reportKeys cache R cid).map (fun (c,r) => (Thin.thin c,r)) := by
  unfold report ReportRd.reportKeys
  rw [←change_thin]
  split
  · rfl
  · cases hc : ReportRd.changeKeysRead cache R cid with
    | none => rfl
    | some c =>
      simp only [Option.map_some,stale_thin,Agent.ResolveThin.keys_thin_c]
      rfl

theorem droppedOwn_thin (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) :
    ReplyRd.droppedOwnKeys cache R (Thin.thin c) = ReplyRd.droppedOwnKeys cache R c := by
  simp only [ReplyRd.droppedOwnKeys,←ownInode_sets,ResolveThin.own_thin]

theorem hunks_thin (R : Rd) (s : Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    ReplyRd.reportHunksW R s (Thin.thin c) r = ReplyRd.reportHunksW R s c r := rfl

def ExtraThin (extra : PreviewRd.ReadExtra) : Prop :=
  ∀ c r, extra (Thin.thin c) r = extra c r

theorem reply_thin (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String)
    (cid : ChangeId) (extra : PreviewRd.ReadExtra) (h : ExtraThin extra)
    (dropped : List (List String × String)) (retry : Bool) (c : Change Mochi.Impl.R) (r : Report) :
    PreviewRd.replyDirectKeys cache R inp json ws dir cid extra dropped retry (Thin.thin c) r =
      PreviewRd.replyDirectKeys cache R inp json ws dir cid extra dropped retry c r := by
  have he := h c r
  unfold PreviewRd.replyDirectKeys replyKeys
  simp only [ResolveThin.declReads_thin,ResolveThin.span_thin,ResolveThin.witnesses_thin,
    droppedOwn_thin,removesB_thin,Thin.writes_thin,hunks_thin,
    ResolveThin.reportJ_thin_c,ResolveThin.events_thin_c,PreviewRd.extraOf,he]
  rfl

theorem callback_thin (inp : Input) (files : WorkspaceB) (json : Bool) (gr)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) (R : Rd) :
    ExtraThin (NativeLand.callback inp files json gr fc un mg R) := by
  intro c r
  rfl


/-- Apply the existing indexed declaration-read algorithm to mapped views. -/
def declReadsIndexed (v : ReplyRd.View) (c : Change R)
    (span : List String → List Nat → List Nat) : List (Nat × String) :=
  let t := Std.HashSet.ofList (touched c)
  let ds := ReplyRd.declsV v
  let da := ds.toArray
  let byLast := Search.groupByLast da
  let written := (List.range ds.length).filter fun i =>
    ((da[i]?).map fun d => d.ids.any t.contains).getD false
  let w := Std.HashSet.ofList written
  let used := (dedupH (written.flatMap (Search.Index.usesIn da byLast))).filter
    fun j => !w.contains j
  let linesOf (p : List String) : List (Nat × Bytes) := ReplyRd.linesOfV v p
  (written.filterMap fun i => da[i]?.map fun d =>
    (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => da[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmtIds (linesOf e.path) e else e.ids)).map
        (·, nameStr e.name)).flatten

theorem declReadsIndexed_eq (v : ReplyRd.View) (c : Change R)
    (span : List String → List Nat → List Nat) :
    declReadsIndexed v c span = ReplyRd.declReadsV v c span := by
  have h (xs : List Nat) : (Std.HashSet.ofList xs).contains = fun i => decide (i ∈ xs) := by
    funext i
    simp only [Std.HashSet.contains_ofList, List.contains_eq_mem]
  simp only [declReadsIndexed, ReplyRd.declReadsV, List.getElem?_toArray, h, Mochi.Impl.Agent.dedupH_eq, decide_not]


@[nospecialize] def replyIndexed (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Mochi.Forge.Json.J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  landingReply R2 inp json ws dir cid extra dropped retry rep with c P =>
    ReplyRd.pastKeys cache R2 c.id,
    declReadsIndexed (ReplyRd.view R2 (some c.id)) c (spanWith (LandSpan.spanTab R2 (ReplyRd.view R2 (some c.id)) c P)),
    LandDrops.own cache R2 c

theorem replyIndexed_eq (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change Mochi.Impl.R) → Change Mochi.Impl.R → Report → List Action × List (String × Mochi.Forge.Json.J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change Mochi.Impl.R × Report)) :
    replyIndexed cache R2 inp json ws dir cid extra dropped retry rep =
      replyKeys cache R2 inp json ws dir cid extra dropped retry rep := by
  simp only [replyIndexed, replyKeys, declReadsIndexed_eq, LandSpan.spanTab_eq,
    LandDrops.own_eq]
  rfl

def replyDirect (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : PreviewRd.ReadExtra) (dropped : List (List String × String)) (retry : Bool)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  replyIndexed cache R inp json ws dir cid (PreviewRd.extraOf extra) dropped retry (.ok (default,c,r))

theorem replyDirect_eq (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : PreviewRd.ReadExtra) (dropped : List (List String × String)) (retry : Bool)
    (c : Change Mochi.Impl.R) (r : Report) :
    replyDirect cache R inp json ws dir cid extra dropped retry c r =
      PreviewRd.replyDirectKeys cache R inp json ws dir cid extra dropped retry c r := by
  simp only [replyDirect,replyIndexed_eq,PreviewRd.replyDirectKeys]

open UntouchedRd

def landResult (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (_h : ∀ R, ExtraThin (extra R)) : List Action :=
  noOut json (PreviewRd.landActions o on) ++
    (match report cache A o.id with
     | .error e => failA json e
     | .ok (c,r) => replyDirect cache A inp json ws dir o.id (extra A) dropped false c r)

theorem landResult_eq (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, ExtraThin (extra R)) :
    landResult cache A o inp json ws dir on dropped extra h =
      PreviewRd.landResultKeys cache A o inp json ws dir on dropped extra := by
  unfold landResult PreviewRd.landResultKeys
  simp only [replyDirect_eq]
  rw [report_eq]
  cases hr : ReportRd.reportKeys cache A o.id with
  | error e => rfl
  | ok pair =>
    obtain ⟨c,r⟩ := pair
    simp only [Except.map]
    rw [reply_thin _ _ _ _ _ _ _ _ (h A)]

def landCertified (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (_h : ∀ R, ExtraThin (extra R)) : List Action × Bool :=
  let post := match report cache A o.id with
    | .error e => failA json e
    | .ok (c,r) => replyDirect cache A inp json ws dir o.id (extra A) dropped false c r
  LandAppend.attach o on json post

theorem landCertified_acts (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, ExtraThin (extra R)) :
    (landCertified cache A o inp json ws dir on dropped extra h).1 =
      landResult cache A o inp json ws dir on dropped extra h := rfl

theorem landCertified_check (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, ExtraThin (extra R)) :
    (landCertified cache A o inp json ws dir on dropped extra h).2 =
      ((appendedTo objFile (landCertified cache A o inp json ws dir on dropped extra h).1 == frames [cobjC.enc o]) &&
       (appendedTo logFile (landCertified cache A o inp json ws dir on dropped extra h).1 ==
         frames ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc))) := by
  unfold landCertified
  exact LandAppend.attach_check o on json _

def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) (h : ∀ R, ExtraThin (extra R)) : Option (List Action) :=
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := UntouchedRd.snapshotTab tab R P (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  let added := cache.add o
  let stored := landCertified added A o inp json ws dir on pr.2 extra h
  let acts := stored.1
  if stored.2 then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if UntouchedRd.retry added A ag it b files == some (some o.id) then some acts else none
  else none

theorem checked_eq (tab : Option TabI) (cache : KeyCache) (R : Rd) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, ExtraThin (extra R)) :
    checked tab cache R P inp json ws dir files pr b on ag it rd extra h =
      UntouchedRd.checked tab cache R P inp json ws dir files pr b on ag it rd extra := by
  unfold checked UntouchedRd.checked
  simp only [landCertified_check,landCertified_acts,landResult_eq]

def acts (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    if RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files == some none &&
        UntouchedRd.retry cache R (ag.getD (wsId ws)) it b files == some none then
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := buildReadsRd R inp files on rd
        let fs := fieldStatusRd R on files
        let pr := p4OnRd R files on
        let us := Foot.undecidedTab tab R on []
        let la := UntouchedRd.leftAloneIf R (mkWorkspaceB pr.1) on us
        if !(undecidedOf la us).isEmpty then some (failA json (undecidedMsg (undecidedOf la us))) else
        checked tab cache R (UntouchedRd.patch R la) inp json (wsId ws) dir files pr b on (ag.getD (wsId ws)) it (rd ++ gr)
          (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
          (callback_thin inp files json gr fs.1 fs.2.1 fs.2.2)
    else none

theorem acts_eq (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    acts tab cache R inp files ws ag it rd json = UntouchedRd.acts tab cache R inp files ws ag it rd json := by
  unfold acts UntouchedRd.acts
  simp only [checked_eq]
  rfl

def tryLand (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) := acts tab cache R {inp.meta with now} inp.files ws ag it rd json

theorem tryLand_eq (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    tryLand tab cache R now ws ag it rd json inp = UntouchedRd.tryLand tab cache R now ws ag it rd json inp := by
  simp only [tryLand,UntouchedRd.tryLand,acts_eq]

@[csimp] theorem tryLand_compiler : @UntouchedRd.tryLand = @tryLand := by
  funext tab cache R now ws ag it rd json inp
  exact (tryLand_eq tab cache R now ws ag it rd json inp).symm

end Mochi.Foot.NativeThin
