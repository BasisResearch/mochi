import Mochi.Foot.LandNative
import Mochi.Foot.RetryKeys
import Mochi.Foot.ReportKeys
import Mochi.Foot.ReplyKeys
namespace Mochi.Foot.PreviewRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
def replyDirectKeys (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : ReadExtra) (dropped : List (List String × String)) (retry : Bool)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  replyKeys cache R inp json ws dir cid (extraOf extra) dropped retry (.ok (default,c,r))

theorem replyDirectKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R)
    (inp json ws dir cid extra dropped retry c r) :
    replyDirectKeys cache R inp json ws dir cid extra dropped retry c r =
      replyDirect R inp json ws dir cid extra dropped retry c r := by
  rw [replyDirectKeys,replyKeys_eq cache R h]
  rfl

def landWithKeys (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String)
    (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (dropped : List (List String × String)) (extra : ReadCallback) : List Action :=
  let o := snapshotObjRd R (mkWorkspaceB W) on ag it rd
  let A := result R o
  noOut json (landActions o on) ++
    (match ReportRd.reportKeys (cache.add o) A o.id with
     | .error e => failA json e
     | .ok (c,r) => replyDirectKeys (cache.add o) A inp json ws dir o.id (extra A) dropped false c r)

theorem landWithKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R)
    (inp json ws dir W on ag it rd dropped extra) :
    landWithKeys cache R inp json ws dir W on ag it rd dropped extra =
      landWith R inp json ws dir W on ag it rd dropped extra := by
  have H (o : CObj) := ReportRd.reportKeys_eq (cache.add o) (result R o) (cache.add_result_valid R h o)
  have H2 (o : CObj) := replyDirectKeys_eq (cache.add o) (result R o) (cache.add_result_valid R h o)
  simp only [landWithKeys,landWith,H,H2]
  rfl

def checkedKeys (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (b : Base) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (extra : ReadCallback) : Option (List Action) :=
  let pr := p4OnRd R files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := snapshotObjRd R (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let acts := landWithKeys cache R inp json ws dir pr.1 on ag it rd pr.2 extra
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    if !(PreviewRd.modeEditsRd (result R o) inp).isEmpty then none else
    if RetryRd.findKeys (cache.add o) (result R o) ag it b files == some (some o.id) then some acts else none
  else none

theorem checkedKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (inp json ws dir files b on ag it rd extra) :
    checkedKeys cache R inp json ws dir files b on ag it rd extra = checked R inp json ws dir files b on ag it rd extra := by
  have H (o : CObj) := RetryRd.findKeys_eq (cache.add o) (result R o) (cache.add_result_valid R h o)
  simp only [checkedKeys,checked,H,landWithKeys_eq cache R h]
/-- Render the existing fresh-land reply from its already computed object and result. -/
def landResultKeys (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : ReadCallback) : List Action :=
  noOut json (landActions o on) ++
    (match ReportRd.reportKeys cache A o.id with
     | .error e => failA json e
     | .ok (c,r) => replyDirectKeys cache A inp json ws dir o.id (extra A) dropped false c r)

/-- One snapshot object and one virtual result serve all existing certificates. -/
def checkedSharedKeys (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (b : Base) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (extra : ReadCallback) : Option (List Action) :=
  let pr := p4OnRd R files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := snapshotObjRd R (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := result R o
  let added := cache.add o
  let acts := landResultKeys added A o inp json ws dir on pr.2 extra
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if RetryRd.findKeys added A ag it b files == some (some o.id) then some acts else none
  else none

theorem checkedSharedKeys_eq (cache : KeyCache) (R : Rd) (inp json ws dir files b on ag it rd extra) :
    checkedSharedKeys cache R inp json ws dir files b on ag it rd extra =
      checkedKeys cache R inp json ws dir files b on ag it rd extra := by
  rfl

@[csimp] theorem checkedKeys_eq_shared : @checkedKeys = @checkedSharedKeys := by
  funext cache R inp json ws dir files b on ag it rd extra
  exact (checkedSharedKeys_eq cache R inp json ws dir files b on ag it rd extra).symm
#print axioms checkedSharedKeys_eq

end Mochi.Foot.PreviewRd
namespace Mochi.Foot.NativeLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
def actsKeys (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    match RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files with
    | some none =>
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := buildReadsRd R inp files on rd
        let fs := fieldStatusRd R on files
        let us := undecidedRd R on []
        if !us.isEmpty then some (failA json (undecidedMsg us)) else
        PreviewRd.checkedKeys cache R inp json (wsId ws) dir files b on (ag.getD (wsId ws)) it (rd ++ gr)
          (callback inp files json gr fs.1 fs.2.1 fs.2.2)
    | _ => none

theorem actsKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (inp files ws ag it rd json) :
    actsKeys cache R inp files ws ag it rd json = acts R inp files ws ag it rd json := by
  simp only [actsKeys,acts,RetryRd.findKeys_eq cache R h,PreviewRd.checkedKeys_eq cache R h]
  rfl
def tryLandKeys (cache : KeyCache) (R : Rd) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (inp : InputB) : Option (List Action) :=
  actsKeys cache R {PreviewRd.replyInput inp with now} inp.files ws ag it rd json

theorem tryLandKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (now ws ag it rd json inp) :
    tryLandKeys cache R now ws ag it rd json inp = tryLand R now ws ag it rd json inp := by
  exact actsKeys_eq cache R h _ _ _ _ _ _ _
#print axioms actsKeys_eq
#print axioms tryLandKeys_eq
end Mochi.Foot.NativeLand
