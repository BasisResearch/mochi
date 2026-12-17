import Mochi.Foot.FlatPrefix
namespace Mochi.Foot.Direct
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
def checkoutItemsTab (tab : Option TabI) (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Base) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let prepared := files.map fun x => (x,fileTextsTab tab R i x.1)
  let tc := treeConflicts tops
  let conflicted := (prepared.filter fun (x,bs) => bs.isNone || tc.contains x.1).map (·.1.2)
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ prepared.flatMap (fun (x,bs) => match bs with
      | some lines => [.act (mkParent dir x.2), .file (underDir dir x.2) lines]
      | none => (fileActsV (readSides R) (readView R i) dir x).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOut json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsTab_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (now json ws i dir marker) :
    checkoutItemsTab tab now json ws R i dir marker = checkoutItemsOnce now json ws R i dir marker := by
  simp only [checkoutItemsTab,checkoutItemsOnce,fileTextsTab_eq tab I hR ht]
  rfl
/-- One side table and one view per checkout rather than one per conflicted
file. `readSides R` and `readView R i` each carry whole-store work (the store
decode and the tree snapshot), and the conflicted branch rebuilt both for every
file; thunked, so a clean checkout, which never reaches that branch, still pays
nothing and a conflicted one pays once. -/
def checkoutItemsShared (tab : Option TabI) (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Base) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let prepared := files.map fun x => (x,fileTextsTab tab R i x.1)
  let tc := treeConflicts tops
  let conflicted := (prepared.filter fun (x,bs) => bs.isNone || tc.contains x.1).map (·.1.2)
  let sd := Thunk.mk fun _ => sideData R
  let side := Thunk.mk fun _ => sidesFrom sd.get R
  let v := Thunk.mk fun _ => readView R i
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ prepared.flatMap (fun (x,bs) => match bs with
      | some lines => [.act (mkParent dir x.2), .file (underDir dir x.2) lines]
      | none => (fileActsV side.get v.get dir x).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOut json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

@[csimp] theorem checkoutItemsTab_eq_shared : @checkoutItemsTab = @checkoutItemsShared := by
  funext tab now json ws R i dir marker
  simp only [checkoutItemsTab, checkoutItemsShared, Thunk.get, sidesFrom_eq]

def wsNewBytesTab (tab : Option TabI) (b : Bytes) (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) : ByteArray :=
  let items := checkoutItemsTab tab now json n R i (wsDir n) (.change i)
  responseB 200 "application/octet-stream"
    (items.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB items.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem wsNewBytesTab_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (b now json n i) :
    wsNewBytesTab tab b now json n R i = wsNewBytesRd b now json n R i := by
  rw [wsNewBytesTab,checkoutItemsTab_eq tab I hR ht,checkoutItemsOnce_eq]
  rfl
def checkoutItemsTabMark (tab : Option TabI) (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Marker) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let prepared := files.map fun x => (x,fileTextsTab tab R i x.1)
  let tc := treeConflicts tops
  let conflicted := (prepared.filter fun (x,bs) => bs.isNone || tc.contains x.1).map (·.1.2)
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ prepared.flatMap (fun (x,bs) => match bs with
      | some lines => [.act (mkParent dir x.2), .file (underDir dir x.2) lines]
      | none => (fileActsV (readSides R) (readView R i) dir x).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOutMark json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsTabMark_ofBase (tab now json ws R i dir marker) :
    checkoutItemsTabMark tab now json ws R i dir (.ofBase marker) = checkoutItemsTab tab now json ws R i dir marker := rfl

theorem checkoutItemsTabMark_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (now json ws i dir marker) :
    checkoutItemsTabMark tab now json ws R i dir marker = checkoutItemsOnceMark now json ws R i dir marker := by
  simp only [checkoutItemsTabMark,checkoutItemsOnceMark,fileTextsTab_eq tab I hR ht]
  rfl

def checkoutItemsSharedMark (tab : Option TabI) (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Marker) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let prepared := files.map fun x => (x,fileTextsTab tab R i x.1)
  let tc := treeConflicts tops
  let conflicted := (prepared.filter fun (x,bs) => bs.isNone || tc.contains x.1).map (·.1.2)
  let sd := Thunk.mk fun _ => sideData R
  let side := Thunk.mk fun _ => sidesFrom sd.get R
  let v := Thunk.mk fun _ => readView R i
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ prepared.flatMap (fun (x,bs) => match bs with
      | some lines => [.act (mkParent dir x.2), .file (underDir dir x.2) lines]
      | none => (fileActsV side.get v.get dir x).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOutMark json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsSharedMark_ofBase (tab now json ws R i dir marker) :
    checkoutItemsSharedMark tab now json ws R i dir (.ofBase marker) = checkoutItemsShared tab now json ws R i dir marker := rfl

@[csimp] theorem checkoutItemsTabMark_eq_shared : @checkoutItemsTabMark = @checkoutItemsSharedMark := by
  funext tab now json ws R i dir marker
  simp only [checkoutItemsTabMark, checkoutItemsSharedMark, Thunk.get, sidesFrom_eq]

def wsNewBytesTabMark (tab : Option TabI) (b : Bytes) (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) (marker : Marker) : ByteArray :=
  let items := checkoutItemsTabMark tab now json n R i (wsDir n) marker
  responseB 200 "application/octet-stream"
    (items.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB items.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem wsNewBytesTabMark_ofBase (tab b now json n R i) :
    wsNewBytesTabMark tab b now json n R i (.ofBase (.change i)) = wsNewBytesTab tab b now json n R i := rfl

theorem wsNewBytesTabMark_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (b now json n i marker) :
    wsNewBytesTabMark tab b now json n R i marker = wsNewBytesRdMark b now json n R i marker := by
  rw [wsNewBytesTabMark,checkoutItemsTabMark_eq tab I hR ht,checkoutItemsOnceMark_eq]
  rfl

def wsNewPrefix (tab : Option TabI) (cache : KeyCache) (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) :
    Option (List Action × ByteArray) :=
  match rt, req with
  | .proto b _, .agent (.wsNew n none json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match cachedFrontier cache R with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (Base.change f).toJ)]],
          wsNewBytesTab tab b now json n R f)
      | _ => none
    else none
  | .proto b _, .agent (.wsView n json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match cachedFrontier cache R with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (viewMarker [f]).toJ)]],
          wsNewBytesTabMark tab b now json n R f (viewMarker [f]))
      | _ => none
    else none
  | _, _ => none

theorem wsNewPrefix_eq (tab : Option TabI) (cache : KeyCache) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (now rt req) :
    wsNewPrefix tab cache now rt req R = wsNewRdCached cache now rt req R := by
  simp only [wsNewPrefix,wsNewRdCached,wsNewBytesTab_eq tab I hR ht,wsNewBytesTabMark_eq tab I hR ht]
  rfl
#print axioms wsNewPrefix_eq
end Mochi.Foot.Direct
#print axioms Mochi.Foot.Direct.checkoutItemsTab_eq_shared
