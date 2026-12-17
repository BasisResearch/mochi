import Mochi.Foot.KeyRead
import Mochi.Remote.WsNewB
import Mochi.Remote.PlanT
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def fileTextsRd (R : Rd) (i f : Nat) : Option (List ByteArray) := do
  let p := fileKey f
  let K := keyReads R p
  let ids ← readFlat K (readSnap R i p).asLines
  ids.mapM R.text

theorem fileTextsRd_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (i f) :
    fileTextsRd R i f = WsNewB.fileTexts (st.changeView i) f := by
  simp only [fileTextsRd,keyReads_eq I hR,readSnap_eq hR I]
  rw [readFlat_eq hR I _ (I.snapOK i (fileKey f)).1]
  rw [show R.text = (fun x => st.texts[x]?) from funext hR.text]
  rfl

def fileItemsRd (R : Rd) (i : Nat) (dir : String) (x : Nat × List String) : List WsNewB.Item :=
  match fileTextsRd R i x.1 with
  | some bs => [.act (mkParent dir x.2), .file (underDir dir x.2) bs]
  | none => (fileActsV (readSides R) (readView R i) dir x).map .act

theorem fileItemsRd_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (i dir x) :
    fileItemsRd R i dir x = WsNewB.fileItems st (st.changeView i) dir x := by
  have hs : readSides R = sides st := funext (readSides_eq hR I)
  simp only [fileItemsRd,WsNewB.fileItems,fileTextsRd_eq I hR,hs,readView_eq hR I,fileActsV_eq]
  rfl

def checkoutItemsRd (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Base) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let tc := treeConflicts tops
  let conflicted := (files.filter fun (f, _) => (fileTextsRd R i f).isNone || tc.contains f).map (·.2)
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ files.flatMap (fileItemsRd R i dir) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOut json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

def checkoutItemsOnce (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Base) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let prepared := files.map fun x => (x,fileTextsRd R i x.1)
  let tc := treeConflicts tops
  let conflicted := (prepared.filter fun (x,bs) => bs.isNone || tc.contains x.1).map (·.1.2)
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ prepared.flatMap (fun (x,bs) => match bs with
      | some lines => [.act (mkParent dir x.2), .file (underDir dir x.2) lines]
      | none => (fileActsV (readSides R) (readView R i) dir x).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOut json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsOnce_eq (now json ws R i dir marker) :
    checkoutItemsOnce now json ws R i dir marker = checkoutItemsRd now json ws R i dir marker := by
  simp only [checkoutItemsOnce,checkoutItemsRd,List.filter_map,List.map_map,
    List.flatMap_map,Function.comp_def,fileItemsRd]
  rfl

@[csimp] theorem checkoutItemsRd_eq_once : @checkoutItemsRd = @checkoutItemsOnce := by
  funext now json ws R i dir marker
  exact (checkoutItemsOnce_eq now json ws R i dir marker).symm

theorem checkoutItemsRd_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (now json ws i dir marker) :
    checkoutItemsRd now json ws R i dir marker =
      WsNewB.checkoutItems now json ws st (st.changeView i) dir marker := by
  have hf : fileItemsRd R i dir = WsNewB.fileItems st (st.changeView i) dir :=
    funext (fileItemsRd_eq I hR i dir)
  simp only [checkoutItemsRd,WsNewB.checkoutItems,readSnap_eq hR I,hf,
    fileTextsRd_eq I hR,FState.changeView]

def wsNewBytesRd (b : Bytes) (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) : ByteArray :=
  let items := checkoutItemsRd now json n R i (wsDir n) (.change i)
  responseB 200 "application/octet-stream"
    (items.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB items.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem wsNewBytesRd_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (b now json n i) :
    wsNewBytesRd b now json n R i = WsNewB.wsNewBytes b now json n st i := by
  simp only [wsNewBytesRd,WsNewB.wsNewBytes,checkoutItemsRd_eq I hR]

def checkoutItemsRdMark (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Marker) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let tc := treeConflicts tops
  let conflicted := (files.filter fun (f, _) => (fileTextsRd R i f).isNone || tc.contains f).map (·.2)
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ files.flatMap (fileItemsRd R i dir) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOutMark json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsRdMark_ofBase (now json ws R i dir marker) :
    checkoutItemsRdMark now json ws R i dir (.ofBase marker) = checkoutItemsRd now json ws R i dir marker := rfl

def checkoutItemsOnceMark (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String)
    (marker : Marker) : List WsNewB.Item :=
  let tops := (readSnap R i treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let prepared := files.map fun x => (x,fileTextsRd R i x.1)
  let tc := treeConflicts tops
  let conflicted := (prepared.filter fun (x,bs) => bs.isNone || tc.contains x.1).map (·.1.2)
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ prepared.flatMap (fun (x,bs) => match bs with
      | some lines => [.act (mkParent dir x.2), .file (underDir dir x.2) lines]
      | none => (fileActsV (readSides R) (readView R i) dir x).map .act) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOutMark json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsOnceMark_ofBase (now json ws R i dir marker) :
    checkoutItemsOnceMark now json ws R i dir (.ofBase marker) = checkoutItemsOnce now json ws R i dir marker := rfl

theorem checkoutItemsOnceMark_eq (now json ws R i dir marker) :
    checkoutItemsOnceMark now json ws R i dir marker = checkoutItemsRdMark now json ws R i dir marker := by
  simp only [checkoutItemsOnceMark,checkoutItemsRdMark,List.filter_map,List.map_map,
    List.flatMap_map,Function.comp_def,fileItemsRd]
  rfl

@[csimp] theorem checkoutItemsRdMark_eq_once : @checkoutItemsRdMark = @checkoutItemsOnceMark := by
  funext now json ws R i dir marker
  exact (checkoutItemsOnceMark_eq now json ws R i dir marker).symm

theorem checkoutItemsRdMark_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (now json ws i dir marker) :
    checkoutItemsRdMark now json ws R i dir marker =
      WsNewB.checkoutItemsMark now json ws st (st.changeView i) dir marker := by
  have hf : fileItemsRd R i dir = WsNewB.fileItems st (st.changeView i) dir :=
    funext (fileItemsRd_eq I hR i dir)
  simp only [checkoutItemsRdMark,WsNewB.checkoutItemsMark,readSnap_eq hR I,hf,
    fileTextsRd_eq I hR,FState.changeView]

def wsNewBytesRdMark (b : Bytes) (now : Nat) (json : Bool) (n : String) (R : Rd) (i : Nat) (marker : Marker) : ByteArray :=
  let items := checkoutItemsRdMark now json n R i (wsDir n) marker
  responseB 200 "application/octet-stream"
    (items.foldl (fun buf item => item.encB buf)
      (BCodec.encNatB items.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem wsNewBytesRdMark_ofBase (b now json n R i) :
    wsNewBytesRdMark b now json n R i (.ofBase (.change i)) = wsNewBytesRd b now json n R i := rfl

theorem wsNewBytesRdMark_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (b now json n i marker) :
    wsNewBytesRdMark b now json n R i marker = WsNewB.wsNewBytesMark b now json n st i marker := by
  simp only [wsNewBytesRdMark,WsNewB.wsNewBytesMark,checkoutItemsRdMark_eq I hR]

/-- Byte-native checkout, with the same single-head eligibility as the old shell. -/
def wsNewRd (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) : Option (List Action × ByteArray) :=
  match rt, req with
  | .proto b _, .agent (.wsNew n none json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match readFrontier R with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (Base.change f).toJ)]],
          wsNewBytesRd b now json n R f)
      | _ => none
    else none
  | .proto b _, .agent (.wsView n json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match readFrontier R with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (viewMarker [f]).toJ)]],
          wsNewBytesRdMark b now json n R f (viewMarker [f]))
      | _ => none
    else none
  | _, _ => none

theorem wsNewRd_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (now rt req o l) :
    wsNewRd now rt req R = wsNewOnBT now rt req ⟨o,ByteArray.empty,l,.ok st⟩ := by
  simp only [wsNewRd,wsNewOnBT,readFrontier_eq hR,wsNewBytesRd_eq I hR,wsNewBytesRdMark_eq I hR]
  cases rt <;> try rfl
  cases req <;> try rfl
  rename_i cmd inp
  cases cmd <;> try rfl
  rename_i n base j
  cases base <;> rfl

/-- Only the small server actions use list encodings; the checkout body stays native. -/
def wsPack (x : Option (List Action × ByteArray)) : Option (Bytes × ByteArray) :=
  x.map fun p => ((Codec.list C.action).enc p.1,p.2)

def wsUnpack (x : Option (Bytes × ByteArray)) : Option (List Action × ByteArray) := do
  let (header,body) ← x
  let server ← (Codec.list C.action).decode header
  pure (server,body)

def wsTransport : BCodec (Codec.option (Codec.prod Codec.bytes Codec.barr)) :=
  BCodec.option (BCodec.prod BCodec.bytes BCodec.barr)

def wsEncode (x : Option (List Action × ByteArray)) : ByteArray :=
  wsTransport.enc (wsPack x) .empty

def wsDecode (bytes : ByteArray) : Option (Option (List Action × ByteArray)) := do
  let result ← wsTransport.decode bytes
  match result with
  | none => pure none
  | some _ => (wsUnpack result).map some

theorem wsDecode_encode (x : Option (List Action × ByteArray)) :
    wsDecode (wsEncode x) = some x := by
  have he : wsTransport.decode (wsEncode x) = some (wsPack x) := by
    rw [BCodec.decode_eq]
    simp only [wsEncode,BCodec.enc_ok,ByteArray.toList_empty,List.nil_append]
    exact Codec.decode_encode _ _
  unfold wsDecode
  rw [he]
  cases x with
  | none => rfl
  | some p =>
    dsimp only [wsPack,Option.map_some,wsUnpack,bind,Option.bind,pure]
    rw [Codec.decode_encode]
    rfl

#print axioms wsDecode_encode
#print axioms checkoutItemsRd_eq_once
#print axioms fileTextsRd_eq
#print axioms wsNewRd_eq
end Mochi.Foot
