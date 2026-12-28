import Mochi.Remote.Daemon
import Mochi.Remote.WireB

/-!
# `workspace new`, its reply written without the list of actions (C27-R, board C27-R-wsnew)

The daemon answers `workspace new` with the actions that write the checkout. Each file's bytes
are a `List UInt8` in them (about 24 bytes a byte): on the Cove import 750 MB of a 1.06 GB
request for a 31 MB checkout. `renderB` (change 163) removed the encoded copy; the actions
themselves are built because `planOn` gives the reply as a `Resp`.

`planOnB now rt req S` gives what the daemon needs from a plan: the batch, the server
messages and the reply's bytes. For `workspace new NAME --base head` on a store with one head,
the checkout is described as items: a clean file is its path and the line texts as the store
keeps them (arrays, never copied into lists); anything else is the action itself. The items
are written straight into the reply. Every other request goes through `planOn` and `renderB`.

`planOnB_eq`: `planOnB now rt req S = (p.batch, p.server, renderB rt p.reply)` for
`p = planOn now req S`, on every request and snapshot: the same batch (none), the same server
messages (the `workspace_new` event line), and the bytes `Http.render` renders.

Not wired in yet: mochid2 wires it into the landing worker with the hot paths (board).
-/

namespace Mochi.Remote.WsNewB

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Remote

/-! ## A file's bytes from the stored arrays -/

/-- A file's line texts as the arrays the store keeps (`FView.fileLines` without copying each
line into a list). -/
def fileTexts (v : FView) (f : Tree.Inode) : Option (List ByteArray) := do
  let d ← FL.flatten v.env (v.get (fileKey f)).asLines
  d.mapM fun x => v.texts[x]?

/-- `joinLines`, into one array. -/
def joinB : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: rest => rest.foldl (fun acc x => acc.push nl ++ x) b

theorem mapM_texts (T : Std.HashMap Nat ByteArray) : ∀ d : List Nat,
    (d.mapM fun x => T[x]?.map fun b => (x, b.toList)) =
      (d.mapM fun x => T[x]?).map fun bs => List.zip d (bs.map ByteArray.toList)
  | [] => rfl
  | x :: d => by
    simp only [List.mapM_cons, mapM_texts T d]
    cases T[x]? <;> cases (d.mapM fun x => T[x]?) <;> simp [Option.bind, Option.map]

theorem length_mapM {d : List Nat} {T : Std.HashMap Nat ByteArray} {bs : List ByteArray}
    (h : (d.mapM fun x => T[x]?) = some bs) : bs.length = d.length := by
  induction d generalizing bs with
  | nil => simp at h; subst h; rfl
  | cons x d ih =>
    simp only [List.mapM_cons] at h
    cases hx : T[x]? <;> cases hd : (d.mapM fun x => T[x]?) <;> simp [hx, hd] at h
    subst h; simp [ih hd]

theorem fileLines_texts (v : FView) (f : Tree.Inode) :
    (v.fileLines f).map (fun ls => joinLines (ls.map (·.2))) =
      (fileTexts v f).map fun bs => joinLines (bs.map ByteArray.toList) := by
  unfold FView.fileLines fileTexts
  simp only [mapM_texts]
  cases FL.flatten v.env (v.get (fileKey f)).asLines with
  | none => rfl
  | some d =>
    show Option.map _ (Option.map _ (d.mapM fun x => v.texts[x]?)) =
      Option.map _ (d.mapM fun x => v.texts[x]?)
    cases h : (d.mapM fun x => v.texts[x]?) with
    | none => rfl
    | some bs =>
      have hz : (List.zip d (bs.map ByteArray.toList)).map (fun x => x.2) = bs.map ByteArray.toList :=
        List.map_snd_zip (by rw [List.length_map, length_mapM h]; exact Nat.le_refl _)
      simp only [Option.map, hz]

theorem fileLines_isNone (v : FView) (f : Tree.Inode) :
    (v.fileLines f).isNone = (fileTexts v f).isNone := by
  have := congrArg Option.isNone (fileLines_texts v f)
  simpa using this

theorem foldl_join (rest : List ByteArray) (acc : ByteArray) :
    (rest.foldl (fun acc x => acc.push nl ++ x) acc).toList =
      acc.toList ++ rest.flatMap fun x => nl :: x.toList := by
  induction rest generalizing acc with
  | nil => simp
  | cons x rest ih => simp [ih, BA.toList_eq, ByteArray.data_append, List.append_assoc]

theorem intercalate_nl (a : Bytes) (rest : List ByteArray) :
    [nl].intercalate (a :: rest.map ByteArray.toList) = a ++ rest.flatMap fun x => nl :: x.toList := by
  induction rest generalizing a with
  | nil => simp
  | cons y rest ih =>
    rw [List.map_cons, List.intercalate_cons_cons, ih]
    simp [List.append_assoc]

theorem joinB_toList (bs : List ByteArray) : (joinB bs).toList = joinLines (bs.map ByteArray.toList) := by
  cases bs with
  | nil => simp [joinB, joinLines, BA.toList_eq]
  | cons b rest => rw [joinB, foldl_join, joinLines, List.map_cons, intercalate_nl]

/-- The joined bytes appended to `buf`, without building them first. -/
def pushJoin (bs : List ByteArray) (buf : ByteArray) : ByteArray :=
  match bs with
  | [] => buf
  | b :: rest => rest.foldl (fun acc x => acc.push nl ++ x) (buf ++ b)

theorem pushJoin_toList (bs : List ByteArray) (buf : ByteArray) :
    (pushJoin bs buf).toList = buf.toList ++ (joinB bs).toList := by
  cases bs with
  | nil => simp [pushJoin, joinB, BA.toList_eq]
  | cons b rest =>
    simp only [pushJoin, joinB, foldl_join, toList_append, List.append_assoc]

/-- The joined length. -/
def joinLen (bs : List ByteArray) : Nat := (joinB bs).size

/-! ## Items: actions, or a clean file's write from the stored arrays -/

inductive Item where
  | act (a : Action)
  | file (f : String) (bs : List ByteArray)

/-- The action an item stands for (for the proofs only: it builds the list). -/
def Item.toAct : Item → Action
  | .act a => a
  | .file f bs => safeWrite f (joinB bs).toList

/-- `C.action.enc` of `.write f (joinB bs).toList`, appended without the list. -/
def writeEncB (f : String) (bs : List ByteArray) (buf : ByteArray) : ByteArray :=
  pushJoin bs (BCodec.encNatB (joinLen bs) (BCodec.string.enc f (BCodec.encNatB 4 buf)))

/-- An item's encoding, appended to `buf`. -/
def Item.encB (i : Item) (buf : ByteArray) : ByteArray :=
  match i with
  | .act a => actionEncB a buf
  | .file f bs => if f = objFile ∨ f = logFile then actionEncB (safeWrite f []) buf else writeEncB f bs buf

theorem writeEncB_ok (f : String) (bs : List ByteArray) (buf : ByteArray) :
    (writeEncB f bs buf).toList = buf.toList ++ C.action.enc (.write f (joinB bs).toList) := by
  simp only [writeEncB, pushJoin_toList, BCodec.enc_ok, BCodec.encNatB_ok, C.action, Codec.bytes,
    joinLen, size_eq_length, List.append_assoc]

theorem Item.encB_ok (i : Item) (buf : ByteArray) :
    (i.encB buf).toList = buf.toList ++ C.action.enc i.toAct := by
  cases i with
  | act a => exact actionEncB_ok a buf
  | file f bs =>
    unfold Item.encB Item.toAct
    by_cases h : f = objFile ∨ f = logFile
    · simp only [h, ↓reduceIte, actionEncB_ok, safeWrite]
    · simp only [h, ↓reduceIte, writeEncB_ok, safeWrite]

theorem foldl_encB (is : List Item) (buf : ByteArray) :
    (is.foldl (fun b i => i.encB b) buf).toList = buf.toList ++ (is.map Item.toAct).flatMap C.action.enc := by
  induction is generalizing buf with
  | nil => simp
  | cons i is ih => simp [ih, Item.encB_ok, List.append_assoc]

/-! ## The checkout as items -/

/-- `fileActs` as items: a clean file's write from the stored arrays. -/
def fileItems (st : FState) (v : FView) (dir : String) (x : Tree.Inode × List String) : List Item :=
  match fileTexts v x.1 with
  | some bs => [.act (mkParent dir x.2), .file (underDir dir x.2) bs]
  | none => (fileActs st v dir x).map .act

theorem fileItems_toAct (st : FState) (v : FView) (dir : String) (x : Tree.Inode × List String) :
    (fileItems st v dir x).map Item.toAct = fileActs st v dir x := by
  obtain ⟨f, p⟩ := x
  have h := fileLines_texts v f
  unfold fileItems fileActs
  dsimp only
  cases hl : v.fileLines f <;> cases ht : fileTexts v f <;>
    simp only [hl, ht, Option.map, Option.some.injEq, reduceCtorEq] at h ⊢
  · simp [Item.toAct, Function.comp_def]
  · simp only [List.map_cons, List.map_nil, Item.toAct, joinB_toList, ← h]

/-- The client side of `checkoutActs`, as items (the `workspace_new` event is the server's). -/
def checkoutItems (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView) (dir : String)
    (marker : Base) : List Item :=
  let tops := (v.get treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let tc := treeConflicts tops
  let conflicted := (files.filter fun (f, _) => (fileTexts v f).isNone || tc.contains f).map (·.2)
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ files.flatMap (fileItems st v dir) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOut json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

def checkoutItemsMark (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView) (dir : String)
    (marker : Marker) : List Item :=
  let tops := (v.get treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let tc := treeConflicts tops
  let conflicted := (files.filter fun (f, _) => (fileTexts v f).isNone || tc.contains f).map (·.2)
  [.act (.mkdir (dir ++ "/.mochi")), .act (safeWrite (dir ++ "/" ++ createdMark) []),
   .act (safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList)] ++ files.flatMap (fileItems st v dir) ++
    [.act (safeWrite (baseFile dir) marker.render.toUTF8.toList), .act (safeWrite (readsFile dir) []),
     .act (safeWrite (modesFile dir) (modesText tops files))] ++
    (checkoutOutMark json ws dir marker files.length conflicted).map .act ++ [.act (.exit exitOk)]

theorem checkoutItemsMark_ofBase (now json ws st v dir marker) :
    checkoutItemsMark now json ws st v dir (.ofBase marker) = checkoutItems now json ws st v dir marker := rfl

theorem safeWrite_client (f : String) (b : Bytes) : clientSide (safeWrite f b) = true := by
  unfold safeWrite; split <;> rfl

/-- Every action `fileActs` gives is a directory or a guarded write. -/
theorem fileActs_shape (st : FState) (v : FView) (dir : String) (x : Tree.Inode × List String) :
    ∀ a ∈ fileActs st v dir x, (∃ d, a = .mkdir d) ∨ (∃ f b, a = safeWrite f b) := by
  intro a ha
  obtain ⟨f, p⟩ := x
  unfold fileActs at ha
  dsimp only at ha
  revert ha
  cases v.fileLines f with
  | some ls =>
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
  | none =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap]
    rintro ((rfl | rfl) | ⟨_, _, rfl | rfl⟩)
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, rfl⟩

theorem fileActs_client (st : FState) (v : FView) (dir : String) (x : Tree.Inode × List String) :
    (fileActs st v dir x).filter clientSide = fileActs st v dir x := by
  rw [List.filter_eq_self]
  intro a ha
  rcases fileActs_shape st v dir x a ha with ⟨d, rfl⟩ | ⟨f, b, rfl⟩
  · rfl
  · exact safeWrite_client f b

theorem checkoutOut_client (json : Bool) (ws dir : String) (marker : Base) (n : Nat)
    (c : List (List String)) : (checkoutOut json ws dir marker n c).filter clientSide =
      checkoutOut json ws dir marker n c := by
  unfold checkoutOut
  split <;> simp [clientSide, serverSide, outJ, say]

theorem checkoutOutMark_client (json : Bool) (ws dir : String) (marker : Marker) (n : Nat)
    (c : List (List String)) : (checkoutOutMark json ws dir marker n c).filter clientSide =
      checkoutOutMark json ws dir marker n c := by
  unfold checkoutOutMark
  split <;> simp [clientSide, serverSide, outJ, say]

theorem checkoutItems_toAct (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Base) :
    (checkoutItems now json ws st v dir marker).map Item.toAct =
      (checkoutActs now json ws st v dir marker).filter clientSide := by
  unfold checkoutItems checkoutActs
  simp only [fileLines_isNone, List.map_append, List.map_cons, List.map_nil, List.filter_append,
    List.filter_cons, List.filter_nil, List.map_flatMap, fileItems_toAct, List.filter_flatMap,
    fileActs_client, checkoutOut_client, List.map_map, Function.comp_def, Item.toAct, List.map_id',
    safeWrite_client]
  simp [clientSide, serverSide, event]

theorem checkoutItemsMark_toAct (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Marker) :
    (checkoutItemsMark now json ws st v dir marker).map Item.toAct =
      (checkoutMark now json ws st v dir marker).filter clientSide := by
  unfold checkoutItemsMark checkoutMark
  simp only [fileLines_isNone, List.map_append, List.map_cons, List.map_nil, List.filter_append,
    List.filter_cons, List.filter_nil, List.map_flatMap, fileItems_toAct, List.filter_flatMap,
    fileActs_client, checkoutOutMark_client, List.map_map, Function.comp_def, Item.toAct, List.map_id',
    safeWrite_client]
  simp [clientSide, serverSide, event]

/-! ## The plan -/

/-- The checkout reply for workspace `n` on head `f`: written from the items. -/
def wsNewBytes (b : Bytes) (now : Nat) (json : Bool) (n : String) (st : FState) (f : ChangeId) : ByteArray :=
  let is := checkoutItems now json n st (st.changeView f) (wsDir n) (.change f)
  responseB 200 "application/octet-stream"
    (is.foldl (fun b i => i.encB b)
      (BCodec.encNatB is.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

def wsNewBytesMark (b : Bytes) (now : Nat) (json : Bool) (n : String) (st : FState) (f : ChangeId) (marker : Marker) : ByteArray :=
  let is := checkoutItemsMark now json n st (st.changeView f) (wsDir n) marker
  responseB 200 "application/octet-stream"
    (is.foldl (fun b i => i.encB b)
      (BCodec.encNatB is.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

/-- The `workspace new --view` reply for a main with SEVERAL heads
(C27-R-view-mapped-merged): the same items on the HEAD's own view. A merge change has no
edits and its deps are the frontier, so the snapshot it would land is the join of the heads,
which is the head itself -- so a view needs no merge computed and no store reloaded. -/
def wsNewBytesHead (b : Bytes) (now : Nat) (json : Bool) (n : String) (st : FState)
    (marker : Marker) : ByteArray :=
  let is := checkoutItemsMark now json n st st.headView (wsDir n) marker
  responseB 200 "application/octet-stream"
    (is.foldl (fun b i => i.encB b)
      (BCodec.encNatB is.length (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))))

theorem wsNewBytesMark_ofBase (b now json n st f) :
    wsNewBytesMark b now json n st f (.ofBase (.change f)) = wsNewBytes b now json n st f := rfl

/-- What the daemon needs from a plan: its batch, its server messages and the reply's bytes
(`planOnB_eq`). -/
def planOnB (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) : Option Crash.Batch × List Action × ByteArray :=
  let p := planOn now req S
  match rt, req, S.st with
  | .proto b _, .agent (.wsNew n none json) inp, .ok st =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match st.frontier with
      | [f] => (none, [event now "workspace_new" [("workspace", .str n), ("base", (Base.change f).toJ)]],
          wsNewBytes b now json n st f)
      | _ => (p.batch, p.server, renderB rt p.reply)
    else (p.batch, p.server, renderB rt p.reply)
  | .proto b _, .agent (.wsView n json) inp, .ok st =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match st.frontier with
      | [f] => (none, [event now "workspace_new" [("workspace", .str n), ("base", (viewMarker [f]).toJ)]],
          wsNewBytesMark b now json n st f (viewMarker [f]))
      | _ => (p.batch, p.server, renderB rt p.reply)
    else (p.batch, p.server, renderB rt p.reply)
  | _, _, _ => (p.batch, p.server, renderB rt p.reply)

/-! ## Proofs -/

/-- An action that does not append to the store's files. -/
def notAppend : Action → Bool
  | .append .. => false
  | _ => true

/-- No action of the checkout appends to the store. -/
theorem batchOf_noAppend {acts : List Action} (h : acts.all notAppend = true) :
    Crash.batchOf acts = (none, acts) := by
  rw [List.all_eq_true] at h
  unfold Crash.batchOf
  dsimp only
  split
  · congr 1
    rw [List.filter_eq_self]
    intro a ha
    have := h a ha
    cases a <;> simp_all [notAppend]
  · rename_i hne
    exfalso; apply hne
    constructor <;>
    · simp only [List.isEmpty_iff, List.flatten_eq_nil_iff, List.mem_filterMap]
      rintro l ⟨a, ha, he⟩
      have := h a ha
      cases a <;> simp_all [notAppend]

theorem safeWrite_notAppend (f : String) (b : Bytes) : notAppend (safeWrite f b) = true := by
  unfold safeWrite; split <;> rfl

theorem fileActs_notAppend (st : FState) (v : FView) (dir : String) (x : Tree.Inode × List String) :
    (fileActs st v dir x).all notAppend = true := by
  rw [List.all_eq_true]
  intro a ha
  rcases fileActs_shape st v dir x a ha with ⟨d, rfl⟩ | ⟨f, b, rfl⟩
  · rfl
  · exact safeWrite_notAppend f b

theorem checkoutOut_notAppend (json : Bool) (ws dir : String) (marker : Base) (n : Nat)
    (c : List (List String)) : (checkoutOut json ws dir marker n c).all notAppend = true := by
  unfold checkoutOut
  split <;> simp [notAppend, outJ, say]

theorem checkoutOutMark_notAppend (json : Bool) (ws dir : String) (marker : Marker) (n : Nat)
    (c : List (List String)) : (checkoutOutMark json ws dir marker n c).all notAppend = true := by
  unfold checkoutOutMark
  split <;> simp [notAppend, outJ, say]

theorem checkoutActs_notAppend (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Base) : (checkoutActs now json ws st v dir marker).all notAppend = true := by
  unfold checkoutActs
  dsimp only
  simp only [List.all_append, List.all_cons, List.all_nil, List.all_flatMap, fileActs_notAppend,
    checkoutOut_notAppend, safeWrite_notAppend, Bool.and_true, Bool.true_and]
  simp [notAppend, event]

theorem checkoutMark_notAppend (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Marker) : (checkoutMark now json ws st v dir marker).all notAppend = true := by
  unfold checkoutMark
  dsimp only
  simp only [List.all_append, List.all_cons, List.all_nil, List.all_flatMap, fileActs_notAppend,
    checkoutOutMark_notAppend, safeWrite_notAppend, Bool.and_true, Bool.true_and]
  simp [notAppend, event]

theorem safeWrite_server (f : String) (b : Bytes) : serverSide (safeWrite f b) = false := by
  unfold safeWrite; split <;> rfl

theorem fileActs_server (st : FState) (v : FView) (dir : String) (x : Tree.Inode × List String) :
    (fileActs st v dir x).filter serverSide = [] := by
  rw [List.filter_eq_nil_iff]
  intro a ha
  rcases fileActs_shape st v dir x a ha with ⟨d, rfl⟩ | ⟨f, b, rfl⟩
  · simp [serverSide]
  · simp [safeWrite_server]

theorem checkoutOut_server (json : Bool) (ws dir : String) (marker : Base) (n : Nat)
    (c : List (List String)) : (checkoutOut json ws dir marker n c).filter serverSide = [] := by
  unfold checkoutOut
  split <;> simp [serverSide, outJ, say]

theorem checkoutOutMark_server (json : Bool) (ws dir : String) (marker : Marker) (n : Nat)
    (c : List (List String)) : (checkoutOutMark json ws dir marker n c).filter serverSide = [] := by
  unfold checkoutOutMark
  split <;> simp [serverSide, outJ, say]

theorem checkoutActs_server (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Base) :
    (checkoutActs now json ws st v dir marker).filter serverSide =
      [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)]] := by
  unfold checkoutActs
  dsimp only
  simp only [List.filter_append, List.filter_cons, List.filter_nil, List.filter_flatMap, fileActs_server,
    checkoutOut_server, safeWrite_server, List.nil_append, List.append_nil,
    Bool.false_eq_true, ↓reduceIte]
  simp [serverSide, event]

theorem checkoutMark_server (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Marker) :
    (checkoutMark now json ws st v dir marker).filter serverSide =
      [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)]] := by
  unfold checkoutMark
  dsimp only
  simp only [List.filter_append, List.filter_cons, List.filter_nil, List.filter_flatMap, fileActs_server,
    checkoutOutMark_server, safeWrite_server, List.nil_append, List.append_nil,
    Bool.false_eq_true, ↓reduceIte]
  simp [serverSide, event]

theorem runAOnF_wsNew (n : String) (json : Bool) (inp : Input) (o l : Bytes) (st : FState) :
    runAOnF (.wsNew n none json) inp o l st =
      (if !validWsName n then failA json s!"invalid workspace name {n}" else
       if !inp.files.isEmpty || !inp.base.isEmpty then failA json s!"workspace {n} already exists" else
       headWorkspace inp json n o l st) := rfl

theorem headWorkspace_one (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState)
    (f : ChangeId) (hf : st.frontier = [f]) :
    headWorkspace inp json n o l st = checkoutActs inp.now json n st (st.changeView f) (wsDir n) (.change f) := by
  unfold headWorkspace headCheckoutOf; rw [hf]

/-- **`planOnB` is `planOn` with the reply rendered by `renderB`.** -/
theorem planOnB_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) :
    planOnB now rt req S = let p := planOn now req S; (p.batch, p.server, renderB rt p.reply) := by
  unfold planOnB
  split
  · rename_i b w n json inp st hst
    split
    · rename_i hc
      split
      · rename_i f hf
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hv, hfi⟩, hba⟩ := hc
        have hacts : agentOn (.wsNew n none json) { inp with now := now } S =
            checkoutActs now json n st (st.changeView f) (wsDir n) (.change f) := by
          unfold agentOn
          rw [hst]
          dsimp only
          rw [runAOnF_wsNew, headWorkspace_one _ _ _ _ _ _ f hf]
          simp [hv, hfi, hba, ACmd.json]
        have hp : planOn now (.agent (.wsNew n none json) inp) S =
            ⟨none, [event now "workspace_new" [("workspace", .str n), ("base", (Base.change f).toJ)]],
              .acts ((checkoutActs now json n st (st.changeView f) (wsDir n) (.change f)).filter clientSide)⟩ := by
          simp only [planOn, hacts, batchOf_noAppend (checkoutActs_notAppend _ _ _ _ _ _ _),
            checkoutActs_server]
        rw [hp]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show wsNewBytes b now json n st f = renderB (.proto b w) (.acts _)
        unfold wsNewBytes renderB respForB respEncB
        apply congrArg (responseB 200 "application/octet-stream")
        apply BA.toList_inj
        rw [foldl_encB, foldl_actionEncB, checkoutItems_toAct, BCodec.encNatB_ok, BCodec.encNatB_ok,
          ← checkoutItems_toAct, List.length_map]
        simp only [BCodec.encNatB_ok, List.append_assoc]
      · rfl
    · rfl
  · rename_i b w n json inp st hst
    split
    · rename_i hc
      split
      · rename_i f hf
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hv, hfi⟩, hba⟩ := hc
        have hacts : agentOn (.wsView n json) { inp with now := now } S =
            checkoutMark now json n st (st.changeView f) (wsDir n) (viewMarker [f]) := by
          unfold agentOn
          rw [hst]
          dsimp only
          change (if !validWsName n then _ else if !inp.files.isEmpty || !inp.base.isEmpty then _ else _) = _
          simp only [headView, hf]
          simp [hv, hfi, hba, ACmd.json]
        have hp : planOn now (.agent (.wsView n json) inp) S =
            ⟨none, [event now "workspace_new" [("workspace", .str n), ("base", (viewMarker [f]).toJ)]],
              .acts ((checkoutMark now json n st (st.changeView f) (wsDir n) (viewMarker [f])).filter clientSide)⟩ := by
          simp only [planOn, hacts, batchOf_noAppend (checkoutMark_notAppend _ _ _ _ _ _ _),
            checkoutMark_server]
        rw [hp]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show wsNewBytesMark b now json n st f (viewMarker [f]) = renderB (.proto b w) (.acts _)
        unfold wsNewBytesMark renderB respForB respEncB
        apply congrArg (responseB 200 "application/octet-stream")
        apply BA.toList_inj
        rw [foldl_encB, foldl_actionEncB, checkoutItemsMark_toAct, BCodec.encNatB_ok, BCodec.encNatB_ok,
          ← checkoutItemsMark_toAct, List.length_map]
        simp only [BCodec.encNatB_ok, List.append_assoc]
      · rfl
    · rfl
  · rfl

end Mochi.Remote.WsNewB
