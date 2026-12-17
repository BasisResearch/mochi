import Mochi.Impl.Fast.Cli

/-!
# The head checkpoint

Loading by replaying the log costs time in the length of the history: every
object is re-hashed and re-decoded, every change re-submitted and re-landed,
every change's snapshot rebuilt. The checkpoint `.mochi/head` is the loaded
state itself, minus what the head does not need:

* every change, without its line texts (the texts of every line are kept once,
  in `texts`);
* the landing log `main`, `headIs`, and the head: for each key, the ids of its
  ops in order (line graphs are rebuilt by applying them, which gives the very
  same snapshot, `FL.Canon`);
* the hashes of the stored objects, for the collision check;
* the bytes of the log it covers, and the length of the objects file it covers.

No per-change snapshot is kept: commands that need one (`snapshot --on`,
`show --at`) load by full replay. A load reads `head` and `log`; it asks for
the objects file only when the log goes past the checkpoint, and then hashes
and replays only the records past it. A new checkpoint is written once 16
records are past the last one (`ckptEvery`), so at most 15 records are ever
replayed on top of a checkpoint, plus whatever a crash left unchecked.

**Validation.** A checkpoint is used only if it decodes, has the current
`version`, and the log reaches its `logLen` with its `lastFrame` ending the
covered part; anything else falls back to full replay. An earlier checkpoint
of this repository (left by a crash) or an undecodable file costs time but
never changes what `mochi` does (`runC_refines`, proved). A decodable
checkpoint from elsewhere whose length and last frame happen to match would
be trusted as is. It is written crash-safely (`Crash/CkptMain.lean`,
`ckpt_atomic`, proved: never torn or mixed).

**Cost.** Load no longer re-hashes or re-decodes objects, rebuilds per-change
snapshots, compares logs, or replays more than 15 records past the
checkpoint. It re-submits every change without its texts (linear in the
changes' size, with no quadratic step) to rebuild the op table and indexes
with exactly the maps the original submits built.
-/

namespace Mochi.Impl.Fast

open Codec Cli Mochi.Impl.TreeK Mochi.Impl.LinesS

/-- Checkpoint format version. -/
def ckptVersion : Nat := 2

structure Ckpt where
  version : Nat := ckptVersion
  /-- bytes of `.mochi/objects` covered -/
  objLen : Nat
  /-- bytes of `.mochi/log` covered, and the last frame among them -/
  logLen : Nat
  lastFrame : Bytes
  /-- every change, in store order, without line texts -/
  changes : List CObj
  main : List ChangeId
  head : List (Path × List Nat)
  headIs : Option ChangeId
  texts : List (Nat × ByteArray)
  hashes : List Hash
  /-- reserved for later versions (C11's compaction horizon), keyed by tag -/
  ext : List (Nat × Bytes) := []
  deriving Inhabited

def ckptC : Codec Ckpt :=
  iso (prod nat (prod nat (prod nat (prod bytes (prod (list cobjC) (prod (list nat)
      (prod (list (prod pathC (list nat))) (prod (option nat) (prod (list (prod nat barr))
      (prod (list bytes) (list (prod nat bytes))))))))))))
    (fun (v, a, b, c, d, e, f, g, h, i, x) => ⟨v, a, b, c, d, e, f, g, h, i, x⟩)
    (fun k => (k.version, k.objLen, k.logLen, k.lastFrame, k.changes, k.main, k.head, k.headIs, k.texts,
      k.hashes, k.ext)) fun _ => rfl

/-- A change without its line texts. -/
def CObj.strip (o : CObj) : CObj := { o with texts := [] }

namespace FState

/-- The checkpoint of a state, covering `objLen` bytes of objects and `logLen`
bytes of log, whose last frame is `lastFrame`. -/
def toCkpt (st : FState) (objLen logLen : Nat) (lastFrame : Bytes) : Ckpt where
  objLen := objLen
  logLen := logLen
  lastFrame := lastFrame
  changes := st.storeOrder.toList.filterMap fun c => st.changes[c]?.map CObj.strip
  main := st.main.toList
  head := st.head.toList.map fun (p, r) => (p, r.ids.toList)
  headIs := st.headIs
  texts := st.texts.toList
  hashes := st.objs.objs.map (·.1)

end FState

/-- The state a checkpoint stands for (its object store holds hashes only).
The bookkeeping is rebuilt by submitting the changes, without their texts, in
store order: the same insertions as the original submits, so the same maps;
no object is hashed or decoded, no change landed, no snapshot rebuilt but the
head (line graphs from their op ids). -/
def Ckpt.toState (k : Ckpt) : Option FState := do
  if k.version != ckptVersion then none
  let st ← k.changes.foldlM (fun st o => st.submit o) (default : FState)
  let treeById : Std.HashMap Nat Tree.Op :=
    st.treeOps.fold (fun m _ ops => ops.foldl (fun m o => m.insert o.id o) m) {}
  let head : PMapF := k.head.foldl (fun h (p, ids) => h.insert p (match p with
      | [] => .tree (ids.filterMap (treeById[·]?)).toArray (ids.foldl (fun s i => s.insert i) {})
      | _ :: _ => .lines (FL.apply st.env ids FL.empty))) {}
  pure { st with
    main := k.main.toArray
    mainSet := k.main.foldl (fun s i => s.insert i) {}
    head := head
    headIs := k.headIs
    snaps := match k.headIs with
      | some h => ({} : Std.HashMap ChangeId PMapF).insert h head
      | none => {}
    texts := k.texts.foldl (fun m (i, b) => m.insert i b) {}
    objs := ⟨k.hashes.map (·, ByteArray.empty)⟩ }

/-- The result of loading. -/
inductive Loaded where
  /-- `pending`: records replayed past the checkpoint. -/
  | ok (st : FState) (objLen : Nat) (pending : Nat)
  | needObjects
  | err (e : String)

/-- Full replay (needs the objects file). -/
def loadFull (objs : Option Bytes) (log : Bytes) : Loaded :=
  match objs with
  | none => .needObjects
  | some ob => match FState.load ob log with
    | .ok st => .ok st ob.length st.main.size
    | .error e => .err e

/-- Decode a checkpoint file: one frame holding a `Ckpt`. -/
def readCkpt (b : Bytes) : Option Ckpt :=
  match readFrames b with
  | ([p], []) => ckptC.decode p
  | _ => none

/-- The log length a checkpoint file claims to cover, read from its first
bytes only (frame length, `version`, `objLen`, `logLen`); nothing is checked. -/
def peekLog (b : Bytes) : Option (Nat × Bytes) := do
  let (_, r) ← decNat b
  let (_, r) ← decNat r
  let (_, r) ← decNat r
  decNat r

def peekLogLen (b : Bytes) : Option Nat := (peekLog b).map (·.1)

/-- Load from the checkpoint and the log suffix past it; full replay if the
checkpoint is missing, damaged or stale. -/
def loadC0 (ck log : Bytes) (objs : Option Bytes) : Loaded :=
  match readCkpt ck with
  | none => loadFull objs log
  | some k =>
    -- the log must reach `logLen`, and the frame ending there must be `lastFrame`
    let covered := log.take k.logLen
    if !(covered.length == k.logLen && covered.drop (k.logLen - k.lastFrame.length) == k.lastFrame) then
      loadFull objs log else
    match k.toState with
    | none => loadFull objs log
    | some st0 =>
      let suffix := log.drop k.logLen
      if suffix.isEmpty then .ok st0 k.objLen 0 else
      match objs with
      | none => .needObjects
      | some ob =>
        let (newObjs, otail) := readFrames (ob.drop k.objLen)
        if !otail.isEmpty then .err "torn tail in .mochi/objects (run `mochi recover`)" else
        match newObjs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st0.objs with
        | none => .err "hash collision in .mochi/objects"
        | some os => match readRecords Codec.bytes suffix with
          | (some rs, true) => match rs.foldlM FState.replay { st0 with objs := os } with
            | .ok st => .ok st ob.length rs.length
            | .error e => .err e
          | (_, false) => .err "torn tail in .mochi/log (run `mochi recover`)"
          | (none, _) => .err "undecodable record in .mochi/log"

/-- `loadC0`, but without the objects file it first reads only the
checkpoint's first bytes: unless they claim to cover the whole log, the
objects are needed anyway (records past the checkpoint, or a damaged or stale
checkpoint), so it asks for them without decoding the checkpoint. The shell
then decodes it once, not twice (`loadC_eq`: the same result). -/
def loadC (ck log : Bytes) (objs : Option Bytes) : Loaded :=
  if objs.isNone && peekLogLen ck != some log.length then .needObjects else loadC0 ck log objs

/-- What the shell must do: an `Action`, write the checkpoint (crash-safely),
or read the objects file and run again. -/
inductive CAct where
  | act (a : Action)
  | writeHead (b : Bytes)
  | needObjects

/-- Bytes a list of actions appends to `file`. -/
def appended (file : String) (acts : List Action) : Bytes :=
  acts.flatMap fun a => match a with
    | .append f b => if f = file then b else []
    | _ => []

/-- Commands that need a past change's snapshot load by full replay. -/
def needsFull : Cmd → Bool
  | .snapshot _ (some _) .. => true
  | .show (some _) _ => true
  | .mergeHeads .. => true
  | .chmods .. => true
  | _ => false

/-- Write a checkpoint once this many log records are past the last one. -/
def ckptEvery : Nat := 16

/-- Checkpoint the new state if `pending` records are past the checkpoint. -/
def ckptActs (pending : Nat) (st : FState) (objLen logLen : Nat) (lastFrame : Bytes) : List CAct :=
  if pending < ckptEvery then [] else [.writeHead (frame (ckptC.enc (st.toCkpt objLen logLen lastFrame)))]

/-- The last frame of appended log bytes `b` (a whole number of frames). -/
def lastFrameOf (b : Bytes) : Bytes := ((readFrames b).1.getLast?.map frame).getD []

/-- `Fast.run` with the checkpoint: same commands, same output. -/
def runC (cmd : Cmd) (ck log : Bytes) (objs : Option Bytes) (files : List (List String × Bytes)) :
    List CAct :=
  match cmd with
  | .init => (Fast.run .init [] [] []).map .act ++ [.writeHead []]
  | .recover => (Fast.run .recover (objs.getD []) log []).map .act
  | cmd =>
    match (if needsFull cmd then loadFull objs log else loadC ck log objs) with
    | .needObjects => [.needObjects]
    | .err e => [.act (.err (e ++ "\n"))]
    | .ok st objLen pending => match cmd with
      | .snapshot _ on ag it rd =>
        if !wfB (mkWorkspace files) then [.act (.err "the directory is not a valid workspace\n")] else
        match st.doSnapshot (mkWorkspace files) on ag it rd with
        | .ok (st', acts) => acts.map .act ++
            ckptActs (pending + (if on.isNone then 2 else 1)) st'
              (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      | .mergeHeads ag it => match st.doMergeHeads ag it with
        | .ok (st', acts) => acts.map .act ++
            ckptActs (pending + 2) st'
              (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      -- C27-R-modes-land: a mode change appends the same two records as a merge-heads
      | .chmods ag it ops => match st.doChmods ops ag it with
        | .ok (st', acts) => acts.map .act ++
            ckptActs (pending + 2) st'
              (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      | .log => st.showLog.map .act
      | .show none p => (FState.showView st.headView p).map .act
      | .show (some i) p =>
        if st.mainSet.contains i then (FState.showView (st.changeView i) p).map .act
        else [.act (.err s!"change {i} has not landed\n")]
      | .merge c => match st.land c with
        | some st' =>
          let r := writeRecords Codec.bytes [.land c]
          [.act (.append logFile r), .act (say s!"change {c} landed\n")] ++
            ckptActs (pending + 1) st' objLen (log.length + r.length) (lastFrameOf r)
        | none => [.act (.err s!"cannot land change {c}\n")]
      | _ => []

end Mochi.Impl.Fast
