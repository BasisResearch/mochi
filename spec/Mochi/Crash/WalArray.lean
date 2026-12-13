import Mochi.Impl.Fast.FrameStream
import Mochi.Crash.Cli

/-! The WAL's bytes in arrays. `nextB_eq` preserves every call, continuation,
input and observation of `walNext`, including recovery and failed writes. -/
namespace Mochi.Crash.ArrayWal
open Mochi.Impl Mochi.Impl.Fast

/-- Keep accepted framed bytes verbatim. Canonicality is checked by the core;
its certificates are erased. Commit never splits/re-encodes the object file. -/
structure BatchB where
  objs : ByteArray
  recs : ByteArray
  objsOK : valid objs.toList = objs.toList
  recsOK : valid recs.toList = recs.toList

def BatchB.toBatch (b : BatchB) : Batch :=
  ⟨readLog b.objs.toList, readLog b.recs.toList⟩

theorem canonicalFrames (xs : List Bytes) : valid (frames xs) = frames xs :=
  congrArg frames (readLog_frames xs)

def BatchB.ofBatch (b : Batch) : BatchB :=
  ⟨(frames b.objs).toByteArray, (frames b.recs).toByteArray,
    by simpa only [BA.toList_toByteArray] using canonicalFrames b.objs,
    by simpa only [BA.toList_toByteArray] using canonicalFrames b.recs⟩

theorem BatchB.objs_eq (b : BatchB) : b.objs.toList = frames b.toBatch.objs := b.objsOK.symm

theorem BatchB.recs_eq (b : BatchB) : b.recs.toList = frames b.toBatch.recs := b.recsOK.symm

theorem BatchB.objs_size (b : BatchB) : b.objs.size = (frames b.toBatch.objs).length := by
  rw [← BatchB.objs_eq, BA.length_toList]

theorem BatchB.recs_size (b : BatchB) : b.recs.size = (frames b.toBatch.recs).length := by
  rw [← BatchB.recs_eq, BA.length_toList]

theorem BatchB.to_of (b : Batch) : (BatchB.ofBatch b).toBatch = b := by
  cases b
  simp only [BatchB.ofBatch, BatchB.toBatch, BA.toList_toByteArray, readLog_frames]

inductive CallB where
  | read (f : Name)
  | create (f : Name)
  | rename (a b : Name)
  | write (f : Name) (off : Nat) (data : ByteArray)
  | append (f : Name) (data : ByteArray)
  | trunc (f : Name) (n : Nat)
  | fsync (f : Name)
  | unlink (f : Name)
  | mkdir | fsyncdir | fsyncparent

def CallB.toCall : CallB → Call
  | .read f => .read f
  | .create f => .create f
  | .rename a b => .rename a b
  | .write f n b => .write f n b.toList
  | .append f b => .append f b.toList
  | .trunc f n => .trunc f n
  | .fsync f => .fsync f
  | .unlink f => .unlink f
  | .mkdir => .mkdir
  | .fsyncdir => .fsyncdir
  | .fsyncparent => .fsyncparent

inductive RetB where
  | ok | eexist | enoent | err
  | data (b : ByteArray)
  | wrote (n : Nat)
  | short (n : Nat)

def RetB.toRet : RetB → Ret
  | .ok => .ok
  | .eexist => .eexist
  | .enoent => .enoent
  | .err => .err
  | .data b => .data b.toList
  | .wrote n => .wrote n
  | .short n => .short n

def RetB.ofRet : Ret → RetB
  | .ok => .ok
  | .eexist => .eexist
  | .enoent => .enoent
  | .err => .err
  | .data b => .data b.toByteArray
  | .wrote n => .wrote n
  | .short n => .short n

inductive ObsB where
  | begin (b : BatchB)
  | ack
  | recovered (o l : List ByteArray)

def ObsB.toObs : ObsB → Obs
  | .begin b => .begin b.toBatch
  | .ack => .ack
  | .recovered o l => .recovered (o.map ByteArray.toList) (l.map ByteArray.toList)

inductive CtlB where
  -- boot: read both files and the marker (nothing is created)
  | bootO
  | bootL (co : Option ByteArray)
  | bootD (co cl : Option ByteArray)
  /-- The fast path: the store is clean; report it. -/
  | fastRec (co cl : ByteArray)
  -- the slow path: make the store directory durable, mark the store, recover
  | mkdirS
  | markS
  | syncP
  -- recovery: read both files, creating a missing one
  | readO
  | createO
  | readL (co : ByteArray)
  | createL (co : ByteArray)
  -- copy file `f`'s valid frames to `f.tmp`, sync it, rename it over `f`
  | mkTmp (f : Name) (co cl : ByteArray)
  | clearTmp (f : Name) (co cl : ByteArray)
  | writeTmp (f : Name) (co cl : ByteArray)
  | syncTmp (f : Name) (co cl : ByteArray)
  | renameTmp (f : Name) (co cl : ByteArray)
  | syncDir (co cl : ByteArray)
  | unmark (co cl : ByteArray)
  | recovered (co cl : ByteArray)
  -- serving; `lo`, `ll` are the durable lengths of the two files
  | serve (lo ll : Nat)
  | begin (lo ll : Nat) (b : BatchB)
  | markB (lo ll : Nat) (b : BatchB)
  | appendO (lo ll : Nat) (b : BatchB)
  | syncO (lo ll : Nat) (b : BatchB)
  | appendL (lo ll : Nat) (b : BatchB)
  | syncL (lo ll : Nat) (b : BatchB)
  | ack (lo ll : Nat) (b : BatchB)
  -- repair `f` after a failed append or fsync: truncate to `n`, sync
  | repairTrunc (f : Name) (n lo ll : Nat)
  | repairSync (f : Name) (lo ll : Nat)
  -- the change is done (acknowledged or repaired): remove the marker
  | unmarkB (lo ll : Nat)
  | stop


def CtlB.toCtl : CtlB → Ctl
  | .bootO => .bootO
  | .bootL co => .bootL (co.map ByteArray.toList)
  | .bootD co cl => .bootD (co.map ByteArray.toList) (cl.map ByteArray.toList)
  | .fastRec co cl => .fastRec co.toList cl.toList
  | .mkdirS => .mkdirS
  | .markS => .markS
  | .syncP => .syncP
  | .readO => .readO
  | .createO => .createO
  | .readL co => .readL co.toList
  | .createL co => .createL co.toList
  | .mkTmp f co cl => .mkTmp f co.toList cl.toList
  | .clearTmp f co cl => .clearTmp f co.toList cl.toList
  | .writeTmp f co cl => .writeTmp f co.toList cl.toList
  | .syncTmp f co cl => .syncTmp f co.toList cl.toList
  | .renameTmp f co cl => .renameTmp f co.toList cl.toList
  | .syncDir co cl => .syncDir co.toList cl.toList
  | .unmark co cl => .unmark co.toList cl.toList
  | .recovered co cl => .recovered co.toList cl.toList
  | .serve lo ll => .serve lo ll
  | .begin lo ll b => .begin lo ll b.toBatch
  | .markB lo ll b => .markB lo ll b.toBatch
  | .appendO lo ll b => .appendO lo ll b.toBatch
  | .syncO lo ll b => .syncO lo ll b.toBatch
  | .appendL lo ll b => .appendL lo ll b.toBatch
  | .syncL lo ll b => .syncL lo ll b.toBatch
  | .ack lo ll b => .ack lo ll b.toBatch
  | .repairTrunc f n lo ll => .repairTrunc f n lo ll
  | .repairSync f lo ll => .repairSync f lo ll
  | .unmarkB lo ll => .unmarkB lo ll
  | .stop => .stop

inductive ActB where
  | call (c : CallB) (k : RetB → CtlB)
  | recv (k : BatchB → CtlB)
  | emit (o : ObsB) (k : CtlB)
  | stop

def ActB.toAct : ActB → Act Batch Obs Ctl
  | .call c k => .call c.toCall (fun r => (k (RetB.ofRet r)).toCtl)
  | .recv k => .recv (fun b => (k (BatchB.ofBatch b)).toCtl)
  | .emit o k => .emit o.toObs k.toCtl
  | .stop => .stop

def keepB (b : ByteArray) : ByteArray := framesB (readFramesB b 0).1

theorem readFrames_eq (b : ByteArray) :
    (readFramesB b 0).1.map ByteArray.toList = (readFrames b.toList).1 := by
  simpa only [List.drop_zero] using congrArg Prod.fst (readFramesB_eq b 0 (Nat.zero_le _)).1

theorem keepB_eq (b : ByteArray) : (keepB b).toList = valid b.toList := by
  simp only [keepB, framesB_toList, readFrames_eq, valid]

theorem keepB_size (b : ByteArray) : (keepB b).size = (valid b.toList).length := by
  rw [← keepB_eq, BA.length_toList]

def fastOK : Option ByteArray → Option ByteArray → RetB → Option (ByteArray × ByteArray)
  | some co, some cl, .enoent => if validStream co && validStream cl then some (co, cl) else none
  | _, _, _ => none

def nextB : CtlB → ActB
  | .bootO => .call (.read objF) fun
      | .data b => .bootL (some b)
      | _ => .bootL none
  | .bootL co => .call (.read logF) fun
      | .data b => .bootD co (some b)
      | _ => .bootD co none
  | .bootD co cl => .call (.read dirtyF) fun r =>
      match fastOK co cl r with
      | some (co, cl) => .fastRec co cl
      | none => .mkdirS
  | .fastRec co cl =>
      .emit (.recovered (readFramesB co 0).1 (readFramesB cl 0).1) (.serve co.size cl.size)
  | .mkdirS => .call .mkdir fun
      | .ok | .eexist => .markS
      | _ => .stop
  | .markS => .call (.create dirtyF) fun
      | .ok | .eexist => .syncP
      | _ => .stop
  | .syncP => .call .fsyncparent fun
      | .ok => .readO
      | _ => .stop
  | .readO => .call (.read objF) fun
      | .data b => .readL b
      | .enoent => .createO
      | _ => .stop
  | .createO => .call (.create objF) fun
      | .ok => .readL .empty
      | _ => .stop
  | .readL co => .call (.read logF) fun
      | .data b => .mkTmp objF co b
      | .enoent => .createL co
      | _ => .stop
  | .createL co => .call (.create logF) fun
      | .ok => .mkTmp objF co .empty
      | _ => .stop
  | .mkTmp f co cl => .call (.create (tmp f)) fun
      | .ok => .writeTmp f co cl
      | .eexist => .clearTmp f co cl
      | _ => .stop
  | .clearTmp f co cl => .call (.trunc (tmp f) 0) fun
      | .ok => .writeTmp f co cl
      | _ => .stop
  | .writeTmp f co cl => .call (.write (tmp f) 0 (keepB (if f = objF then co else cl))) fun
      | .wrote _ => .syncTmp f co cl
      | _ => .stop
  | .syncTmp f co cl => .call (.fsync (tmp f)) fun
      | .ok => .renameTmp f co cl
      | _ => .stop
  | .renameTmp f co cl => .call (.rename (tmp f) f) fun
      | .ok => if f = objF then .mkTmp logF co cl else .syncDir co cl
      | _ => .stop
  | .syncDir co cl => .call .fsyncdir fun
      | .ok => .unmark co cl
      | _ => .stop
  | .unmark co cl => .call (.unlink dirtyF) fun _ => .recovered co cl
  | .recovered co cl =>
      .emit (.recovered (readFramesB co 0).1 (readFramesB cl 0).1) (.serve (keepB co).size (keepB cl).size)
  | .serve lo ll => .recv fun b => .begin lo ll b
  | .begin lo ll b => .emit (.begin b) (.markB lo ll b)
  | .markB lo ll b => .call (.create dirtyF) fun
      | .ok | .eexist => .appendO lo ll b
      | _ => .stop
  | .appendO lo ll b => .call (.append objF b.objs) fun
      | .wrote _ => .syncO lo ll b
      | _ => .repairTrunc objF lo lo ll
  | .syncO lo ll b => .call (.fsync objF) fun
      | .ok => .appendL (lo + b.objs.size) ll b
      | _ => .repairTrunc objF lo lo ll
  | .appendL lo ll b => .call (.append logF b.recs) fun
      | .wrote _ => .syncL lo ll b
      | _ => .repairTrunc logF ll lo ll
  | .syncL lo ll b => .call (.fsync logF) fun
      | .ok => .ack lo ll b
      | _ => .repairTrunc logF ll lo ll
  | .ack lo ll b => .emit .ack (.unmarkB lo (ll + b.recs.size))
  | .repairTrunc f n lo ll => .call (.trunc f n) fun
      | .ok => .repairSync f lo ll
      | _ => .stop
  | .repairSync f lo ll => .call (.fsync f) fun
      | .ok => .unmarkB lo ll
      | _ => .stop
  | .unmarkB lo ll => .call (.unlink dirtyF) fun _ => .serve lo ll
  | .stop => .stop


theorem toList_ite (p : Prop) [Decidable p] (a b : ByteArray) :
    (if p then a else b).toList = if p then a.toList else b.toList := by split <;> rfl

theorem framesB_size (bs : List ByteArray) :
    (framesB bs).size = (frames (bs.map ByteArray.toList)).length := by
  rw [← framesB_toList, BA.length_toList]

/-- Exact equality after erasing the array representation. No cleanliness or
successful-system-call hypothesis: failed reads, recovery and repair are covered. -/
theorem nextB_eq (c : CtlB) : (nextB c).toAct = walNext c.toCtl := by
  cases c <;>
    simp only [nextB, ActB.toAct, CtlB.toCtl, CallB.toCall, ObsB.toObs,
      BatchB.objs_eq, BatchB.recs_eq, BatchB.objs_size, BatchB.recs_size, keepB_eq, keepB_size,
      readFrames_eq, BA.length_toList, toList_ite, walNext]
  case bootD co cl =>
    congr 1
    funext r
    cases co <;> cases cl <;> cases r <;>
      simp [RetB.ofRet, fastOK, Crash.fastOK, Bool.and_eq_true, validStream_eq, validB_iff]
    rename_i co cl
    by_cases h : valid co.toList = co.toList ∧ valid cl.toList = cl.toList <;> simp [h]
  case renameTmp f co cl =>
    congr 1
    funext r
    cases r <;> simp [RetB.ofRet]
    by_cases h : f = objF <;> simp [h]
  all_goals first
    | rfl
    | (congr 1; funext r; cases r <;>
        simp [RetB.ofRet, BatchB.to_of])

/-- Bytes returned at the same boot report that `loadedOf` observes. -/
def loaded (c : CtlB) : Option (ByteArray × ByteArray) :=
  match c with
  | .fastRec co cl => some (co, cl)
  | .recovered co cl => some (keepB co, keepB cl)
  | _ => none

theorem loaded_eq (c : CtlB) :
    (loaded c).map (fun p => (p.1.toList, p.2.toList)) = loadedOf c.toCtl := by
  cases c <;> simp [loaded, loadedOf, CtlB.toCtl, keepB_eq]

theorem ret_roundtrip (r : RetB) : RetB.ofRet r.toRet = r := by
  cases r <;> simp [RetB.toRet, RetB.ofRet]

theorem BatchB.ext {b c : BatchB} (ho : b.objs = c.objs) (hl : b.recs = c.recs) : b = c := by
  cases b
  cases c
  cases ho
  cases hl
  rfl

theorem batch_roundtrip (b : BatchB) : BatchB.ofBatch b.toBatch = b := by
  apply BatchB.ext
  · apply BA.toList_inj
    simpa only [BatchB.ofBatch, BA.toList_toByteArray] using b.objs_eq.symm
  · apply BA.toList_inj
    simpa only [BatchB.ofBatch, BA.toList_toByteArray] using b.recs_eq.symm

/-- Executions of the array machine, with the existing filesystem relation. -/
inductive RunB : CtlB → FS → List ObsB → CtlB → FS → Prop
  | refl {c fs} : RunB c fs [] c fs
  | call {c fs x k r fs' os c'' fs''} : nextB c = .call x k → Step fs x.toCall r.toRet fs' →
      RunB (k r) fs' os c'' fs'' → RunB c fs os c'' fs''
  | recv {c fs k b os c'' fs''} : nextB c = .recv k →
      RunB (k b) fs os c'' fs'' → RunB c fs os c'' fs''
  | emit {c fs o k os c'' fs''} : nextB c = .emit o k →
      RunB k fs os c'' fs'' → RunB c fs (o :: os) c'' fs''

/-- Array execution is an execution of the original WAL shell protocol.
Consequently `run_exec`, `cli_t10` and stability still apply. -/
theorem runB_refines {c c' : CtlB} {fs fs' : FS} {os : List ObsB}
    (h : RunB c fs os c' fs') : Run c.toCtl fs (os.map ObsB.toObs) c'.toCtl fs' := by
  induction h with
  | refl => exact .refl
  | @call c fs x k r fs1 os c1 fs2 hn hs _ ih =>
    have he := congrArg ActB.toAct hn
    rw [nextB_eq] at he
    simp only [ActB.toAct] at he
    exact .call he hs (by simpa only [ret_roundtrip] using ih)
  | @recv c fs k b os c1 fs2 hn _ ih =>
    have he := congrArg ActB.toAct hn
    rw [nextB_eq] at he
    simp only [ActB.toAct] at he
    exact .recv (v := b.toBatch) he (by simpa only [batch_roundtrip] using ih)
  | emit hn _ ih =>
    have he := congrArg ActB.toAct hn
    rw [nextB_eq] at he
    exact .emit he ih

#print axioms nextB_eq
#print axioms loaded_eq
#print axioms runB_refines

end Mochi.Crash.ArrayWal
