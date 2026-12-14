import Mochi.Impl.Fast.SnapshotB
import Mochi.Remote.ResolveSeen
import Mochi.Hot.ReportPaths

/-! Client recovery data is separate from the store model. Preserve the exact
request bytes before refresh replaces a conflicted working file with one side.
The numbered sides are the existing spec's sideWrites, unchanged. -/
namespace Mochi.Remote.ResolveSides
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def ownPath (n : Nat) (p : List String) : List String :=
  ".mochi" :: "conflicts" :: p.dropLast ++ [s!"{p.getLast?.getD ""}.workspace-{n}"]

def own (dir : String) (n : Nat) (paths : List (List String)) (files : Workspace) : List Action :=
  paths.flatMap fun p => match files.lookup p with
  | none => []
  | some bytes => [mkParent dir (ownPath n p), safeWrite (underDir dir (ownPath n p)) bytes]

def lookupB (files : WorkspaceB) (p : List String) : Option Bytes :=
  (files.lookup p).map ByteArray.toList

theorem lookupB_eq (files : WorkspaceB) (p : List String) :
    lookupB files p = files.toW.lookup p := by
  exact (lookup_toW files p).symm

/-- Convert only the selected file, never the full workspace to byte lists. -/
def ownB (dir : String) (n : Nat) (paths : List (List String)) (files : WorkspaceB) : List Action :=
  paths.flatMap fun p => match lookupB files p with
  | none => []
  | some bytes => [mkParent dir (ownPath n p), safeWrite (underDir dir (ownPath n p)) bytes]

theorem ownB_eq (dir : String) (n : Nat) (paths : List (List String)) (files : WorkspaceB) :
    ownB dir n paths files = own dir n paths files.toW := by
  simp only [ownB, own, lookupB_eq]

theorem own_contains (dir : String) (n : Nat) (paths : List (List String)) (files : Workspace)
    (p : List String) (bytes : Bytes) (hp : p ∈ paths) (hf : files.lookup p = some bytes) :
    safeWrite (underDir dir (ownPath n p)) bytes ∈ own dir n paths files := by
  apply List.mem_flatMap.2
  exact ⟨p, hp, by simp [hf]⟩

theorem ownB_contains (dir : String) (n : Nat) (paths : List (List String)) (files : WorkspaceB)
    (p : List String) (bytes : Bytes) (hp : p ∈ paths) (hf : files.toW.lookup p = some bytes) :
    safeWrite (underDir dir (ownPath n p)) bytes ∈ ownB dir n paths files := by
  rw [ownB_eq]
  exact own_contains dir n paths files.toW p bytes hp hf

def conflicts (st : FState) : List (Nat × List String) :=
  conflictFilesH st ++ conflictFilesLenientH st

def extras (ws : String) (n : Nat) (files : WorkspaceB) (st : FState) (j : Bool) : List Action :=
  let fs := conflicts st
  if fs.isEmpty then [] else
    sideWrites st st.headView (wsDir ws) fs ++ ownB (wsDir ws) n (fs.map (·.2)) files ++
    (if j then [] else [say s!"conflict sides saved in {wsDir ws}/.mochi/conflicts/; *.workspace-N is your file before this command. Inspect the sides and edit the working file before resolving.\n"])

/-- Only display/workspace recovery actions are appended, never store actions. -/
def appendReply (p : Plan) (post : List Action) : Plan :=
  match p.reply with
  | .acts a => { p with reply := .acts (a ++ post) }
  | _ => p

theorem appendReply_batch (p : Plan) (post : List Action) :
    (appendReply p post).batch = p.batch := by cases h : p.reply <;> simp [appendReply, h]
theorem appendReply_server (p : Plan) (post : List Action) :
    (appendReply p post).server = p.server := by cases h : p.reply <;> simp [appendReply, h]
theorem appendReply_prefix (p : Plan) (post a : List Action) (h : p.reply = .acts a) :
    (appendReply p post).reply = .acts (a ++ post) := by simp [appendReply, h]
theorem appendReply_empty (p : Plan) : appendReply p [] = p := by
  cases p with
  | mk b s r => cases r <;> simp [appendReply]

/-- Save recovery data before any original workspace overwrite can run. -/
def prependReply (p : Plan) (pre : List Action) : Plan :=
  match p.reply with
  | .acts a => { p with reply := .acts (pre ++ a) }
  | _ => p

theorem prependReply_batch (p : Plan) (pre : List Action) :
    (prependReply p pre).batch = p.batch := by cases h : p.reply <;> simp [prependReply, h]
theorem prependReply_server (p : Plan) (pre : List Action) :
    (prependReply p pre).server = p.server := by cases h : p.reply <;> simp [prependReply, h]
theorem prependReply_suffix (p : Plan) (pre a : List Action) (h : p.reply = .acts a) :
    (prependReply p pre).reply = .acts (pre ++ a) := by simp [prependReply, h]

/-- This instruction is part of every flagged land reply, including a
recognized retry. It never depends on whether the reply has a new batch. -/
def landHint (ws : String) (j : Bool) (p : Plan) : Plan :=
  if j then p else
  match p.reply with
  | .acts a => if ResolveAtomic.exitCode a == some exitFlagged then
      appendReply p [say s!"next: mochi refresh {ws} before resolving. Conflicting sides will be in {wsDir ws}/.mochi/conflicts/; refresh also saves your current file as *.workspace-N. Inspect the sides, edit the working file, and run your tests before mochi resolve.\n"]
    else p
  | _ => p

theorem landHint_batch (ws : String) (j : Bool) (p : Plan) :
    (landHint ws j p).batch = p.batch := by
  unfold landHint
  repeat' first | split | exact appendReply_batch _ _ | rfl

theorem landHint_server (ws : String) (j : Bool) (p : Plan) :
    (landHint ws j p).server = p.server := by
  unfold landHint
  repeat' first | split | exact appendReply_server _ _ | rfl

def conflictsHint (p : Plan) : Plan :=
  match p.reply with
  | .acts a => if ResolveAtomic.exitCode a == some exitOpen then
      appendReply p [say "before resolving, run mochi refresh NAME. Conflicted files' sides are written under ws/NAME/.mochi/conflicts/, together with your saved workspace-N copy. Inspect and edit the working files, then run your tests and mochi resolve.\n"]
    else p
  | _ => p

theorem conflictsHint_batch (p : Plan) : (conflictsHint p).batch = p.batch := by
  unfold conflictsHint
  repeat' first | split | exact appendReply_batch _ _ | rfl

theorem conflictsHint_server (p : Plan) : (conflictsHint p).server = p.server := by
  unfold conflictsHint
  repeat' first | split | exact appendReply_server _ _ | rfl

def add (cmd : ACmd) (base : Bytes) (files : WorkspaceB) (before : Thunk (Except String FState)) (p : Plan) : Plan :=
  match cmd with
  | .land ws _ _ _ j => landHint ws j p
  | .conflicts j => if j then p else conflictsHint p
  | .refresh ws j =>
    if ResolveAtomic.failed p then p else
    match before.get with
    | .ok st => prependReply p (extras ws (match Base.parse base with | some (.change n) => n | _ => 0) files st j)
    | _ => p
  | _ => p

def addB (req : ReqB) (before : Thunk (Except String FState)) (p : Plan) : Plan :=
  match req with
  | .agent cmd inp => add cmd (bl inp.base) inp.files before p
  | _ => p

theorem own_notAppend (dir : String) (n : Nat) (paths : List (List String)) (files : Workspace) :
    (own dir n paths files).all WsNewB.notAppend = true := by
  simp only [own, List.all_flatMap, List.all_eq_true]
  intro p hp
  cases files.lookup p with
  | none => simp
  | some bytes =>
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rfl
    · exact WsNewB.safeWrite_notAppend _ _

theorem extras_notAppend (ws : String) (n : Nat) (files : WorkspaceB) (st : FState) (j : Bool) :
    (extras ws n files st j).all WsNewB.notAppend = true := by
  cases j <;> cases h : (conflicts st).isEmpty <;>
    simp [extras, h, sideWrites_notAppend, ownB_eq, own_notAppend, say, WsNewB.notAppend]

theorem add_batch (cmd : ACmd) (base : Bytes) (files : WorkspaceB) (before : Thunk (Except String FState)) (p : Plan) :
    (add cmd base files before p).batch = p.batch := by
  cases cmd <;> simp only [add]
  all_goals repeat' first | split | exact appendReply_batch _ _ | exact prependReply_batch _ _ | exact landHint_batch _ _ _ | exact conflictsHint_batch _ | rfl

theorem add_server (cmd : ACmd) (base : Bytes) (files : WorkspaceB) (before : Thunk (Except String FState)) (p : Plan) :
    (add cmd base files before p).server = p.server := by
  cases cmd <;> simp only [add]
  all_goals repeat' first | split | exact appendReply_server _ _ | exact prependReply_server _ _ | exact landHint_server _ _ _ | exact conflictsHint_server _ | rfl

/-- Resolve's admission remains exact: recovery data never alters a resolve. -/
theorem add_resolve (ids : List String) (ws it : String) (rd : List (List String))
    (j : Bool) (base : Bytes) (files : WorkspaceB) (before : Thunk (Except String FState)) (p : Plan) :
    add (.resolve ids ws it rd j) base files before p = p := rfl

/-- List-byte clients already hold the request bytes. Reuse only the selected
bytes instead of constructing arrays for every file in the workspace. -/
def extrasL (ws : String) (n : Nat) (files : Workspace) (st : FState) (j : Bool) : List Action :=
  let fs := conflicts st
  if fs.isEmpty then [] else
    sideWrites st st.headView (wsDir ws) fs ++ own (wsDir ws) n (fs.map (·.2)) files ++
    (if j then [] else [say s!"conflict sides saved in {wsDir ws}/.mochi/conflicts/; *.workspace-N is your file before this command. Inspect the sides and edit the working file before resolving.\n"])

theorem extrasL_eq (ws : String) (n : Nat) (files : Workspace) (st : FState) (j : Bool) :
    extrasL ws n files st j = extras ws n (files.map fun (p, bytes) => (p, bytes.toByteArray)) st j := by
  simp [extrasL, extras, ownB_eq, WorkspaceB.toW, List.map_map, Function.comp_def, BA.toList_eq, List.data_toByteArray]

def addL (cmd : ACmd) (base : Bytes) (files : Workspace) (before : Thunk (Except String FState)) (p : Plan) : Plan :=
  match cmd with
  | .land ws _ _ _ j => landHint ws j p
  | .conflicts j => if j then p else conflictsHint p
  | .refresh ws j =>
    if ResolveAtomic.failed p then p else
    match before.get with
    | .ok st => prependReply p (extrasL ws (match Base.parse base with | some (.change n) => n | _ => 0) files st j)
    | _ => p
  | _ => p

theorem addL_eq (cmd : ACmd) (base : Bytes) (files : Workspace)
    (before : Thunk (Except String FState)) (p : Plan) :
    addL cmd base files before p =
      add cmd base (files.map fun (p, bytes) => (p, bytes.toByteArray)) before p := by
  cases cmd <;> simp only [addL, add, extrasL_eq]

/-- The same policy for the connection-at-a-time HTTP interpreter. -/
def forReq (req : Req) (before : Thunk (Except String FState)) (p : Plan) : Plan :=
  match req with
  | .agent cmd inp =>
    let checked := ResolveSeen.loadedCmd cmd inp.base before (ResolveAtomic.guard cmd p)
    addL cmd inp.base inp.files before checked
  | _ => p

theorem forReq_batch (cmd : ACmd) (inp : Input)
    (before : Thunk (Except String FState)) (p : Plan) :
    (forReq (.agent cmd inp) before p).batch =
      (ResolveSeen.loadedCmd cmd inp.base before (ResolveAtomic.guard cmd p)).batch := by
  simp only [forReq, addL_eq, add_batch]

theorem forReq_failed (ids : List String) (ws it : String) (rd : List (List String))
    (j : Bool) (inp : Input) (before : Thunk (Except String FState)) (p : Plan)
    (b : Crash.Batch) (hb : p.batch = some b) (hf : ResolveAtomic.failed p = true) :
    forReq (.agent (.resolve ids ws it rd j) inp) before p =
      ResolveAtomic.guard (.resolve ids ws it rd j) p := by
  simp only [forReq, ResolveAtomic.guard, hb, hf, ↓reduceIte, ResolveAtomic.refusal,
    ResolveSeen.loadedCmd, addL]

def make (cmd : ACmd) (inp : Input) (o l : Bytes) : Option Crash.Batch × List Action :=
  let (b, a) := ResolveAtomic.make cmd inp o l
  let state := Thunk.mk fun _ => FState.load o l
  let checked := ResolveSeen.loadedCmd cmd inp.base state ⟨b, [], .acts a⟩
  let p := addL cmd inp.base inp.files state checked
  (p.batch, match p.reply with | .acts acts => acts | _ => a)

/-- The local store stays in byte arrays, including resolve's context reads. -/
def makeA (cmd : ACmd) (inp : Input) (ob lb : ByteArray) : Option Crash.Batch × List Action :=
  let (b, a) := ResolveAtomic.makeA cmd inp ob lb
  let state := Thunk.mk fun _ => FState.loadB ob lb
  let checked := ResolveSeen.loadedCmd cmd inp.base state ⟨b, [], .acts a⟩
  let p := addL cmd inp.base inp.files state checked
  (p.batch, match p.reply with | .acts acts => acts | _ => a)

theorem makeA_eq (cmd : ACmd) (inp : Input) (ob lb : ByteArray) :
    makeA cmd inp ob lb = make cmd inp ob.toList lb.toList := by
  simp only [makeA, make, ResolveAtomic.makeA_eq, loadB_eq]

#print axioms extrasL_eq
#print axioms addL_eq
#print axioms ownB_eq
#print axioms ownB_contains
#print axioms add_batch
#print axioms add_server
#print axioms add_resolve
#print axioms makeA_eq
end Mochi.Remote.ResolveSides
