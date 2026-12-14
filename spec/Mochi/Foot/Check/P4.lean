import Mochi.Foot.Land
import Mochi.Foot.LandU

/-! C27-S4-P4's check on a Cove copy (board: C27-S4-P4): the land plan from the
reads and a footprint, against the daemon's plan on the loaded state. -/

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot

namespace P4Check

def pr (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def memoryKB (field : String) : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  for line in status.splitOn "\n" do
    if line.startsWith field then
      return ((line.drop field.length).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

/-- The workspace's files, `.mochi` left out, as the client reads them. -/
partial def walk (root : System.FilePath) (rel : List String) :
    IO (List (List String × ByteArray)) := do
  let mut out : List (List String × ByteArray) := []
  for e in ← root.readDir do
    let name := e.fileName
    if name == ".mochi" then continue
    if (← e.path.isDir) then
      out := out ++ (← walk e.path (rel ++ [name]))
    else
      out := out ++ [(rel ++ [name], ← IO.FS.readBinFile e.path)]
  return out

def readOpt (p : System.FilePath) : IO ByteArray := do
  if ← p.pathExists then IO.FS.readBinFile p else return ByteArray.empty

/-! ## Comparing two plans -/

def actData : Action → Nat × String × Bytes
  | .out b => (0, "", b)
  | .err m => (1, m, [])
  | .mkdir d => (2, d, [])
  | .append f b => (3, f, b)
  | .write f b => (4, f, b)
  | .appendAfter f b => (5, f, b)
  | .rmtree d => (6, d, [])
  | .exit n => (7, toString n, [])

def respData : Resp → Nat × List (Nat × String × Bytes) × Bytes × Bytes
  | .acts ms => (0, ms.map actData, [], [])
  | .store o l => (1, [], o, l)
  | .fail m => (2, [], m.toUTF8.toList, [])

def batchData (b : Option Crash.Batch) : Option (List Bytes × List Bytes) :=
  b.map fun x => (x.objs, x.recs)

/-- Which parts of two plans differ: the batch, the server's messages, the reply. -/
def planDiff (a b : Plan) : List String :=
  (if batchData a.batch == batchData b.batch then [] else ["batch"]) ++
  (if a.server.map actData == b.server.map actData then [] else ["server"]) ++
  (if respData a.reply == respData b.reply then [] else ["reply"])

/-! ## The run -/
/-- What the footprint must carry beyond the land's own keys: every stored
change. Two reasons, both the interface's:

* `FootOK2.texts` gives a text only through a change named in `Need`, and the
  base and head views render every live line of the tree, so every writer of a
  needed key has to be named; and
* the daemon's own landing reply reads every stored change
  (`Forge.Thin.storeOfT`), which is what P5's reply replaces.

So the land's footprint on Cove is the whole head: every change, the line ops
and texts of every live line. That is step (1) and (2) of C27-S4-D1 (the
mapped table of rendered head bytes), not this step; P4 is the plan's
equality, and this is the memory it costs until those land. -/
def needReplyAll : Rd → ChangeId → Need := fun R _ => ⟨[], R.storeOrder.toList⟩

/-- The footprint the comparison plans on: the fields `Rd` answers, built from
the reads, with four taken from the loaded state.

* `snaps`: `FootOK2.snaps` asks for `F.snapAt i p = st.snapAt i p` at every
  named change and every named key *together*, so a land, which names every
  live key and (for its texts, above) every change, asks for |main| × |keys| =
  16,894 × about 2,000 = 34 M snapshot entries on Cove. `Need` cannot say which
  keys a change is named for, so that map is not something a daemon could build
  per request; the board records the gap.
* `treeOps`, `treeIds`, `lineOps`: P3 already proves these are exactly what the
  reads give (`treeOpsRd_eq`, `treeIdsRd_eq`, `lineOpsRd_eq`), and rebuilding
  them here for every one of the 16,894 changes costs about eleven minutes and
  tests P3's theorems again rather than this part.

All four are the loaded state's own values, so `FootOK2` holds of them. What
this check does build from the reads is the object inventory, the change
objects, the head at every needed key, the line ops and ancestors of those
keys, and their texts: what the plan actually reads. -/
def footFor (st : FState) (R : Rd) (hashes : List Hash) (N : Need) : FState where
  main := R.main
  mainSet := Std.HashSet.ofList R.main.toList
  storeOrder := R.storeOrder
  nextId := R.nextId
  nextChange := R.nextChange
  headIs := R.headIs
  log := R.log
  objs := ⟨hashes.map fun h => (h, ByteArray.empty)⟩
  changes := KeyEnv.buildMap R.obj N.changes
  treeOps := st.treeOps
  treeIds := st.treeIds
  lineOps := st.lineOps
  snaps := st.snaps
  head := keyMap R.head N.keys
  env := ⟨KeyEnv.buildMap R.op (keyOpIds R N.keys), KeyEnv.buildMap R.anc (ancIds R N)⟩
  texts := KeyEnv.buildMap R.text (textIds R N)

def reads (st : FState) : Rd :=
  let wix := writersIx st
  { Rd.ofState st with writers := fun p => wix.getD p [] }

structure Case where
  label : String
  inp : InputB

def mkReq (ws ag it : String) (i : InputB) : ReqB :=
  .agent (.land ws (some ag) it [] false) i

/-- One case: the daemon's plan on the loaded state, the part's plan on the
footprint the reads say it needs, and their difference. A `Plan` is built
lazily, so each side is forced (compared with itself) before the clock and the
resident reading that follow it; the footprint side's increment is therefore
the footprint and the plan on it, with the loaded state's own plan already
forced and its allocations already counted in `before`. -/
def one (st : FState) (R : Rd) (ob lb : ByteArray) (now : Nat) (ws ag : String) (c : Case) :
    IO Nat := do
  let req := mkReq ws ag c.label c.inp
  let hashes := st.objs.objs.map (·.1)
  let t0 ← IO.monoMsNow
  let full := daemonPlanU true none now req ⟨ob, lb, .ok st⟩
  let fullD := (batchData full.batch, full.server.map actData, respData full.reply)
  let fullForced := fullD == fullD
  let t1 ← IO.monoMsNow
  pr s!"case {c.label}: daemon plan on the loaded state {t1 - t0} ms (forced {fullForced})"
  let N := needLand needReplyAll R req
  let before ← memoryKB "VmRSS:"
  let t2 ← IO.monoMsNow
  let F := footFor st R hashes N
  let foot := planLandFU daemonReplyF true none now R req ⟨ob, lb, .ok F⟩
  let footD := (batchData foot.batch, foot.server.map actData, respData foot.reply)
  let footForced := footD == footD
  let t3 ← IO.monoMsNow
  let after ← memoryKB "VmRSS:"
  let d := if fullD == footD then [] else planDiff full foot
  pr s!"case {c.label}: footprint keys {N.keys.length}, changes {N.changes.length}; \
plan on the footprint {t3 - t2} ms (forced {footForced}); resident increment {after - before} kB"
  if !d.isEmpty then pr s!"mismatch {c.label}: {String.intercalate ", " d}"
  return if d.isEmpty then 0 else 1

/-- One line appended to the workspace's largest file: the one-line edit. -/
def editOne (files : List (List String × ByteArray)) : List (List String × ByteArray) :=
  match files.filter (fun f => f.1.length == 1 && f.2.size > 0 && f.2.size < 200000) with
  | [] => files
  | (p, _) :: _ => files.map fun f =>
      if f.1 == p then (f.1, f.2 ++ "-- C27-S4-P4 check\n".toUTF8) else f

def run (dir ws : String) : IO UInt32 := do
  unless ← (System.FilePath.mk s!"{ws}/.mochi/base").pathExists do
    throw (IO.userError s!"workspace base missing: {ws}")
  pr "footcheck_p4: planLandFU on a footprint vs daemonPlanU on the loaded state"
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let files ← walk (System.FilePath.mk ws) []
  let base ← readOpt s!"{ws}/.mochi/base"
  let rds ← readOpt s!"{ws}/.mochi/reads"
  let pinned ← readOpt s!"{dir}/.mochi/pinned"
  let facts ← readOpt s!"{dir}/.mochi/facts"
  let wsFacts ← readOpt s!"{ws}/.mochi/facts"
  let imports ← readOpt s!"{ws}/.mochi/imports"
  let start ← IO.monoMsNow
  let .ok st := FState.loadB ob lb | throw (IO.userError "store load failed")
  pr s!"loaded {st.storeOrder.size} changes in {(← IO.monoMsNow) - start} ms; \
hotGate {hotGate st}; files {files.length}"
  let R := reads st
  let now := 1765000000
  let mkInp := fun (fs : List (List String × ByteArray)) (b : ByteArray) =>
    ({ files := fs, base := b, reads := rds, pinned := pinned, facts := facts,
       wsFacts := wsFacts, mark := "", imports := imports, now := now } : InputB)
  -- an older base: the landed change before the head of `main`. A base five
  -- changes back makes the daemon's own plan on the loaded state run for over
  -- 85 minutes on Cove (measured, 2026-12-11), so the comparison uses one.
  let older : Option ChangeId := st.main[st.main.size - 2]?
  let olderBase : ByteArray := match older with
    | some n => s!"{n}\n".toUTF8
    | none => base
  let edited := editOne files
  let mut bad := 0
  let mut done := 0
  let step := fun (b d : Nat) => do
    pr s!"after {d} case(s): mismatches {b}; process peak {(← memoryKB "VmHWM:")} kB"
  bad := bad + (← one st R ob lb now "s4p4" "footcheck-p4"
    { label := "one-line edit", inp := mkInp edited base })
  done := done + 1
  step bad done
  -- the retry: apply the first land's batch, then plan the same request again
  let req1 := mkReq "s4p4" "footcheck-p4" "one-line edit" (mkInp edited base)
  let p1 := daemonPlanU true none now req1 ⟨ob, lb, .ok st⟩
  match p1.batch with
  | none => pr "retry: the first land planned no batch; retry case skipped"
  | some b =>
    match st.extend b.objs b.recs with
    | .error e => pr s!"retry: the first land does not extend ({e}); retry case skipped"
    | .ok st1 =>
      let ob1 := ob ++ (frames b.objs).toByteArray
      let lb1 := lb ++ (frames b.recs).toByteArray
      let R1 := reads st1
      bad := bad + (← one st1 R1 ob1 lb1 now "s4p4" "footcheck-p4"
        { label := "retry of the first land", inp := mkInp edited base })
      done := done + 1
      step bad done
  bad := bad + (← one st R ob lb now "s4p4" "footcheck-p4"
    { label := "older base", inp := mkInp edited olderBase })
  done := done + 1
  pr s!"cases {done}"
  pr s!"process peak {(← memoryKB "VmHWM:")} kB"
  pr s!"mismatches {bad}"
  return if bad == 0 then 0 else 1

end P4Check

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, ws] => P4Check.run dir ws
  | _ => IO.eprintln "usage: footcheck_p4 STORE WORKSPACE"; return 1
