import Mochi.Remote.ResolveRefusalPacked
import Mochi.Impl.Agent.FramesBridge

/-! Permanent regression for A
and an unchanged replay control for the separately approved B work. No filesystem/store action is executed: only the current
planners and pure Disk/Batch model run. The seed uses valid core snapshots and
merge commands. All refusal/retry requests have a real, nonempty ID list. -/
namespace ResolveRefusalGuardTest
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge.Json

def files (a b : String) : List (List String × Bytes) :=
  [(["a"], (a ++ "\n").toUTF8.toList), (["b"], (b ++ "\n").toUTF8.toList)]

def step (d : Disk) (fs : List (List String × Bytes)) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) : Disk :=
  let cid := match FState.load d.objs d.log with | .ok st => st.nextChange | .error _ => 0
  d.performAll (landStore d.objs d.log fs "fixture" ag it rd on cid)

def seed : Disk :=
  step (step (step ⟨[], []⟩ (files "a0" "b0") none "setup" "seed" [])
    (files "a0" "b1") (some 1) "y" "edit" [])
    (files "a1" "b0") (some 1) "x" "edit" [["b"]]

def ready : Disk :=
  seed.performAll (Fast.run (.mergeHeads "fixture" "join") seed.objs seed.log [])

def input : Input :=
  { files := files "a1" "b1", base := (Base.change 4).render.toUTF8.toList,
    reads := "a\n".toUTF8.toList }
def refusedCmd : ACmd := .resolve ["L3"] "worker" "" [] true
def successCmd : ACmd := .resolve ["L3"] "worker" "" [["b"]] true

def loaded (d : Disk) : IO FState :=
  match FState.load d.objs d.log with
  | .ok st => pure st
  | .error e => throw (IO.userError e)

def applyBatch (d : Disk) (b : Crash.Batch) : Disk :=
  ⟨d.objs ++ frames b.objs, d.log ++ frames b.recs⟩

def reply (acts : List Action) : Option (List (String × J)) :=
  acts.findSome? fun a => match a with
  | .out bytes => match parse (String.fromUTF8! bytes.toByteArray).trimAscii.toString.toList with
    | some (.obj kv) => some kv
    | _ => none
  | _ => none

def field (acts : List Action) (key : String) : Option J :=
  (reply acts).bind (·.lookup key)

def fieldIs (acts : List Action) (key : String) (expected : J) : Bool :=
  (field acts key).any fun actual => actual.enc == expected.enc

def noEffect (acts : List Action) : Bool :=
  (appendsOf acts).isEmpty && (writesOf acts).isEmpty &&
    (rmtreesOf acts).isEmpty && (eventsOf acts).isEmpty

def daemon (cmd : ACmd) (inp : Input) (d : Disk) : Plan :=
  let req := Req.agent cmd inp
  ResolveSides.forReq req ⟨fun _ => FState.load d.objs d.log⟩
    (planOn 0 req (Snap.boot d.objs d.log))

def check (count : IO.Ref Nat) (ok : Bool) (label : String) : IO Unit := do
  if !ok then throw (IO.userError s!"FAIL {label}")
  count.modify (· + 1)
  IO.println s!"PASS {label}"

def retryCheck (count : IO.Ref Nat) (tag : String) (cmd : ACmd) (d : Disk)
    (code : Nat) (opens : List J) : IO Unit := do
  let st ← loaded d
  check count (priorLanding st "worker" "resolve L3" (.change 4) input.files == some 5)
    s!"{tag}: priorLanding recognizes change 5, before validating current items"
  let old := ResolveSides.make cmd input d.objs d.log
  let (batch, acts) := ResolveRefusalGuard.pair cmd old
  let failed := code == exitUnresolved
  check count (batch.isNone && exitOf acts == some code) s!"{tag}: local retry exit/batch"
  check count ((if failed then fieldIs acts "committed" (.bool false) && (field acts "change").isNone
      else fieldIs acts "committed" (.bool true) && fieldIs acts "change" (.num 5)))
    s!"{tag}: local JSON commitment follows A-only policy"
  check count ((if failed then (field acts "open").isNone else fieldIs acts "open" (.arr opens))) s!"{tag}: local JSON open items"
  check count ((appendsOf acts).isEmpty && !(claimOf acts).committed)
    s!"{tag}: local retry's actual appends/Claim.committed are empty/false"
  check count ((writesOf acts).map (·.1) == (if failed then [] else [baseFile (wsDir "worker"), readsFile (wsDir "worker")]))
    s!"{tag}: metadata writes are absent on refusal, retained on success"
  check count ((if failed then (writesOf acts).lookup (baseFile (wsDir "worker")) == none &&
        (writesOf acts).lookup (readsFile (wsDir "worker")) == none
      else (writesOf acts).lookup (baseFile (wsDir "worker")) == some (Base.change 5).render.toUTF8.toList &&
        (writesOf acts).lookup (readsFile (wsDir "worker")) == some []))
    s!"{tag}: refused retry cannot bump base or clear reads"
  check count ((eventsOf acts).length == (if failed then 0 else 1) && noEffect acts == failed)
    s!"{tag}: refused retry emits no event and has NoEffect"
  let p := ResolveRefusalGuard.guardReq (.agent cmd input) (daemon cmd input d)
  let da := ResolveNoLoss.replyActs p
  check count (p.batch.isNone && exitOf da == some code) s!"{tag}: daemon retry exit/batch"
  check count ((if failed then fieldIs da "committed" (.bool false) && (field da "change").isNone
      else fieldIs da "committed" (.bool true) && fieldIs da "change" (.num 5)))
    s!"{tag}: daemon commitment follows A-only policy"
  check count ((writesOf da).map (·.1) == (if failed then [] else [baseFile (wsDir "worker"), readsFile (wsDir "worker")]) &&
      (eventsOf p.server).length == (if failed then 0 else 1) && noEffect (p.server ++ da) == failed)
    s!"{tag}: daemon refusal has no writes/events; success stays unchanged"
  IO.println s!"REGRESSION {tag}: exit={code}, batch=none, refusal_effect_free={failed}"

def main : IO Unit := do
  let count ← IO.mkRef 0
  let d := ready
  let st ← loaded d
  check count (st.nextChange == 5 && st.main.toList == [1, 2, 3, 4]) "coherent loaded seed has four landed changes"
  check count ((items st).toOption.any fun its => its.any fun i => i.id == "L3" && i.isOpen)
    "real nonempty L3 item starts open on stale b"
  let ref := runAOn refusedCmd input d.objs d.log st
  check count (exitOf ref == some exitUnresolved && refusalCode exitUnresolved &&
      !(appendsOf ref).isEmpty && !noEffect ref)
    "reference fresh resolve refuses after store appends (existing named exclusion)"
  let raw := Crash.batchOf ref
  let guarded := ResolveAtomic.guard refusedCmd ⟨raw.1, [], .acts raw.2⟩
  let rejection := ResolveNoLoss.replyActs guarded
  check count (guarded.batch.isNone && exitOf rejection == some exitUnresolved && noEffect rejection &&
      fieldIs rejection "committed" (.bool false))
    "control: atomic guard drops every effect of a newly planned refusing batch"
  let dp := daemon refusedCmd input d
  check count (dp.batch.isNone && dp.server.isEmpty && noEffect (ResolveNoLoss.replyActs dp) &&
      exitOf (ResolveNoLoss.replyActs dp) == some exitUnresolved)
    "control: daemon new-batch guard also drops every effect"
  -- A legitimate clean ordinary land can have the same user-supplied intent as
  -- a resolve. Only its batch is applied, modeling a lost reply before metadata
  -- acknowledgement. No .mochi file is edited to manufacture a stale base.
  let (collision, landActs) := ResolveSides.make (.land "worker" none "resolve L3" [] true)
    input d.objs d.log
  check count (collision.isSome && exitOf landActs == some exitOk)
    "clean ordinary land with user intent resolve L3 is admitted"
  let some cb := collision | throw (IO.userError "missing collision batch")
  let collided := applyBatch d cb
  let cs ← loaded collided
  check count ((items cs).toOption.any fun its => its.any fun i => i.id == "L3" && i.isOpen)
    "ordinary land does not reread b: L3 genuinely remains open"
  retryCheck count "REFUSAL-A" refusedCmd collided exitUnresolved [.str "L3"]
  let (accepted, success) := ResolveSides.make successCmd input d.objs d.log
  check count (accepted.isSome && exitOf success == some exitOk &&
      fieldIs success "resolved" (.arr [.str "L3"]) &&
      fieldIs success "committed" (.bool true) && fieldIs success "change" (.num 5))
    "control: real resolve rereads b, closes L3 and commits change 5"
  let some sb := accepted | throw (IO.userError "missing successful batch")
  let completed := applyBatch d sb
  let ss ← loaded completed
  check count ((items ss).toOption.any fun its => its.any fun i => i.id == "L3" && !i.isOpen)
    "successful resolution's loaded post-state really closes L3"
  retryCheck count "SUCCESS-B" successCmd completed exitOk []
  IO.println s!"resolve refusal regression: {← count.get} checks passed, mismatches 0 (A fixed; B replay semantics unchanged; no planned IO executed)"
end ResolveRefusalGuardTest

def main (args : List String) : IO Unit := do
  ResolveRefusalGuardTest.main
  if let [root] := args then
    let d := ResolveRefusalGuardTest.ready
    let (batch, _) := Mochi.Remote.ResolveSides.make
      (.land "worker" none "resolve L3" [] true) ResolveRefusalGuardTest.input d.objs d.log
    let some b := batch | throw (IO.userError "missing native regression batch")
    let d := ResolveRefusalGuardTest.applyBatch d b
    let root : System.FilePath := root
    IO.FS.createDirAll (root / ".mochi")
    IO.FS.createDirAll (root / "ws/worker/.mochi")
    IO.FS.writeBinFile (root / ".mochi/objects") d.objs.toByteArray
    IO.FS.writeBinFile (root / ".mochi/log") d.log.toByteArray
    IO.FS.writeFile (root / ".mochi/events.jsonl") ""
    IO.FS.writeBinFile (root / "ws/worker/.mochi/base") ResolveRefusalGuardTest.input.base.toByteArray
    IO.FS.writeBinFile (root / "ws/worker/.mochi/reads") ResolveRefusalGuardTest.input.reads.toByteArray
    IO.FS.writeFile (root / "ws/worker/a") "a1\n"
    IO.FS.writeFile (root / "ws/worker/b") "b1\n"

