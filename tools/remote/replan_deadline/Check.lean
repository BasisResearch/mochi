-- Appended to Mochid.lean by build.py; only the executable entry point is renamed.
-- The worker, planner, watchdog and native child transport are the actual source.
namespace DeadlineCheck

partial def burn (n acc : UInt64) : UInt64 :=
  if n == 0 then acc else burn (n-1) (acc*1664525+1013904223)

@[noinline] def value (now : Nat) (req : ReqB) : Plan :=
  match req with
  | .agent (.land "slow" _ _ _ _) _ =>
    let x := burn (2000000000 + now.toUInt64) 1
    ⟨some ⟨["must-not-append".toUTF8.toList],[]⟩,
      [Mochi.Impl.Agent.safeWrite "must-not-run" []], .fail s!"slow {x}"⟩
  | _ => ⟨none,[],.fail "fast finished"⟩

def request (name : String) : ReqB := .agent (.land name none "deadline regression" [] false) {}

def daemon : IO Daemon := do
  let d ← newFootDaemon ["--land-hard-ms","150","--plan-child-mb","3222","--plan-pool","2"]
  let memo := fun (m : Mochi.Remote.ReplanViews.Memo) (_ : Option (List (ChangeId × List Flag)))
    (_ : Option PreK) (_ : Option Mochi.Impl.Fast.TabI) (now : Nat) (req : ReqB) (_ : SnapT) =>
      (value now req,m)
  return {d with
    prov := false
    plan := (fun _ _ _ now req _ => value now req)
    planMemo := memo,
    planMemoBytes := ⟨fun m rows kept tab now req S ctx =>
      Mochi.Remote.ReplanPacketB.encode m ctx (memo m rows kept tab now req S), by intros; rfl⟩}

def job (name : String) (g : Nat) : IO Job := do
  let req := request name
  let j ← newFootJob req (.proto (encodeReq req.toReq) true)
  let cand ← IO.Promise.new
  -- The old generation is intentionally wrong: this must take the replan path.
  cand.resolve (.plan g req (value 0 (request "fast")))
  return {j with cand, now := 0}

def pin (d : Daemon) : IO SnapT := do
  let S := SnapT.boot [] []
  d.snap.set (some S)
  d.pub.set (some ⟨1,S,some [],none,none,← IO.mkRef []⟩)
  return S

def check (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

/-- Run the actual commit worker with a stale slow plan followed by a ready fast
one. No watchdog is needed: the child must end alone and the worker must continue. -/
def lane : IO Unit := do
  let d ← daemon
  let S ← pin d
  let slow ← job "slow" 0
  let fast ← job "fast" 0
  let beforeO ← IO.FS.readBinFile ".mochi/objects"
  let beforeL ← IO.FS.readBinFile ".mochi/log"
  discard <| d.jobs.send slow
  discard <| d.jobs.send fast
  let start ← IO.monoMsNow
  let work ← IO.asTask (prio := .dedicated) (worker d (.wal (.serve 0 0) (some S) none false) none)
  let refused ← IO.wait slow.answer.result!
  let elapsed := (← IO.monoMsNow)-start
  let expected := renderB slow.rt (.fail (capRefusal slow.req "time" ++ "(the server kept running)\n"))
  check (refused == expected) "slow replan was not refused at its deadline"
  let accepted ← IO.wait fast.answer.result!
  check (accepted == renderB fast.rt (.fail "fast finished")) "following ready request did not finish"
  check (elapsed < 2000) s!"150ms replan held the lane for {elapsed}ms"
  check ((← IO.FS.readBinFile ".mochi/objects") == beforeO) "capped replan appended objects"
  check ((← IO.FS.readBinFile ".mochi/log") == beforeL) "capped replan appended log"
  check (!(← System.FilePath.pathExists "must-not-run")) "capped replan ran server actions"
  d.jobs.close
  IO.ofExcept (← IO.wait work)
  IO.println s!"PASS stale slow replan: refused in {elapsed}ms, following request finished; objects/log/server effects unchanged"

/-- Exhaust only this test process's descriptors (run under ulimit -n 64).
A failed fork/pipe must refuse; it must never execute the slow parent fallback. -/
def noChild : IO Unit := do
  let d ← daemon
  let S ← pin d
  let slow ← job "slow" 0
  let mut held : Array IO.FS.Handle := #[]
  repeat
    try held := held.push (← IO.FS.Handle.mk "/dev/null" .read)
    catch _ => break
  let fast ← job "fast" 1
  discard <| d.jobs.send slow
  discard <| d.jobs.send fast
  let start ← IO.monoMsNow
  let work ← IO.asTask (prio := .dedicated) (worker d (.wal (.serve 0 0) (some S) none false) none)
  let bytes ← IO.wait slow.answer.result!
  let elapsed := (← IO.monoMsNow)-start
  let expected := renderB slow.rt (.fail (capRefusal slow.req "worker unavailable" ++ "(the server kept running)\n"))
  check (bytes == expected) "no-child worker did not refuse"
  check ((← IO.wait fast.answer.result!) == renderB fast.rt (.fail "fast finished"))
    "no-child refusal held following ready request"
  check (elapsed < 1000) "no-child fallback ran in parent"
  d.jobs.close
  IO.ofExcept (← IO.wait work)
  IO.println s!"PASS no child: refused in {elapsed}ms, following request finished; {held.size} held descriptors"

/-- A blocked parent prefix is refused while it is running, then released.
The daemon must survive beyond the old exit delay, retire the late result and
accept an ordinary following attempt. -/
def blockedPrefix : IO Unit := do
  let d0 ← daemon
  let d := {d0 with prov := true}
  let S ← pin d
  let j ← newFootJob (.agent (.resolve [] "blocked" "" [] false) {}) (.proto [4] true)
  let P : Pub := ⟨1,S,none,none,none,← IO.mkRef []⟩
  let locked ← IO.Promise.new
  let release ← IO.Promise.new
  let holder ← IO.asTask (prio := .dedicated) <| d.rowsM.atomically (m := IO) (β := Unit) do
    (locked.resolve () : IO Unit)
    (IO.wait release.result! : IO Unit)
  IO.wait locked.result!
  let beforeO ← IO.FS.readBinFile ".mochi/objects"
  let beforeL ← IO.FS.readBinFile ".mochi/log"
  let start ← IO.monoMsNow
  discard <| IO.asTask (prio := .dedicated) (watchdog d)
  let attempt ← IO.asTask (prio := .dedicated) (attemptIn d P j true)
  let bytes ← IO.wait j.answer.result!
  check (bytes == renderB j.rt (.fail (capRefusal j.req "time"))) "preparation deadline did not refuse"
  let elapsed := (← IO.monoMsNow)-start
  check (elapsed < 1000) "preparation deadline was only checked after completion"
  release.resolve ()
  IO.ofExcept (← IO.wait holder)
  let (late,_) ← IO.ofExcept (← IO.wait attempt)
  check (match late with | .capped _ => true | _ => false) "late parent result was accepted"
  IO.sleep 800
  check (← d.attempts.get).isEmpty "late attempt was not retired"
  let fast ← job "fast" 1
  let (next,_) ← attemptIn d {P with rows := some []} fast true
  check (next.gen? == some 1) "following attempt did not finish"
  check ((← IO.FS.readBinFile ".mochi/objects") == beforeO) "parent cap appended objects"
  check ((← IO.FS.readBinFile ".mochi/log") == beforeL) "parent cap appended log"
  check (!(← System.FilePath.pathExists "must-not-run")) "late parent ran actions"
  IO.println s!"PASS blocked preparation: refused in {elapsed}ms, daemon survives, late result capped, following attempt finishes"

/-- Exercise the actual serial parent fallback, whose completed machine result
must be discarded after the watchdog has answered. -/
def parent : IO Unit := do
  let d0 ← daemon
  let d := {d0 with child := false}
  let S ← pin d
  let j ← job "slow" 0
  let start ← IO.monoMsNow
  discard <| IO.asTask (prio := .dedicated) (watchdog d)
  let work ← IO.asTask (prio := .dedicated)
    (planHere d (.wal (.serve 0 0) (some S) none false)
      (fun _ => .wal (.serve 0 0) (some S) none false) j)
  let bytes ← IO.wait j.answer.result!
  let elapsed := (← IO.monoMsNow)-start
  check (bytes == renderB j.rt (.fail (capRefusal j.req "time"))) "parent computation not refused"
  check (elapsed < 1000) "parent cap missed live deadline"
  let result ← IO.ofExcept (← IO.wait work)
  check (match result with | .answered => true | _ => false) "late parent entered machine"
  IO.sleep 800
  check (!(← System.FilePath.pathExists "must-not-run")) "late parent ran actions"
  check ((← IO.FS.readBinFile ".mochi/objects").isEmpty) "parent appended objects"
  check ((← IO.FS.readBinFile ".mochi/log").isEmpty) "parent appended log"
  let fast ← job "fast" 1
  let (accepted,_) ← attemptIn d ⟨1,S,some [],none,none,← IO.mkRef []⟩ fast true
  check (accepted.gen? == some 1) "following parent attempt failed"
  IO.println s!"PASS parent plan: refusal {elapsed}ms; late machine result discarded; daemon survives and following request finishes"

/-- Native child completion changes phase without extending the absolute deadline.
Parent packet work is refused while the live daemon keeps serving. -/
def handoff (memory : Bool) : IO Unit := do
  let d0 ← daemon
  let d := {d0 with L := {d0.L with landMemBytes := if memory then 0 else d0.L.landMemBytes}}
  let j ← job "fast" 1
  let start ← IO.monoMsNow
  let deadline := if memory then start+60000 else start+150
  d.attempts.modify (·.insert 0 (start,if memory then some 0 else none,j,true,deadline,none))
  discard <| IO.asTask (prio := .dedicated) (watchdog d)
  IO.sleep 250
  check (!(← j.answer.isResolved)) "watchdog refused actual child phase"
  planningParent d 0
  let bytes ← IO.wait j.answer.result!
  let reason := if memory then "memory" else "time"
  check (bytes == renderB j.rt (.fail (capRefusal j.req reason))) "parent handoff not refused"
  -- The mapped fallback uses this same retagging; it must preserve the claim.
  planningParent d 0
  finishAttempt d 0 j
  check ((← j.refused.get) == some reason) "retirement lost watchdog claim"
  IO.sleep 800
  check (← d.attempts.get).isEmpty "handoff attempt not retired"
  IO.println s!"PASS child-to-parent {reason}: child exempt, unchanged deadline, refusal retained, daemon survives"

/-- Admission and pool wait can exceed the planning cap without expiring an
attempt that has not started. The attempt clock begins only after poolTake. -/
def queue : IO Unit := do
  let d ← daemon
  let S ← pin d
  let j0 ← job "fast" 1
  let j := {j0 with adm := 0}
  d.pool.set 0
  discard <| IO.asTask (prio := .dedicated) (watchdog d)
  let work ← IO.asTask (prio := .dedicated)
    (attemptIn d ⟨1,S,some [],none,none,← IO.mkRef []⟩ j true)
  IO.sleep 500
  check (← d.attempts.get).isEmpty "pool wait registered as planning time"
  check (!(← j.answer.isResolved)) "queue wait consumed planning cap"
  d.pool.set 1
  let (result,ms) ← IO.ofExcept (← IO.wait work)
  check (result.gen? == some 1) "fast request expired after waiting in queue"
  check (ms < 150) "pool wait included in elapsed planning time"
  IO.println s!"PASS queue excluded: waited500ms with150ms budget, accepted after {ms}ms planning"

/-- A real production snapshot and stale view candidate. Normal replies are
saved for baseline comparison; at150ms the full checkout must be refused before
its audit event. All stores are private fixture copies. -/
def production (capped : Bool) : IO Unit := do
  let d0 ← daemon
  let d := {d0 with L := {d0.L with landHardMs := if capped then 150 else 600000}}
  let ob ← IO.FS.readBinFile ".mochi/objects"
  let lb ← IO.FS.readBinFile ".mochi/log"
  let some (.pub S _, _) := Mochi.Remote.fastBootArraysRows ob lb .enoent
    | throw (IO.userError "production shared-row boot did not load")
  let .ok st := S.st | throw (IO.userError "production fixture did not load")
  check (st.frontier.length == 1) "production shortcut needs one frontier"
  IO.println s!"production fixture loaded: {st.main.size} landings"
  d.snap.set (some S)
  d.pub.set (some ⟨1,S,some [],none,none,← IO.mkRef []⟩)
  -- The real daemon already has its worker and shared publication before admission.
  let work ← IO.asTask (prio := .dedicated) (worker d (.wal (.serve ob.size lb.size) (some S) none false) none)
  let req : ReqB := .agent (.wsView "deadline-copy" false) {}
  let slow0 ← newFootJob req (.proto (encodeReq req.toReq) true)
  let cand ← IO.Promise.new
  let start ← IO.monoMsNow
  if capped then cand.resolve (.plan 0 req (value 0 (request "fast")))
  else
    let P : Pub := ⟨1,S,some [],none,none,← IO.mkRef []⟩
    let (value,ms) ← attemptIn d P {slow0 with now := 7} true
    slow0.planMs.set ms
    cand.resolve value
  let slow := {slow0 with cand, now := 7}
  let fast ← job "fast" 1
  discard <| d.jobs.send slow
  discard <| d.jobs.send fast
  let bytes ← IO.wait slow.answer.result!
  let elapsed := (← IO.monoMsNow)-start
  IO.eprintln s!"production attempt: {(← slow.phase.get)} response_ms={elapsed}"
  IO.FS.writeBinFile "reply.bin" bytes
  let following ← IO.wait fast.answer.result!
  d.jobs.close
  IO.ofExcept (← IO.wait work)
  if capped then
    let expected := renderB slow.rt (.fail (capRefusal slow.req "time" ++ "(the server kept running)\n"))
    check (bytes == expected) s!"production checkout was accepted after {elapsed}ms at150ms cap"
    check (elapsed < 2000) s!"production checkout deadline missed: {elapsed}ms"
  check (following == renderB fast.rt (.fail "fast finished"))
    "production checkout blocked following ready request"
  check ((← IO.FS.readBinFile ".mochi/objects") == ob) "production objects changed"
  check ((← IO.FS.readBinFile ".mochi/log") == lb) "production log changed"
  IO.println s!"PASS production stale checkout capped={capped} replan_ms={elapsed}, following ready request finished; objects/log unchanged"

/-- A real single-head checkout computed in the parent. Accepted bytes/actions
are compared with main; a late shortcut must never emit even its audit event. -/
def productionParent (capped : Bool) : IO Unit := do
  let d0 ← daemon
  let d := {d0 with child := false, L := {d0.L with landHardMs := if capped then 150 else 600000}}
  IO.eprintln "parent copy: constructing fixture"
  let ob ← IO.FS.readBinFile ".mochi/objects"
  let lb ← IO.FS.readBinFile ".mochi/log"
  let some (.pub S _) := Mochi.Remote.fastBootArrays ob lb .enoent
    | throw (IO.userError "production fixture did not load")
  IO.eprintln "parent copy: fixture ready"
  d.snap.set (some S)
  let req : ReqB := .agent (.wsView "parent-copy" false) {}
  let j0 ← newFootJob req (.proto (encodeReq req.toReq) true)
  let j := {j0 with now := 7}
  discard <| IO.asTask (prio := .dedicated) (watchdog d)
  let start ← IO.monoMsNow
  IO.eprintln "parent copy: entering planHere"
  let result ← planHere d (.wal (.serve ob.size lb.size) (some S) none false)
    (fun _ => .wal (.serve ob.size lb.size) (some S) none false) j
  IO.eprintln s!"parent copy: planHere returned answered={match result with | .answered => true | _ => false}"
  let bytes ← IO.wait j.answer.result!
  IO.eprintln "parent copy: reply ready"
  let elapsed := (← IO.monoMsNow)-start
  check (match result with | .answered => true | _ => false) "checkout did not use shortcut"
  IO.FS.writeBinFile "reply.bin" bytes
  if capped then
    check (bytes == renderB j.rt (.fail (capRefusal j.req "time"))) "late checkout accepted"
  IO.sleep 800
  check ((← IO.FS.readBinFile ".mochi/objects") == ob) "parent checkout changed objects"
  check ((← IO.FS.readBinFile ".mochi/log") == lb) "parent checkout changed log"
  IO.println s!"PASS production parent checkout capped={capped} elapsed_ms={elapsed}; daemon survives"

end DeadlineCheck

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["no-child"] => DeadlineCheck.noChild
    | ["prefix"] => DeadlineCheck.blockedPrefix
    | ["parent"] => DeadlineCheck.parent
    | ["handoff"] => DeadlineCheck.handoff false
    | ["memory"] => DeadlineCheck.handoff true
    | ["queue"] => DeadlineCheck.queue
    | ["production-parent-cap"] => DeadlineCheck.productionParent true
    | ["production-parent-normal"] => DeadlineCheck.productionParent false
    | ["production-cap"] => DeadlineCheck.production true
    | ["production-normal"] => DeadlineCheck.production false
    | [] => DeadlineCheck.lane
    | _ => throw (IO.userError "usage: check [no-child|prefix]")
    -- Tests start an intentionally infinite watchdog. End this private test process
    -- after all survival/late-result assertions; do not wait for its task at shutdown.
    IO.Process.exit 0
  catch e =>
    IO.eprintln s!"deadline test failed: {e}"
    IO.Process.exit 1
