import Mochi.Foot.Reply
import Mochi.Foot.Build
import Mochi.Hot.StaleG

/-! Six real line-edit landings over the Cove fixture, including one older base
with a stale read. A separate small fixture exercises conflicting sides, avoiding
the reference formatter's naive reachability over Cove's entire history.
The oracle state is resident for comparison; memory is sampled around the
footprint build and reply, so the reported increment is not daemon total RSS. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot

namespace P5Check

def memoryKB (field : String) : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith field then
      return ((line.drop field.length).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

def measure {α : Type} (f : Unit → α) : IO (α × Nat × Nat) := do
  let before ← memoryKB "VmRSS:"
  let peak ← IO.mkRef before
  let active ← IO.mkRef true
  let sampler ← IO.asTask (do
    while ← active.get do
      peak.set (max (← peak.get) (← memoryKB "VmRSS:"))
      IO.sleep 1) .dedicated
  let start ← IO.monoMsNow
  let box ← IO.mkRef (f ())
  let value ← box.get
  let after ← memoryKB "VmRSS:"
  let elapsed := (← IO.monoMsNow) - start
  active.set false
  let .ok () ← IO.wait sampler | throw (IO.userError "sampler failed")
  return (value, max after (← peak.get) - before, elapsed)

def sameActions (a b : List Action) : Bool :=
  a.length == b.length &&
  eqB (a.foldl (fun buf act => actionEncB act buf) ByteArray.empty)
      (b.foldl (fun buf act => actionEncB act buf) ByteArray.empty)

def extra : FState → List (Change R) → Change R → Report →
    List Action × List (String × Forge.Json.J) × Nat :=
  fun st _ _ _ => ([], [("next_id", .num st.nextId)], 0)

/-- Keep objects and records as well as the core submit/land state. -/
def appendLand (st : FState) (o : CObj) : Option FState := do
  let (h, objs) ← st.objs.putObj cobjC o
  let submitted ← ({ st with objs := objs } : FState).submit o
  let landed ← submitted.land o.id
  return { landed with log := st.log ++ [.submit h, .land o.id] }

def reportFor (st : FState) (o : CObj) : Change R × Report :=
  let wix := writersIx st
  let positions := storePos st
  let X : HotL := ⟨fun p => wix.getD p [], fun i => positions.getD i 0,
    fun i => (mainPos st).getD i 0, linBits st⟩
  let c := expandF st o
  let stale := staleGen st X (Forge.Thin.thin c)
  let conflicts := (keys c).filter fun p => !headClean st p
  (c, ⟨flagList (!stale.isEmpty) (!conflicts.isEmpty), stale, conflicts⟩)

/-- Both branches write after the same original line, so neither orders the
other. Require the conflict and its two maximal sides before comparing replies. -/
def smallConflict : IO Nat := do
  let root : CObj := ⟨1, [], [], ⟨"seed", "file"⟩,
    [.tree 1 (.mk .root "tiny.txt" .file), .line "f" ["1"] 2 (.ins .start .stop)],
    [(2, "base".toUTF8)]⟩
  let left : CObj := ⟨2, [1], [fileKey 1], ⟨"left", "branch"⟩,
    [.line "f" ["1"] 3 (.ins (.atom 2) .stop)], [(3, "left".toUTF8)]⟩
  let right : CObj := ⟨3, [1], [fileKey 1], ⟨"right", "branch"⟩,
    [.line "f" ["1"] 4 (.ins (.atom 2) .stop)], [(4, "right".toUTF8)]⟩
  let some s0 := appendLand (default : FState) root | throw (IO.userError "seed refused")
  let some s1 := appendLand s0 left | throw (IO.userError "left refused")
  let some st := appendLand s1 right | throw (IO.userError "right refused")
  let (c, r) := reportFor st right
  let sd := Agent.sidesT st 1
  unless !r.conflicts.isEmpty && sd.length == 2 do
    throw (IO.userError "small conflict fixture did not produce two sides")
  let R2 := Rd.ofState st
  let F := build (⟨R2, st.objs.objs.map (·.1)⟩ : BuildRd) (needReply R2 c.id)
  let mut bad := 0
  for json in [false, true] do
    for retry in [false, true] do
      let inp : Input := { base := "1\n".toUTF8.toList, now := 270500 }
      let want := landReplyOfO inp json "small" "ws/small" c.id extra [] retry (.ok (st, c, r))
      let got := replyF R2 inp json "small" "ws/small" c.id extra [] retry (.ok (F, c, r))
      if !sameActions got want then bad := bad + 1
  IO.println s!"small conflict: 2 sides; 4 comparisons; mismatches {bad}"
  (← IO.getStdout).flush
  return bad

/-- Pick a small, clean, nonempty source file. The edit and old-base case
must actually generate a stale side rather than silently checking no files. -/
def choose (st : FState) : Option (Nat × List String) :=
  (ReplyRd.livePairs (ReplyRd.ofView st.headView)).find? fun (_, p) =>
    p == [".clang-format"]

def run (dir ws : String) : IO UInt32 := do
  unless ← (System.FilePath.mk s!"{ws}/.mochi/base").pathExists do
    throw (IO.userError "workspace fixture base is missing")
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  IO.println "loading Cove state"
  (← IO.getStdout).flush
  let .ok initial := FState.loadB ob lb | throw (IO.userError "Cove load failed")
  IO.println s!"loaded {initial.storeOrder.size} changes; selecting .clang-format"
  (← IO.getStdout).flush
  let some (f, path) := choose initial | throw (IO.userError "no suitable source file")
  IO.println s!"loaded {initial.storeOrder.size} changes; editing {pathStr path} (F{f})"
  (← IO.getStdout).flush
  let key := fileKey f
  let some base0 := initial.main.toList.getLast? | throw (IO.userError "empty main")
  let mut st := initial
  let mut checks := 0
  let mut bad ← smallConflict
  let mut peak := 0
  let mut oldStale := false
  for step in [0:6] do
    let base := if step == 3 then base0 else st.main.toList.getLast!
    IO.println s!"landing {step}: base graph"
    (← IO.getStdout).flush
    let v := st.changeView base
    -- After the older-base fork, continue its edited file. Its snapshot has
    -- not seen the earlier .clang-format edits, which remain stale reads.
    let target := if step >= 3 then
      (ReplyRd.livePairs (ReplyRd.ofView v)).find? (fun (_, p) => p == [".editorconfig"]) |>.map (·.1)
      else some f
    let some target := target | throw (IO.userError "older-base target is missing")
    let some ids := FL.flatten st.env (v.get (fileKey target)).asLines | throw (IO.userError "base file conflicted")
    let up := match ids.getLast? with | none => Lines.Anchor.start | some x => .atom x
    let id := st.nextId
    let cid := st.nextChange
    let o : CObj := ⟨cid, [base], [key], ⟨"footcheck-p5", s!"line {step}"⟩,
      [.line "f" [toString target] id (.ins up .stop)], [(id, s!"C27-S4-P5 line {step}".toUTF8)]⟩
    IO.println s!"landing {step}: submit"
    (← IO.getStdout).flush
    let some landed := appendLand st o | throw (IO.userError "submit/land refused")
    st := landed
    IO.println s!"prepared landing {step}; building writer index"
    (← IO.getStdout).flush
    let wix := writersIx st
    let positions := storePos st
    let X : HotL := ⟨fun p => wix.getD p [], fun i => positions.getD i 0, fun i => (mainPos st).getD i 0, linBits st⟩
    let c := expandF st o
    let stale := staleGen st X (Forge.Thin.thin c)
    let conflicts := (keys c).filter fun p => !headClean st p
    let r : Report := ⟨flagList (!stale.isEmpty) (!conflicts.isEmpty), stale, conflicts⟩
    if step == 3 then
      oldStale := !r.staleBy.isEmpty
      unless r.conflicts.isEmpty do throw (IO.userError "older-base Cove case unexpectedly conflicted")
    let R2 := { Rd.ofState st with writers := fun p => wix.getD p [] }
    let N := needReply R2 c.id
    let hashes := st.objs.objs.map (·.1)
    let inp : Input := { base := (Base.change base).render.toUTF8.toList, now := 270405 + step }
    for json in [false, true] do
      for retry in [false, true] do
        IO.println s!"reference reply {step} json={json} retry={retry}"
        (← IO.getStdout).flush
        let want := landReplyOfO inp json "footcheck-p5" "ws/footcheck-p5" cid extra [] retry (.ok (st, c, r))
        let (got, growth, elapsed) ← measure fun _ =>
          let F := build (⟨R2, hashes⟩ : BuildRd) N
          replyF R2 inp json "footcheck-p5" "ws/footcheck-p5" cid extra [] retry (.ok (F, c, r))
        checks := checks + 1
        peak := max peak growth
        if !sameActions got want then
          IO.println s!"mismatch step {step} json={json} retry={retry}"
          bad := bad + 1
        IO.println s!"land {step} json={json} retry={retry}: {elapsed} ms; sampled footprint increment {growth} kB"
        (← IO.getStdout).flush
  if !oldStale then
    IO.println "mismatch: older-base landing produced no stale witness"
    bad := bad + 1
  -- A planted changed exit must be rejected by the action comparator.
  if sameActions [.exit 0] [.exit 1] then
    IO.println "mismatch: comparator accepted a planted changed exit"
    bad := bad + 1
  if checks != 24 then bad := bad + 1
  IO.println s!"landings 6; comparisons {checks}; older-base stale witness {oldStale}"
  IO.println s!"footprint sampled peak resident increment {peak} kB (loaded-oracle sharing)"
  IO.println s!"process peak {(← memoryKB "VmHWM:")} kB"
  IO.println s!"mismatches {bad}"
  return if bad == 0 then 0 else 1
end P5Check

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, ws] => P5Check.run dir ws
  | _ => IO.eprintln "usage: footcheck_p5 STORE WORKSPACE"; return 1
