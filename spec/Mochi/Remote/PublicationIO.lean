import Mochi.Remote.Publication
import Mochi.Remote.LandBase
import Mochi.Remote.DaemonReplyB
import Mochi.Shell.Store

namespace Mochi.Remote.Publication
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot
open Mochi.Publication

/-- A planner may still supply the historical chmod suffix. Consume it
before the WAL and before deriving any base or reply from the batch. -/
def foldModes (b : Crash.Batch) : Option (Crash.Batch × ChangeId) := do
  let [x,y] := b.objs | none
  let first ← cobjC.decode x
  let modes ← cobjC.decode y
  guard (modes.deps = [first.id] ∧ modes.id = first.id + 1)
  guard (modes.texts.isEmpty && modes.reads.isEmpty && !modes.edits.isEmpty)
  guard (modes.edits.all fun e => match e with | .tree _ (.chmod ..) => true | _ => false)
  guard (b.recs = spine.writeRecordsList x first.id ++ spine.writeRecordsList y modes.id)
  let bytes := cobjC.enc {first with edits := first.edits ++ modes.edits}
  pure (⟨[bytes],spine.writeRecordsList bytes first.id⟩,modes.id)

def stage (w : Writer) (state : Except String StoreRd) (p : PlanReplyB.Packed) (ix : Index := {}) :
    PlanReplyB.Packed := Id.run do
  let .edit _ := w | return p
  let some b := p.batch | return p
  let .ok D := state | return p
  unless pinned ix D.reads do return p
  -- A flagged plan has no public effects, including reply-side base moves.
  if let .acts acts := p.reply then
    if (exitOfB acts).getD 0 != 0 then
      return ⟨none,[],.fail "refused: stale or flagged edit. Refresh and retry. Nothing written.\n"⟩
  let some (folded,n) := foldModes b | return p
  let reply := match p.reply with
    | .acts acts => RespB.acts (acts.filter fun act => match act with
      | .out bytes => bytes != s!"change {n} landed\n".toUTF8
      | _ => true)
    | r => r
  return {p with batch := some folded, reply}

def staged (w : Writer) (state : Except String StoreRd) (p : Plan) : Plan :=
  PlanReplyB.expand (stage w state (PlanReplyB.ofPlan p))

/-- The effect interpreter. Refusal has no continuation to the WAL.
Acceptance hands the caller the same bytes as those examined. -/
def dispatch {α : Type} (w : Writer) (state : Except String StoreRd) (b : Crash.Batch)
    (key : Nat × Nat) (r : Option Receipt) (deny : Resp → α) (send : Crash.Batch → α) (ix : Index := {}) : α :=
  match decision w state b key r ix with
  | some failure => deny failure
  | none => send b

theorem dispatch_spec {α : Type} (w : Writer) (state : Except String StoreRd) (b : Crash.Batch)
    (key : Nat × Nat) (r : Option Receipt) (deny : Resp → α) (send : Crash.Batch → α) (ix : Index := {}) :
    let effect := dispatch w state b key r deny send ix
    (∃ e, decision w state b key r ix = some e ∧ effect = deny e) ∨
    (decision w state b key r ix = none ∧ effect = send b) := by
  unfold dispatch
  cases decision w state b key r ix <;> simp

def localPlan (w : Writer) (state : Except String StoreRd) (r : Option Receipt) (p : Plan) (ix : Index := {}) : Plan :=
  match p.batch with
  | none => p
  | some b => dispatch w state b (0,0) r (fun e => ⟨none,[],e⟩) (fun _ => p) ix

theorem localPlan_batch {w state r p b ix} (h : (localPlan w state r p ix).batch = some b) :
    p.batch = some b ∧ decision w state b (0,0) r ix = none := by
  unfold localPlan at h
  cases he : p.batch with
  | none => simp [he] at h
  | some batch =>
    simp only [he,dispatch] at h
    split at h
    · contradiction
    next hd => rw [he] at h; cases h; exact ⟨rfl,hd⟩

private def writeSource (h : IO.FS.Handle) (im : Image) : IO Unit := do
  let files := source im
  h.putStrLn (toString files.length)
  for (p,k,b) in files do
    let mode := match k with | .exe => "exe" | .link => "link" | _ => "file"
    let row : Mochi.Forge.Json.J := .arr [.arr (p.map .str),.str mode,.num b.size]
    h.putStrLn (String.ofList row.enc)
    h.write b

def preflight (key : Nat × Nat) (w : Writer)
    (state : Except String StoreRd) (ix : Index := {}) : IO (Option Receipt) := do
  if let .unknown := w then return none
  let some checker ← IO.getEnv "MOCHI_PUBLICATION_CHECKER" | return none
  unless (checker : System.FilePath).isAbsolute do return none
  let .ok D := state | return none
  unless pinned ix D.reads do return none
  let some p := propose D w ix | return none
  if authorize key p none then return none
  let some slot ← (try Mochi.Shell.lockFile ((mochiDir : System.FilePath) / "publication.slot") false
                   catch _ => pure none) | return none
  try
    let budget := min 120000 (((← IO.getEnv "MOCHI_PUBLICATION_TIMEOUT_MS").bind String.toNat?).getD 5000)
    let start ← IO.monoMsNow
    for im in p.inputs do
      if source im == source p.request.wanted then continue
      let ok ← IO.FS.withTempFile fun h path => do
        writeSource h im
        writeSource h p.request.wanted
        h.flush
        IO.FS.withTempFile fun _ result => do
          let expected := "mochi publication checked 1\n".toUTF8
          -- One deadline for the entire frontier. Keep the pipeline leader
          -- alive so timeout can escalate to KILL when a child ignores TERM.
          let left := budget - ((← IO.monoMsNow) - start)
          if left == 0 then return false
          let duration := toString left ++ "e-3s"
          let child ← IO.Process.spawn {
            cmd := "timeout", args := #["-k","1s",duration,"bash","-o","pipefail","-c",
              "trap : TERM; \"$1\" \"$2\" | head -c \"$4\" > \"$3\"",
              "publication",checker,path.toString,result.toString,toString (expected.size + 1)]
            stdin := .null, stdout := .null, stderr := .null }
          let code ← child.wait
          unless code == 0 && (← IO.monoMsNow) - start < budget do return false
          let got ← IO.FS.withFile result .read fun file => file.read (expected.size + 1).toUSize
          return got == expected
      unless ok do return none
    return some ⟨key,p.before,p.request.wanted,p.parents⟩
  catch _ => return none
  finally slot.unlock

#print axioms dispatch_spec
#print axioms localPlan_batch
end Mochi.Remote.Publication
