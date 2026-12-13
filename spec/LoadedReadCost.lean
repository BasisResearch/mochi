import Mochi.Remote.ReplanMemo
import Mochi.Impl.Fast.LoadB
import Mochi.Hot.ViewFilesA
import Mochi.Forge.CliText
import Mochi.Remote.LoadedStatus
import Mochi.Remote.CliRead

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def phase {α : Type} (name : String) (f : Unit → IO α) : IO α := do
  IO.println s!"START {name}"
  (← IO.getStdout).flush
  let t ← IO.monoMsNow
  let x ← f ()
  IO.println s!"PHASE {name} {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush
  return x

def main (args : List String) : IO Unit := do
  let store := args.getD 0 "."
  let out := args.getD 1 "/tmp/loaded-read-cost"
  let path := args.getD 2 "spec/Mochi/Impl/Agent/Cli.lean"
  let cid := (args.getD 3 "795").toNat!
  let o ← IO.FS.readBinFile (store++"/.mochi/objects")
  let l ← IO.FS.readBinFile (store++"/.mochi/log")
  let st ← phase "load setup" fun _ => do
    let s ← IO.ofExcept (FState.loadB o l)
    IO.println s!"main={s.main.size} next={s.nextChange} frontier={s.frontier}"
    return s
  let fl ← phase "Flat.of cold" fun _ => do
    let fl := Flat.Flat.of st
    IO.println s!"files={(fl.fs.getD []).length} docs={fl.docs.size} conflicts={fl.conflicts.length}"
    return fl
  let ix ← phase "Rix.of cold" fun _ => do
    let ix := Rix.Rix.of st
    IO.FS.writeBinFile (out++".changes.json") ix.log
    IO.println s!"rows={ix.rows.length} encoded={ix.log.size}"
    return ix
  let _ ← phase "log client typed text" fun _ => do
    let s := String.join ((Mochi.Forge.CliText.logLines (Mochi.Forge.Wire.toJ (.changes ix.rows))).take 20)
    IO.FS.writeFile (out++".log.txt") s
    IO.println s!"bytes={s.utf8ByteSize}"
  let _ ← phase "raw file plus JSON" fun _ => do
    let a := match Flat.resolveFl fl path with
      | none => Mochi.Forge.Wire.Answer.noFile path
      | some f => .raw path ((Flat.rawFl st fl f).map Mochi.Forge.Api.bytesOut)
    let s := Mochi.Forge.Wire.encode a
    IO.FS.writeFile (out++".raw.json") s
    IO.println s!"bytes={s.utf8ByteSize}"
  let _ ← phase "change diff plus JSON" fun _ => do
    let a := Flat.changeFl st fl cid
    let s := Mochi.Forge.Wire.encode a
    IO.FS.writeFile (out++".change.json") s
    IO.println s!"bytes={s.utf8ByteSize}"
  let base := st.main.back?.getD 0
  let files ← phase "viewFilesBA setup" fun _ => do
    let some w := viewFilesBA (st.changeView base) | throw (IO.userError "base conflicts")
    IO.println s!"files={w.length} bytes={w.foldl (fun n f => n+f.2.size) 0}"
    return w
  let inp : InputB := {files, base := (Base.change base).render.toUTF8, now := 1729}
  IO.FS.writeBinFile (out++".status.request") (encodeAgentB (.status "loaded-status" true) inp)
  let _ ← phase "status complete planner" fun _ => do
    let S : SnapT := ⟨Thunk.pure o, .empty, l, .ok st⟩
    let result := ReplanMemo.guarded [] true none none none 1729 (.agent (.status "loaded-status" true) inp) S
    let b := (encodePlan result.1).toByteArray
    IO.FS.writeBinFile (out++".status.plan") b
    IO.println s!"bytes={b.size} batch={result.1.batch.isSome}"
  let _ ← phase "status array planner" fun _ => do
    let S : SnapT := ⟨Thunk.pure o, .empty, l, .ok st⟩
    let result := LoadedStatus.memo [] true none none none 1729 (.agent (.status "loaded-status" true) inp) S
    let b := (encodePlan result.1).toByteArray
    IO.FS.writeBinFile (out++".status-array.plan") b
    unless b == (← IO.FS.readBinFile (out++".status.plan")) do throw (IO.userError "status mismatch")
    IO.println s!"bytes={b.size} batch={result.1.batch.isSome} mismatches 0"
  for (name, target) in [("show", CliRead.Target.raw path), ("log", .log 20), ("diff", .change cid)] do
    let b ← phase (name++" direct output") fun _ => do
      let some b := CliRead.body st target | throw (IO.userError "no direct body")
      IO.FS.writeBinFile (out++"."++name++".direct") b
      IO.println s!"bytes={b.size}"
      return b
    let ref ← phase (name++" existing text reference") fun _ => do
      let some b := CliRead.reference st target | throw (IO.userError "no reference body")
      IO.FS.writeBinFile (out++"."++name++".reference") b
      IO.println s!"bytes={b.size}"
      return b
    unless b == ref do throw (IO.userError (name++" mismatch"))
    IO.println s!"{name} mismatches 0"
