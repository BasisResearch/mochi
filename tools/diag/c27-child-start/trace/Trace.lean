import Mochi.Crash.WalBootB

open Mochi.Impl Mochi.Impl.Fast Mochi.Crash

def main (args : List String) : IO UInt32 := do
  let [dir, part, mode] := args | throw <| IO.userError "usage: childstarttrace STORE check|frames|load list|array"
  let ob ← IO.FS.readBinFile (System.FilePath.mk dir / ".mochi/objects")
  let lb ← IO.FS.readBinFile (System.FilePath.mk dir / ".mochi/log")
  let t0 ← IO.monoMsNow
  let co ← IO.wait (Task.spawn (prio := .dedicated) fun _ => ob.toList)
  let cl ← IO.wait (Task.spawn (prio := .dedicated) fun _ => lb.toList)
  IO.println s!"input objects={co.length} log={cl.length} to_list_ms={(← IO.monoMsNow) - t0}"
  let t1 ← IO.monoMsNow
  let out ← IO.wait <| Task.spawn (prio := .dedicated) fun _ =>
    match part, mode with
    | "check", "list" => toString (fastOK (some co) (some cl) .enoent).isSome
    | "check", "array" => toString (fastOKB (some co) (some cl) .enoent).isSome
    | "frames", "list" => s!"{(readFrames co).1.length}/{(readFrames cl).1.length}"
    | "frames", "array" => s!"{(bootFrames co).length}/{(bootFrames cl).length}"
    | "load", "list" => match FState.load co cl with
      | .ok st => s!"{st.storeOrder.size}/{st.main.size}"
      | .error e => e
    | "load", "array" => match FState.loadB ob lb with
      | .ok st => s!"{st.storeOrder.size}/{st.main.size}"
      | .error e => e
    | _, _ => "unsupported mode"
  let t2 ← IO.monoMsNow
  IO.println s!"part={part} mode={mode} ms={t2-t1} result={out}"
  return if out == "unsupported mode" then 2 else 0
