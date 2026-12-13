import Mochi.Shell.Store
import Mochi.Crash.WalArray

/-! Array I/O for the unchanged WAL (`ArrayWal.nextB_eq`). These shell
functions have the same system-call contract as `sys`; no new primitive. -/
namespace Mochi.Shell.PullStore
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Crash.ArrayWal

/-- Perform the existing WAL syscall, with its byte payload kept in an array. -/
def sysB (c : CallB) : IO RetB := do
  try
    match c with
    | .read f =>
      if ← pathExistsR (inStore f) then
        return .data (← retryIntr (IO.FS.readBinFile (inStore f)))
      return .enoent
    | .write f off b =>
      unless ← pathExistsR (inStore f) do return .enoent
      if off ≠ 0 then return .err
      return if (← writePath (inStore f).toString b 0) == 0 then .wrote b.size else .err
    | .append f b =>
      unless ← pathExistsR (inStore f) do return .enoent
      return if (← writePath (inStore f).toString b 1) == 0 then .wrote b.size else .err
    | c => return RetB.ofRet (← sys c.toCall)
  catch _ => return .err

/-- Follow boot and recovery; discard the recovery observation as `bootRead` does.
The recovery frames remain arrays even for an interrupted full clone. -/
partial def boot (c : CtlB := .bootO) : IO (Option (ByteArray × ByteArray)) := do
  match c with
  | .fastRec co cl => return some (co, cl)
  | .recovered co cl => return some (keepB co, keepB cl)
  | _ =>
    match nextB c with
    | .call x k => boot (k (← sysB x))
    | .emit _ k => boot k
    | _ => return none

/-- Append one checked batch through exactly the original WAL machine. Only
acknowledged bytes produce the success message, as in `runProc`. -/
partial def commit (c : CtlB) (batch : BatchB) (msgs : List Action)
    (begun := false) (acked := false) : IO UInt32 := do
  match nextB c with
  | .call x k => commit (k (← sysB x)) batch msgs begun acked
  | .emit (.begin _) k => commit k batch msgs true acked
  | .emit .ack k =>
    let ok ← performAll msgs
    let code := codeOf msgs ok
    let e ← commit k batch [] true true
    return if e = 0 then code else e
  | .emit _ k => commit k batch msgs begun acked
  | .recv k =>
    if acked then return 0
    if !begun then return ← commit (k batch) batch msgs false false
    (← IO.getStderr).putStr "error: the change could not be made durable; nothing was changed\n"
    return 1
  | .stop =>
    (← IO.getStderr).putStr "error: a system call failed; the next mochi command will recover the store\n"
    return 1

end Mochi.Shell.PullStore
