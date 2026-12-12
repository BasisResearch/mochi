import Lean
import Mochi.Search.NoSorryText
open Mochi.Search.TextGate
partial def loop (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let .ok j := Lean.Json.parse line | throw (IO.userError "invalid JSON input")
  let .ok s := j.getStr? | throw (IO.userError "expected a string")
  output.putStrLn <| Lean.Json.compress <| .arr #[.str (String.ofList (codeOnly s)),.bool (check s),.bool (fileCheck s)]
  output.flush
  loop input output

def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
