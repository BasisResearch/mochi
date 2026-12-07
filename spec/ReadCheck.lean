import Mochi.Shell.ReadHook

/-- Test driver for the capture hook (docs/linux.md): prints the read set of ROOT. -/
def main (args : List String) : IO UInt32 := do
  ReadHook.registerPid
  match args with
  | [root] =>
    match ← ReadHook.capturedReads root with
    | none => IO.eprintln "readcheck: MOCHI_READS_LOG is not set"; return 1
    | some (rs, _) => for r in rs do IO.println ("/".intercalate r)
                 return 0
  | _ => IO.eprintln "usage: readcheck ROOT"; return 2
