import Mochi.Shell.FootRead

/-! Local land builds the daemon's exact canonical numeric text spans when
there is no persisted index. No source text bytes or full decoded store stay
live in the writer. Reopening uses the original exact-byte verifier. -/
namespace Mochi.Shell.FootRead
open Mochi Mochi.Disk Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

 def landTextIndex (busy : Bool) (D : RdTables) : IO (Option Mmap) := do
  if let some tm ← textIndex D then return some tm
  if busy then return none
  try
    unless ← replaceTable textIndexFile (encIx []) do return none
    let mut count := 0
    let mut scan : Bool × Option Nat := (true,none)
    for c in D.small.storeOrder do
      let rows := checkedTextSpans D c
      let cells := ixCells rows
      if !(cells.all (· < 256^8)) || count+cells.length >= 256^8 then return none
      unless cells.isEmpty do
        if (← writePath textIndexFile (cellsBA cells.toArray) 1) != 0 then return none
      count := count+cells.length
      scan := rows.foldl textOrderStep scan
    let magic := if scan.1 then tabMagicS else tabMagic
    if (← writePath textIndexFile (hdrB magic count) 0) != 0 then return none
    unless ← fsyncPath textIndexFile do return none
    textIndex D
  catch _ => return none

end Mochi.Shell.FootRead
