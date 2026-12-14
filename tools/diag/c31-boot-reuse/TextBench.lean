import Mochi.Disk.BootVerifyText
import Mochi.Disk.TextSpansDirect
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Disk

-- An independent native reference body: don't let the new csimp rewrite the
-- very call this diagnostic compares against.
@[noinline] def referenceSpans (D : RdTables) (c : Nat) : List (Nat × Nat × Nat) :=
  match lookupM D.index c, changeAtMS D.objects D.index c with
  | some (p,n), some o =>
    match R2.textSpans (D.objects.slice p n) with
    | some spans =>
      let values := spans.map fun (x,off,len) => (x,D.objects.slice (p+off) len)
      if values = o.texts then
        if ((o.texts.map (·.1)).foldl monoF (true,none)).1 then
          spans.filterMap fun (x,off,len) =>
            if c < textPackBase && len < textPackBase then
              some (x,p+off,c*textPackBase+len) else none
        else []
      else []
    | none => []
  | _, _ => []

theorem referenceSpans_eq (D : RdTables) (c : Nat) : referenceSpans D c = checkedTextSpans D c := rfl

-- /proc fields are per-process CPU ticks; recorded raw to avoid clock-rate assumptions.
def cpuTicks : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/stat"
  let fs := ((s.splitOn ") ").getLast!).splitOn " "
  return fs[11]!.toNat! + fs[12]!.toNat!

def main (args : List String) : IO Unit := do
  let ob := args[0]!
  let ix := args[1]!
  let tx := args[2]!
  let om ← Mmap.open ob
  let xm ← Mmap.open ix
  let raw ← IO.FS.readBinFile tx
  let order := orderM xm
  let D : RdTables := { objects := om, index := xm, keyCells := xm, keyBytes := xm, writerIndex := xm, writerCells := xm, buckets := 1, base := 0, small := { storeOrder := order.toArray }, locs := [], owners := #[], mono := false }
  for round in [0:4] do
    let names := if round%2 == 0 then ["old","direct"] else ["direct","old"]
    for name in names do
      let get := if name == "old" then referenceSpans D else checkedTextSpansDirect D
      let c0 ← cpuTicks
      let t0 ← IO.monoMsNow
      let result := verifyTextBytes raw get order
      let some out := result | throw <| IO.userError s!"{name}: saved canonical cache was rejected"
      let dt := (← IO.monoMsNow)-t0
      let dc := (← cpuTicks)-c0
      IO.println s!"round={round} method={name} wall_ms={dt} cpu_ticks={dc} cells={out.1}"
  IO.println "mismatches 0"
